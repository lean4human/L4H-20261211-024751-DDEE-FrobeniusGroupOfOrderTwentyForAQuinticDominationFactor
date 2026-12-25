import Target

open Polynomial

private noncomputable def pF20 : Polynomial ℚ := (X + 1) ^ 5 + C 3

private noncomputable def qF20 : Polynomial ℚ := X ^ 5 + C 3

private noncomputable def qF20Int : Polynomial ℤ := X ^ 5 + C 3

private lemma qF20_eq_comp : qF20 = pF20.comp (X - 1) := by
  simp [pF20, qF20]

private lemma pF20_expand :
    pF20 = X ^ 5 + C 5 * X ^ 4 + C 10 * X ^ 3 + C 10 * X ^ 2 + C 5 * X + C 4 := by
  unfold pF20
  ring_nf
  simp [map_ofNat]
  ring

private lemma pF20_natDegree : pF20.natDegree = 5 := by
  rw [pF20_expand]
  compute_degree!

private lemma qF20_natDegree : qF20.natDegree = 5 := by
  unfold qF20
  compute_degree!

private lemma qF20_monic : qF20.Monic := by
  unfold qF20
  monicity!

private lemma qF20Int_monic : qF20Int.Monic := by
  unfold qF20Int
  monicity!

private lemma qF20Int_natDegree : qF20Int.natDegree = 5 := by
  unfold qF20Int
  compute_degree!

private lemma qF20Int_irreducible : Irreducible qF20Int := by
  have hP : (Ideal.span {(3 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)]
    exact Int.prime_three
  apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(3 : ℤ)})
  · exact hP
  · rw [qF20Int_monic.leadingCoeff]
    rw [Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Polynomial.degree_eq_natDegree qF20Int_monic.ne_zero, qF20Int_natDegree] at hn
    have hlt : n < 5 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    unfold qF20Int
    interval_cases n <;> simp [Polynomial.coeff_X_pow]
  · rw [Polynomial.degree_eq_natDegree qF20Int_monic.ne_zero, qF20Int_natDegree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    unfold qF20Int
    norm_num
  · exact qF20Int_monic.isPrimitive

private lemma qF20_irreducible : Irreducible qF20 := by
  have hmap : qF20 = qF20Int.map (Int.castRingHom ℚ) := by
    simp [qF20, qF20Int, map_ofNat]
  rw [hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    qF20Int_monic.isPrimitive).mp qF20Int_irreducible

private lemma pF20_irreducible : Irreducible pF20 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [pF20_natDegree] at h0
    omega
  · intro a b hab
    have hq : qF20 = a.comp (X - 1) * b.comp (X - 1) := by
      rw [qF20_eq_comp, hab, Polynomial.mul_comp]
    rcases qF20_irreducible.isUnit_or_isUnit hq with ha | hb
    · left
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit ha
      have hca : a = (a.comp (X - 1)).comp (X + 1) := by
        rw [Polynomial.comp_assoc]
        simp
      rw [hca]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at ha ⊢
      simpa using ha
    · right
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hb
      have hcb : b = (b.comp (X - 1)).comp (X + 1) := by
        rw [Polynomial.comp_assoc]
        simp
      rw [hcb]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hb ⊢
      simpa using hb

private noncomputable def phi5 : Polynomial ℚ := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

private lemma phi5_eq_cyclotomic : phi5 = Polynomial.cyclotomic 5 ℚ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime ℚ 5]
  simp [phi5, Finset.sum_range_succ]
  ring

private lemma phi5_irreducible : Irreducible phi5 := by
  rw [phi5_eq_cyclotomic]
  exact Polynomial.cyclotomic.irreducible_rat (by norm_num)

private lemma phi5_monic : phi5.Monic := by
  unfold phi5
  monicity!

private lemma phi5_natDegree : phi5.natDegree = 4 := by
  unfold phi5
  compute_degree!

private lemma pF20_gal_card : Nat.card pF20.Gal = 20 := by
  classical
  have hsep : pF20.Separable := pF20_irreducible.separable
  rw [Polynomial.Gal.card_of_separable hsep]
  let L := pF20.SplittingField
  change Module.finrank ℚ L = 20
  have hsplits : (pF20.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits pF20
  have hroots_card : (pF20.map (algebraMap ℚ L)).roots.card = 5 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective, pF20_natDegree]
  have hroots_nodup : (pF20.map (algebraMap ℚ L)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hfin_card : 1 < (pF20.map (algebraMap ℚ L)).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
    decide
  obtain ⟨r1, hr1f, r2, hr2f, hne⟩ := Finset.one_lt_card.mp hfin_card
  have hr1 : r1 ∈ (pF20.map (algebraMap ℚ L)).roots := Multiset.mem_toFinset.mp hr1f
  have hr2 : r2 ∈ (pF20.map (algebraMap ℚ L)).roots := Multiset.mem_toFinset.mp hr2f
  have hp_ne_zero : pF20 ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [pF20_natDegree] at this
    simp at this
  have hne_zero : pF20.map (algebraMap ℚ L) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective, pF20_natDegree] at this
    simp at this
  have hr1_eval : (r1 + 1) ^ 5 = (-3 : L) := by
    have h := (Polynomial.mem_roots hne_zero).mp hr1
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h
    simp only [pF20, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at h
    linear_combination h
  have hr2_eval : (r2 + 1) ^ 5 = (-3 : L) := by
    have h := (Polynomial.mem_roots hne_zero).mp hr2
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h
    simp only [pF20, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at h
    linear_combination h
  let α : L := r1 + 1
  have hα5 : α ^ 5 = (-3 : L) := hr1_eval
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hα5
    norm_num at hα5
  let ζ : L := (r2 + 1) / α
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]
    rw [div_pow, hr2_eval, hα5, div_self]
    norm_num
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    rw [div_eq_one_iff_eq hα_ne] at h1
    apply hne
    linear_combination -h1
  have hζ_phi : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hζ5
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact False.elim (hζ_ne (sub_eq_zero.mp h0))
    · exact h0
  have hα_aeval : Polynomial.aeval α qF20 = 0 := by
    simp only [qF20, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change α ^ 5 + (3 : L) = 0
    linear_combination hα5
  have hζ_aeval : Polynomial.aeval ζ phi5 = 0 := by
    simp only [phi5, map_add, map_pow, map_one, Polynomial.aeval_X]
    exact hζ_phi
  have hα_minpoly : minpoly ℚ α = qF20 :=
    (minpoly.eq_of_irreducible_of_monic qF20_irreducible hα_aeval qF20_monic).symm
  have hζ_minpoly : minpoly ℚ ζ = phi5 :=
    (minpoly.eq_of_irreducible_of_monic phi5_irreducible hζ_aeval phi5_monic).symm
  have hα_int : IsIntegral ℚ α :=
    ⟨qF20, qF20_monic, by rw [← Polynomial.aeval_def]; exact hα_aeval⟩
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨phi5, phi5_monic, by rw [← Polynomial.aeval_def]; exact hζ_aeval⟩
  have h5_dvd : 5 ∣ Module.finrank ℚ L := by
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) L
    rw [IntermediateField.adjoin.finrank hα_int, hα_minpoly, qF20_natDegree] at hmul
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set L)) L, hmul.symm⟩
  have h4_dvd : 4 ∣ Module.finrank ℚ L := by
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L)) L
    rw [IntermediateField.adjoin.finrank hζ_int, hζ_minpoly, phi5_natDegree] at hmul
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({ζ} : Set L)) L, hmul.symm⟩
  have h20_dvd : 20 ∣ Module.finrank ℚ L := by
    have hcop : Nat.Coprime 5 4 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h5_dvd h4_dvd
  let K1 : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({α} : Set L)
  let K2 : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({α, ζ} : Set L)
  have hK1_rank : Module.finrank ℚ K1 = 5 := by
    rw [IntermediateField.adjoin.finrank hα_int, hα_minpoly, qF20_natDegree]
  have hK2_eq_top : K2 = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.top_toSubalgebra, eq_top_iff]
    rw [← Polynomial.SplittingField.adjoin_rootSet pF20, Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hp_ne_zero] at hx
    have hx5 : (x + 1) ^ 5 = (-3 : L) := by
      have h : (x + 1) ^ 5 + (3 : L) = 0 := by
        have hx' : Polynomial.aeval (x : L) (((X + 1) ^ 5 + C 3 : Polynomial ℚ)) = 0 := hx
        rw [map_add, map_pow, map_add, Polynomial.aeval_X, map_one, Polynomial.aeval_C] at hx'
        simpa [map_ofNat] using hx'
      linear_combination h
    let t : L := (x + 1) / α
    have ht5 : t ^ 5 = 1 := by
      dsimp only [t]
      rw [div_pow, hx5, hα5, div_self]
      norm_num
    have hfac5 : (t - 1) * (t - ζ) * (t - ζ ^ 2) * (t - ζ ^ 3) * (t - ζ ^ 4) = 0 := by
      linear_combination
        (-t ^ 4 + ζ ^ 6 * (t - 1) + ζ ^ 5 * (1 - t ^ 2) + ζ ^ 3 * (t ^ 3 - t ^ 2) +
          ζ * (t ^ 3 - 1) + 1) * hζ_phi + ht5
    have hα_mem : α ∈ K2 := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hζ_mem : ζ ∈ K2 := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hx_eq : x = α * t - 1 := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ hα_ne]
      ring
    change x ∈ K2
    rw [hx_eq]
    have ht_mem : t ∈ K2 := by
      rcases mul_eq_zero.mp hfac5 with h1234 | h4
      · rcases mul_eq_zero.mp h1234 with h123 | h3
        · rcases mul_eq_zero.mp h123 with h12 | h2
          · rcases mul_eq_zero.mp h12 with h0 | h1
            · rw [sub_eq_zero.mp h0]; exact K2.one_mem
            · rw [sub_eq_zero.mp h1]; exact hζ_mem
          · rw [sub_eq_zero.mp h2]; exact K2.toSubalgebra.pow_mem hζ_mem 2
        · rw [sub_eq_zero.mp h3]; exact K2.toSubalgebra.pow_mem hζ_mem 3
      · rw [sub_eq_zero.mp h4]; exact K2.toSubalgebra.pow_mem hζ_mem 4
    exact K2.sub_mem (K2.mul_mem hα_mem ht_mem) K2.one_mem
  have hK2_le : Module.finrank ℚ K2 ≤ 20 := by
    have hK2_eq : K2 = (IntermediateField.adjoin K1 ({ζ} : Set L)).restrictScalars ℚ := by
      dsimp only [K1, K2]
      have hunion : ({α, ζ} : Set L) = {α} ∪ {ζ} := by ext z; simp [or_comm]
      rw [hunion]
      exact (IntermediateField.adjoin_adjoin_left ℚ ({α} : Set L) ({ζ} : Set L)).symm
    have hζ_int_K1 : IsIntegral K1 ζ := hζ_int.tower_top
    have hdeg_le : (minpoly K1 ζ).natDegree ≤ 4 := by
      have hdvd : minpoly K1 ζ ∣ phi5.map (algebraMap ℚ K1) := by
        apply minpoly.dvd
        simp only [phi5, map_add, map_pow, map_one, Polynomial.aeval_map_algebraMap, Polynomial.aeval_X]
        exact hζ_phi
      have hne0 : phi5.map (algebraMap ℚ K1) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K1).injective, phi5_natDegree] at this
        simp at this
      calc (minpoly K1 ζ).natDegree
          ≤ (phi5.map (algebraMap ℚ K1)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hne0
        _ = 4 := by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K1).injective, phi5_natDegree]
    have hmul := Module.finrank_mul_finrank ℚ K1 (IntermediateField.adjoin K1 ({ζ} : Set L))
    rw [IntermediateField.adjoin.finrank hζ_int_K1, hK1_rank] at hmul
    have hfin_eq : Module.finrank ℚ K2 = Module.finrank ℚ (IntermediateField.adjoin K1 ({ζ} : Set L)) := by
      rw [hK2_eq]
      rfl
    omega
  have hL_le : Module.finrank ℚ L ≤ 20 := by
    have htop : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = Module.finrank ℚ L :=
      IntermediateField.finrank_top'
    rw [← htop, ← hK2_eq_top]
    exact hK2_le
  have hL_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hL_ge : 20 ≤ Module.finrank ℚ L := Nat.le_of_dvd hL_pos h20_dvd
  omega

-- ============================================================
-- Part 2: Universal K_5 clique blow-up lemma
-- ============================================================

private noncomputable def domPoly {m : ℕ} (G : SimpleGraph (Fin m)) : Polynomial ℚ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin m))).filter
    (fun S => ∀ v : Fin m, v ∈ S ∨ ∃ w ∈ S, G.Adj v w)).sum
    (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card)

private def blowUp5 {m : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph (Fin (m * 5)) where
  Adj u v :=
    u ≠ v ∧ ((finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 ∨
      H.Adj (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun heq => Or.inl heq.symm) (fun hadj => Or.inr (H.symm.symm _ _ hadj))⟩⟩
  loopless := ⟨fun _ hu => hu.1 rfl⟩

private lemma blowUp5_walk {m : ℕ} {H : SimpleGraph (Fin m)} {x y : Fin m} (w : H.Walk x y) :
    (blowUp5 H).Reachable (finProdFinEquiv (x, 0)) (finProdFinEquiv (y, 0)) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have hstep : (blowUp5 H).Adj (finProdFinEquiv (a, 0)) (finProdFinEquiv (b, 0)) := by
      refine ⟨?_, Or.inr (by simpa using hab)⟩
      intro heq
      have := congrArg (fun t => (finProdFinEquiv.symm t).1) heq
      simp at this
      exact H.ne_of_adj hab this
    exact (SimpleGraph.Adj.reachable hstep).trans ih

private lemma blowUp5_connected {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected) :
    (blowUp5 H).Connected := by
  have : Nonempty (Fin m) := hH.nonempty
  have : Nonempty (Fin (m * 5)) := ⟨finProdFinEquiv (Classical.arbitrary (Fin m), 0)⟩
  refine ⟨fun u v => ?_⟩
  let a := (finProdFinEquiv.symm u).1
  let b := (finProdFinEquiv.symm v).1
  have hu : (blowUp5 H).Reachable u (finProdFinEquiv (a, 0)) := by
    by_cases heq : u = finProdFinEquiv (a, 0)
    · rw [heq]
    · exact SimpleGraph.Adj.reachable ⟨heq, Or.inl (by simp [a])⟩
  have hv : (blowUp5 H).Reachable (finProdFinEquiv (b, 0)) v := by
    by_cases heq : v = finProdFinEquiv (b, 0)
    · rw [heq]
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm heq, Or.inl (by simp [b])⟩
  obtain ⟨w⟩ := hH a b
  exact hu.trans ((blowUp5_walk w).trans hv)

private lemma blowUp5_dom_iff {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin (m * 5))) :
    (∀ u : Fin (m * 5), u ∈ S ∨ ∃ w ∈ S, (blowUp5 H).Adj u w) ↔
    (∀ a : Fin m, a ∈ S.image (fun u => (finProdFinEquiv.symm u).1) ∨
      ∃ b ∈ S.image (fun u => (finProdFinEquiv.symm u).1), H.Adj a b) := by
  constructor
  · intro hS a
    rcases hS (finProdFinEquiv (a, 0)) with hmem | ⟨w, hwS, hne, hadj⟩
    · left
      exact Finset.mem_image.mpr ⟨finProdFinEquiv (a, 0), hmem, by simp⟩
    · rcases hadj with heq | hadj
      · left
        simp at heq
        exact Finset.mem_image.mpr ⟨w, hwS, heq.symm⟩
      · right
        simp at hadj
        exact ⟨(finProdFinEquiv.symm w).1, Finset.mem_image.mpr ⟨w, hwS, rfl⟩, hadj⟩
  · intro hT u
    rcases hT (finProdFinEquiv.symm u).1 with hmem | ⟨b, hb, hadj⟩
    · obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp hmem
      by_cases heq : u = w
      · left; exact heq ▸ hwS
      · right; exact ⟨w, hwS, heq, Or.inl hw.symm⟩
    · obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp hb
      right
      refine ⟨w, hwS, ?_, Or.inr (hw.symm ▸ hadj)⟩
      intro heq
      rw [heq, hw] at hadj
      exact H.loopless.irrefl _ hadj

private lemma sum_nonempty_fin5 :
    ((Finset.univ : Finset (Finset (Fin 5))).filter Finset.Nonempty).sum
      (fun A => (Polynomial.X : Polynomial ℚ) ^ A.card) = (X + 1) ^ 5 - 1 := by
  have hall : (Finset.univ : Finset (Finset (Fin 5))).sum
      (fun A => (Polynomial.X : Polynomial ℚ) ^ A.card) = (X + 1) ^ 5 := by
    have h : (Finset.univ : Finset (Fin 5)).powerset.sum
        (fun A => (Polynomial.X : Polynomial ℚ) ^ A.card) =
        ∑ k ∈ Finset.range ((Finset.univ : Finset (Fin 5)).card + 1),
          ((Finset.univ : Finset (Fin 5)).card.choose k) • (Polynomial.X : Polynomial ℚ) ^ k :=
      Finset.sum_powerset_apply_card (fun k => (Polynomial.X : Polynomial ℚ) ^ k)
    rw [Finset.powerset_univ] at h
    rw [h, Finset.card_univ, Fintype.card_fin, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin 5)))
    Finset.Nonempty (fun A => (Polynomial.X : Polynomial ℚ) ^ A.card)
  rw [hall] at hsplit
  have hempty : ((Finset.univ : Finset (Finset (Fin 5))).filter (fun A => ¬ A.Nonempty)) = {∅} := by
    ext A
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero] at hsplit
  linear_combination hsplit

private lemma fiber_sum_blowUp5 {m : ℕ} (T : Finset (Fin m)) :
    ((Finset.univ : Finset (Finset (Fin (m * 5)))).filter
      (fun S => S.image (fun u => (finProdFinEquiv.symm u).1) = T)).sum
      (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card) = ((X + 1) ^ 5 - 1) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hf : ((Finset.univ : Finset (Finset (Fin (m * 5)))).filter
        (fun S => S.image (fun u => (finProdFinEquiv.symm u).1) = ∅)) = {∅} := by
      ext S
      simp
    rw [hf, Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.card_empty, pow_zero]
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← ih, ← sum_nonempty_fin5, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij
      (fun S _ => (S.filter (fun u => (finProdFinEquiv.symm u).1 ≠ a),
        (S.filter (fun u => (finProdFinEquiv.symm u).1 = a)).image (fun u => (finProdFinEquiv.symm u).2)))
      ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext b
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨huS, hne⟩, rfl⟩
          have hmem : (finProdFinEquiv.symm u).1 ∈ insert a T := by
            rw [← hS]; exact Finset.mem_image.mpr ⟨u, huS, rfl⟩
          exact (Finset.mem_insert.mp hmem).resolve_left hne
        · intro hb
          have hmem : b ∈ S.image (fun u => (finProdFinEquiv.symm u).1) := by
            rw [hS]; exact Finset.mem_insert_of_mem hb
          obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨u, ⟨huS, fun heq => ha (heq ▸ hb)⟩, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : a ∈ S.image (fun u => (finProdFinEquiv.symm u).1) := by
          rw [hS]; exact Finset.mem_insert_self a T
        obtain ⟨u, huS, hu⟩ := Finset.mem_image.mp hmem
        exact ⟨(finProdFinEquiv.symm u).2, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hu⟩, rfl⟩⟩
    · intro S1 _ S2 _ heq
      have h1 : S1.filter (fun u => (finProdFinEquiv.symm u).1 ≠ a) =
          S2.filter (fun u => (finProdFinEquiv.symm u).1 ≠ a) := congrArg Prod.fst heq
      have h2 : (S1.filter (fun u => (finProdFinEquiv.symm u).1 = a)).image (fun u => (finProdFinEquiv.symm u).2) =
          (S2.filter (fun u => (finProdFinEquiv.symm u).1 = a)).image (fun u => (finProdFinEquiv.symm u).2) :=
        congrArg Prod.snd heq
      ext u
      by_cases hu : (finProdFinEquiv.symm u).1 = a
      · have h2' : (finProdFinEquiv.symm u).2 ∈
            (S1.filter (fun v => (finProdFinEquiv.symm v).1 = a)).image (fun v => (finProdFinEquiv.symm v).2) ↔
            (finProdFinEquiv.symm u).2 ∈
            (S2.filter (fun v => (finProdFinEquiv.symm v).1 = a)).image (fun v => (finProdFinEquiv.symm v).2) := by
          rw [h2]
        simp only [Finset.mem_image, Finset.mem_filter] at h2'
        constructor
        · intro hu1
          obtain ⟨v, ⟨hv2, hv⟩, h2eq⟩ := h2'.mp ⟨u, ⟨hu1, hu⟩, rfl⟩
          have : v = u := finProdFinEquiv.symm.injective (Prod.ext (hv.trans hu.symm) h2eq)
          exact this ▸ hv2
        · intro hu2
          obtain ⟨v, ⟨hv1, hv⟩, h2eq⟩ := h2'.mpr ⟨u, ⟨hu2, hu⟩, rfl⟩
          have : v = u := finProdFinEquiv.symm.injective (Prod.ext (hv.trans hu.symm) h2eq)
          exact this ▸ hv1
      · have h1' : u ∈ S1.filter (fun v => (finProdFinEquiv.symm v).1 ≠ a) ↔
            u ∈ S2.filter (fun v => (finProdFinEquiv.symm v).1 ≠ a) := by
          rw [h1]
        simp only [Finset.mem_filter] at h1'
        exact ⟨fun h => (h1'.mp ⟨h, hu⟩).1, fun h => (h1'.mpr ⟨h, hu⟩).1⟩
    · rintro ⟨S0, A⟩ hSA
      rw [Finset.mem_product] at hSA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSA
      rcases hSA with ⟨hS0, hA⟩
      let S := S0 ∪ A.image (fun i => finProdFinEquiv (a, i))
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [S]
        rw [Finset.image_union, hS0]
        have hAi : (A.image (fun i => finProdFinEquiv (a, i))).image
            (fun u => (finProdFinEquiv.symm u).1) = {a} := by
          ext b
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩; simp
          · intro hb
            rw [hb]
            obtain ⟨i, hi⟩ := hA
            exact ⟨finProdFinEquiv (a, i), ⟨i, hi, rfl⟩, by simp⟩
        rw [hAi, Finset.union_comm, Finset.singleton_union]
      · apply Prod.ext
        · ext u
          simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hS0u | ⟨i, _, rfl⟩, hne⟩
            · exact hS0u
            · simp at hne
          · intro hu
            refine ⟨Or.inl hu, fun heq => ha ?_⟩
            rw [← hS0]
            exact Finset.mem_image.mpr ⟨u, hu, heq⟩
        · ext i
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨u, ⟨hu | ⟨j, hj, rfl⟩, hua⟩, rfl⟩
            · exfalso; apply ha; rw [← hS0]; exact Finset.mem_image.mpr ⟨u, hu, hua⟩
            · simpa using hj
          · intro hi
            exact ⟨finProdFinEquiv (a, i), ⟨Or.inr ⟨i, hi, rfl⟩, by simp⟩, by simp⟩
    · intro S _
      dsimp only
      rw [← pow_add]
      congr 1
      have hcard_img : ((S.filter (fun u => (finProdFinEquiv.symm u).1 = a)).image
          (fun u => (finProdFinEquiv.symm u).2)).card =
          (S.filter (fun u => (finProdFinEquiv.symm u).1 = a)).card := by
        apply Finset.card_image_of_injOn
        intro u hu v hv heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hu hv
        exact finProdFinEquiv.symm.injective (Prod.ext (hu.2.trans hv.2.symm) heq)
      rw [hcard_img, add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun u => (finProdFinEquiv.symm u).1 = a)).symm

private lemma domPoly_blowUp5 {m : ℕ} (H : SimpleGraph (Fin m)) :
    domPoly (blowUp5 H) = (domPoly H).comp ((X + 1) ^ 5 - 1) := by
  classical
  unfold domPoly
  rw [Polynomial.sum_comp]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (m * 5)))).filter
      (fun S => ∀ u, u ∈ S ∨ ∃ w ∈ S, (blowUp5 H).Adj u w),
      S.image (fun u => (finProdFinEquiv.symm u).1) ∈
      (Finset.univ : Finset (Finset (Fin m))).filter
        (fun T => ∀ a, a ∈ T ∨ ∃ b ∈ T, H.Adj a b) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact (blowUp5_dom_iff H S).mp hS
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hfilt : ((Finset.univ : Finset (Finset (Fin (m * 5)))).filter
      (fun S => ∀ u, u ∈ S ∨ ∃ w ∈ S, (blowUp5 H).Adj u w)).filter
      (fun S => S.image (fun u => (finProdFinEquiv.symm u).1) = T) =
      (Finset.univ : Finset (Finset (Fin (m * 5)))).filter
      (fun S => S.image (fun u => (finProdFinEquiv.symm u).1) = T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hproj
      refine ⟨(blowUp5_dom_iff H S).mpr (hproj.symm ▸ hT), hproj⟩
  rw [hfilt, fiber_sum_blowUp5 T, Polynomial.X_pow_comp]

-- ============================================================
-- Part 3: Alikhani-Griswold G_33 is connected and D(G_33, -4) = 0
-- ============================================================

private def adjMask33 (u : Fin 33) : ℕ :=
  match u.1 with
  | 0 => 4122
  | 1 => 266245
  | 2 => 2360650
  | 3 => 18874373
  | 4 => 33
  | 5 => 16
  | 6 => 132
  | 7 => 64
  | 8 => 516
  | 9 => 256
  | 10 => 2052
  | 11 => 1024
  | 12 => 253955
  | 13 => 4096
  | 14 => 4096
  | 15 => 4096
  | 16 => 4096
  | 17 => 4096
  | 18 => 1572870
  | 19 => 262144
  | 20 => 262144
  | 21 => 12582924
  | 22 => 2097152
  | 23 => 2097152
  | 24 => 100663304
  | 25 => 16777216
  | 26 => 150994944
  | 27 => 335544320
  | 28 => 2818572288
  | 29 => 1342177280
  | 30 => 536870912
  | 31 => 4563402752
  | 32 => 2147483648
  | _ => 0

private def adjRel33 (u v : Fin 33) : Bool := (adjMask33 u).testBit v.1

private lemma adjRel33_symm : ∀ u v : Fin 33, adjRel33 u v = true → adjRel33 v u = true := by
  decide

private lemma adjRel33_loopless : ∀ u : Fin 33, adjRel33 u u = false := by
  decide

private def G33 : SimpleGraph (Fin 33) where
  Adj u v := adjRel33 u v = true
  symm := ⟨fun _ _ h => adjRel33_symm _ _ h⟩
  loopless := ⟨fun u hu => by simp [adjRel33_loopless u] at hu⟩

private def parent33 (u : Fin 33) : Fin 33 :=
  match u.1 with
  | 0 => 0
  | 1 => 0 | 3 => 0 | 4 => 0 | 12 => 0
  | 2 => 1 | 18 => 1
  | 6 => 2 | 8 => 2 | 10 => 2 | 21 => 2
  | 24 => 3
  | 5 => 4
  | 7 => 6
  | 9 => 8
  | 11 => 10
  | 13 => 12 | 14 => 12 | 15 => 12 | 16 => 12 | 17 => 12
  | 19 => 18 | 20 => 18
  | 22 => 21 | 23 => 21
  | 25 => 24 | 26 => 24
  | 27 => 26
  | 28 => 27
  | 29 => 28 | 31 => 28
  | 30 => 29
  | 32 => 31
  | _ => 0

private lemma parent33_adj : ∀ v : Fin 33, v ≠ 0 → adjRel33 (parent33 v) v = true := by
  decide

private lemma parent33_lt : ∀ v : Fin 33, v ≠ 0 → (parent33 v).1 < v.1 := by
  decide

private lemma G33_connected : G33.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 33, G33.Reachable 0 w := by
    intro w
    induction h : w.1 using Nat.strong_induction_on generalizing w with
    | h k ih =>
      by_cases hw : w = 0
      · rw [hw]
      · have hlt : (parent33 w).1 < k := h ▸ parent33_lt w hw
        exact (ih (parent33 w).1 hlt (parent33 w) rfl).trans
          (SimpleGraph.Adj.reachable (parent33_adj w hw))
  exact (h0 u).symm.trans (h0 v)

-- Fast Nat popcount for bitmasks
private def popCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if n.testBit m then 1 else 0) + popCount n m

private def maskToFinset {m : ℕ} (k : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => k.1.testBit i.1)

private lemma maskToFinset_card {m : ℕ} (k : Fin (2 ^ m)) :
    (maskToFinset k).card = popCount k.1 m := by
  have hgen : ∀ r (hr : r ≤ m),
      ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r ∧ k.1.testBit i.1 = true)).card =
      popCount k.1 r := by
    intro r
    induction r with
    | zero => intro _; simp [popCount]
    | succ r ih =>
      intro hr
      by_cases htb : k.1.testBit r = true
      · have hsplit : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r + 1 ∧ k.1.testBit i.1 = true) =
            insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r ∧ k.1.testBit i.1 = true)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hi⟩
            by_cases heq : i.1 = r
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, hi⟩
          · rintro (rfl | ⟨hlt, hi⟩)
            · exact ⟨by omega, htb⟩
            · exact ⟨by omega, hi⟩
        have hnotmem : (⟨r, hr⟩ : Fin m) ∉
            (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r ∧ k.1.testBit i.1 = true) := by
          simp
        rw [hsplit, Finset.card_insert_of_notMem hnotmem, ih (by omega), popCount]
        simp [htb]
        omega
      · have hsplit : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r + 1 ∧ k.1.testBit i.1 = true) =
            (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < r ∧ k.1.testBit i.1 = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hi⟩
            refine ⟨?_, hi⟩
            by_contra hge
            have : i.1 = r := by omega
            rw [this] at hi
            exact htb hi
          · rintro ⟨hlt, hi⟩; exact ⟨by omega, hi⟩
        rw [hsplit, ih (by omega), popCount]
        simp [htb]
  have h := hgen m le_rfl
  have heq : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < m ∧ k.1.testBit i.1 = true) =
      maskToFinset k := by
    ext i
    simp [maskToFinset]
  rwa [heq] at h

private def finsetToMask {m : ℕ} (s : Finset (Fin m)) : Fin (2 ^ m) :=
  ⟨s.sum (fun i : Fin m => 2 ^ i.1), by
    calc s.sum (fun i : Fin m => 2 ^ i.1)
        ≤ (Finset.univ : Finset (Fin m)).sum (fun i : Fin m => 2 ^ i.1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ i ∈ Finset.range m, 2 ^ i := by
          rw [Fin.sum_univ_eq_sum_range]
      _ < 2 ^ m := by
          have h := Nat.geomSum_eq (by decide : 2 ≤ 2) m
          have h1 : 2 - 1 = 1 := rfl
          rw [h1, Nat.div_one] at h
          have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
          omega⟩

private lemma testBit_eq_mod2 (n k : ℕ) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h : (n / 2 ^ k) % 2 with _ | m
  · rfl
  · rcases m with _ | _
    · rfl
    · omega

private lemma testBit_two_pow_add_of_false {a b : ℕ} (hb : b.testBit a = false) (j : ℕ) :
    (2 ^ a + b).testBit j = (decide (a = j) || b.testBit j) := by
  rw [testBit_eq_mod2] at hb
  have hmod : (b / 2 ^ a) % 2 = 0 := by
    have hlt : (b / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : (b / 2 ^ a) % 2 ≠ 1 := by simpa using hb
    omega
  rw [testBit_eq_mod2, testBit_eq_mod2]
  by_cases hja : j < a
  · have hdvd2 : 2 ^ (j + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 hja
    obtain ⟨q, hq⟩ := hdvd2
    have h2a : 2 ^ a = 2 ^ j * (2 * q) := by rw [hq, pow_succ]; ring
    have hdiv : (2 ^ a + b) / 2 ^ j = 2 * q + b / 2 ^ j := by
      rw [h2a, Nat.mul_add_div (Nat.two_pow_pos j)]
    rw [hdiv]
    have hne : a ≠ j := by omega
    simp [hne]
  · by_cases hjeq : a = j
    · subst hjeq
      have hdiv : (2 ^ a + b) / 2 ^ a = 1 + b / 2 ^ a := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos a)]
        omega
      rw [hdiv]
      simp [Nat.add_mod, hmod]
    · have hlt : a < j := by omega
      have hdiv : (2 ^ a + b) / 2 ^ j = b / 2 ^ j := by
        have hpow : 2 ^ j = 2 ^ a * 2 ^ (j - a) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_left _ (Nat.two_pow_pos a)]
        have hge : 1 ≤ j - a := by omega
        have hpow2 : 2 ^ (j - a) = 2 * 2 ^ (j - a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hge]
        rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdiv]
      simp [hjeq]

private lemma testBit_finset_sum {m : ℕ} (s : Finset (Fin m)) (j : Fin m) :
    (s.sum (fun i : Fin m => 2 ^ i.1)).testBit j.1 = decide (j ∈ s) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have htb : (t.sum (fun i : Fin m => 2 ^ i.1)).testBit a.1 = false := by
      rw [ih a]; simp [ha]
    rw [testBit_two_pow_add_of_false htb j.1, ih j]
    by_cases hja : j = a
    · subst hja; simp
    · have hne : a.1 ≠ j.1 := fun h => hja (Fin.ext h.symm)
      simp [hne, hja]

private def bitmaskEquiv (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) where
  toFun := maskToFinset
  invFun := finsetToMask
  left_inv k := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < m
    · have h := testBit_finset_sum (maskToFinset k) ⟨j, hj⟩
      simpa [finsetToMask, maskToFinset] using h
    · have hlt1 : (finsetToMask (maskToFinset k)).1 < 2 ^ j :=
        lt_of_lt_of_le (finsetToMask (maskToFinset k)).2 (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : k.1 < 2 ^ j :=
        lt_of_lt_of_le k.2 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  right_inv s := by
    ext j
    simp [maskToFinset, finsetToMask, testBit_finset_sum]

private lemma sum_finset_eq_sum_mask {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Finset (Fin m) → α) :
    (Finset.univ : Finset (Finset (Fin m))).sum f =
    (Finset.univ : Finset (Fin (2 ^ m))).sum (fun k => f (maskToFinset k)) :=
  Fintype.sum_equiv (bitmaskEquiv m).symm f (fun k => f (maskToFinset k)) (fun s => by
    change f s = f (maskToFinset (finsetToMask s))
    have h := (bitmaskEquiv m).right_inv s
    exact congrArg f h.symm)

-- Splitting Finset (Fin (a + b)) ≃ Finset (Fin a) × Finset (Fin b)
private def finAddEquiv (a b : ℕ) : Finset (Fin (a + b)) ≃ Finset (Fin a) × Finset (Fin b) where
  toFun S := (Finset.univ.filter (fun i : Fin a => Fin.castAdd b i ∈ S),
              Finset.univ.filter (fun j : Fin b => Fin.natAdd a j ∈ S))
  invFun p := p.1.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ ∪
              p.2.map ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    by_cases hx : x.1 < a
    · constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, _, hj⟩)
        · exact hi
        · exfalso; have := congrArg Fin.val hj; simp at this; omega
      · intro hS
        left
        exact ⟨⟨x.1, hx⟩, by simpa using hS, Fin.ext rfl⟩
    · constructor
      · rintro (⟨i, _, hi⟩ | ⟨j, hj, rfl⟩)
        · exfalso; have := congrArg Fin.val hi; simp at this; omega
        · exact hj
      · intro hS
        right
        refine ⟨⟨x.1 - a, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        have heq : Fin.natAdd a ⟨x.1 - a, by omega⟩ = x := Fin.ext (by simp; omega)
        rwa [heq]
  right_inv p := by
    apply Prod.ext
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
        · exact Fin.castAdd_injective a b h ▸ hi'
        · exfalso; have := congrArg Fin.val h; simp at this; omega
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · exact Fin.natAdd_injective b a h ▸ hj'
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩

private lemma finAddEquiv_symm_card (a b : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b)) :
    ((finAddEquiv a b).symm (A, B)).card = A.card + B.card := by
  dsimp [finAddEquiv]
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
  rcases hx1 with ⟨i, _, rfl⟩
  rcases hx2 with ⟨j, _, h⟩
  have := congrArg Fin.val h
  simp at this
  omega

private lemma mem_finAddEquiv_symm_lt (a b : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (x : Fin (a + b)) (hx : x.1 < a) :
    x ∈ (finAddEquiv a b).symm (A, B) ↔ ⟨x.1, hx⟩ ∈ A := by
  dsimp [finAddEquiv]
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨j, _, h⟩)
    · have : i = ⟨x.1, hx⟩ := Fin.ext (by simpa using congrArg Fin.val h)
      exact this ▸ hi
    · exfalso; have := congrArg Fin.val h; simp at this; omega
  · intro hA
    exact Or.inl ⟨⟨x.1, hx⟩, hA, Fin.ext rfl⟩

private lemma mem_finAddEquiv_symm_ge (a b : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (x : Fin (a + b)) (hx : a ≤ x.1) :
    x ∈ (finAddEquiv a b).symm (A, B) ↔ ⟨x.1 - a, by omega⟩ ∈ B := by
  dsimp [finAddEquiv]
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨i, _, h⟩ | ⟨j, hj, h⟩)
    · exfalso; have := congrArg Fin.val h; simp at this; omega
    · have hval : j.1 + a = x.1 := by
        have := congrArg Fin.val h
        simpa [Fin.natAdd, add_comm] using this
      have hj_eq : j = ⟨x.1 - a, by omega⟩ := Fin.ext (show j.1 = x.1 - a by omega)
      exact hj_eq ▸ hj
  · intro hB
    exact Or.inr ⟨⟨x.1 - a, by omega⟩, hB, Fin.ext (by simp; omega)⟩

-- Local component domination predicates
private def domK2 (s : Finset (Fin 2)) : Bool :=
  (0 : Fin 2) ∈ s || (1 : Fin 2) ∈ s

private def domStar2 (s : Finset (Fin 3)) : Bool :=
  (0 : Fin 3) ∈ s || ((1 : Fin 3) ∈ s && (2 : Fin 3) ∈ s)

private def domStar5 (s : Finset (Fin 6)) : Bool :=
  (0 : Fin 6) ∈ s || ((1 : Fin 6) ∈ s && (2 : Fin 6) ∈ s && (3 : Fin 6) ∈ s &&
    (4 : Fin 6) ∈ s && (5 : Fin 6) ∈ s)

private def domC9Mask (k : ℕ) : Bool :=
  (k.testBit 0 || k.testBit 1) &&
  (k.testBit 0 || k.testBit 2 || k.testBit 3) &&
  (k.testBit 2 || k.testBit 3 || k.testBit 4) &&
  (k.testBit 3 || k.testBit 4 || k.testBit 5 || k.testBit 7) &&
  (k.testBit 4 || k.testBit 5 || k.testBit 6) &&
  (k.testBit 5 || k.testBit 6) &&
  (k.testBit 4 || k.testBit 7 || k.testBit 8) &&
  (k.testBit 7 || k.testBit 8)

private def domC9 (s : Finset (Fin 9)) : Bool :=
  domC9Mask (finsetToMask s).1

private def coreDomMask (sc : ℕ) (r0 r1 r2 r3 r4 r5 r6 r7 : Bool) : Bool :=
  (sc.testBit 0 || sc.testBit 1 || sc.testBit 3 || r0 || r4) &&
  (sc.testBit 0 || sc.testBit 1 || sc.testBit 2 || r4 || r5) &&
  (sc.testBit 1 || sc.testBit 2 || sc.testBit 3 || r1 || r2 || r3 || r5 || r6) &&
  (sc.testBit 0 || sc.testBit 2 || sc.testBit 3 || r6 || r7)

private def coreDomBool (sc : Finset (Fin 4))
    (r0 r1 r2 r3 r4 r5 r6 r7 : Bool) : Bool :=
  coreDomMask (finsetToMask sc).1 r0 r1 r2 r3 r4 r5 r6 r7

private def wK2 (b : Bool) : ℤ := if b then 12 else -4
private def wStar2 (b : Bool) : ℤ := if b then -36 else 16
private def wStar5 (b : Bool) : ℤ := if b then 972 else -1024
private def wC9 (b : Bool) : ℤ := if b then -20736 else 5888

private def sumRangeZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumRangeZ f n + f n

private lemma sum_fin_eq_sumRangeZ {N : ℕ} (f : ℕ → ℤ) :
    (Finset.univ : Finset (Fin N)).sum (fun k => f k.1) = sumRangeZ f N := by
  rw [Fin.sum_univ_eq_sum_range]
  induction N with
  | zero => simp [sumRangeZ]
  | succ n ih => rw [Finset.sum_range_succ, ih, sumRangeZ]

private lemma sumRangeZ_shift (f : ℕ → ℤ) (a b : ℕ) :
    sumRangeZ f (a + b) = sumRangeZ f a + sumRangeZ (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [sumRangeZ]
  | succ n ih => rw [Nat.add_succ, sumRangeZ, sumRangeZ, ih]; ring

private lemma sumRangeZ_16_mul (f : ℕ → ℤ) (n : ℕ) :
    sumRangeZ f (16 * n) = sumRangeZ (fun k =>
      f (16 * k) + f (16 * k + 1) + f (16 * k + 2) + f (16 * k + 3) +
      f (16 * k + 4) + f (16 * k + 5) + f (16 * k + 6) + f (16 * k + 7) +
      f (16 * k + 8) + f (16 * k + 9) + f (16 * k + 10) + f (16 * k + 11) +
      f (16 * k + 12) + f (16 * k + 13) + f (16 * k + 14) + f (16 * k + 15)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h16 : 16 * (m + 1) = 16 * m + 16 := by omega
    rw [h16, sumRangeZ_shift, ih, sumRangeZ]
    simp only [sumRangeZ]
    ring


private lemma sum_K2 (b : Bool) :
    (Finset.univ : Finset (Finset (Fin 2))).sum
      (fun s => if domK2 s = true ∧ decide ((0 : Fin 2) ∈ s) = b then (-4 : ℤ) ^ s.card else 0) = wK2 b := by
  rw [sum_finset_eq_sum_mask]
  have hrew : ∀ k : Fin (2 ^ 2),
      (if domK2 (maskToFinset k) = true ∧ decide ((0 : Fin 2) ∈ maskToFinset k) = b
        then (-4 : ℤ) ^ (maskToFinset k).card else 0) =
      (if (k.1.testBit 0 || k.1.testBit 1) = true ∧ k.1.testBit 0 = b
        then (-4 : ℤ) ^ popCount k.1 2 else 0) := by
    intro k; rw [maskToFinset_card]; simp [domK2, maskToFinset]
  simp_rw [hrew]
  rw [sum_fin_eq_sumRangeZ (f := fun k =>
    if (k.testBit 0 || k.testBit 1) = true ∧ k.testBit 0 = b then (-4 : ℤ) ^ popCount k 2 else 0)]
  cases b <;> decide

private lemma sum_Star2 (b : Bool) :
    (Finset.univ : Finset (Finset (Fin 3))).sum
      (fun s => if domStar2 s = true ∧ decide ((0 : Fin 3) ∈ s) = b then (-4 : ℤ) ^ s.card else 0) = wStar2 b := by
  rw [sum_finset_eq_sum_mask]
  have hrew : ∀ k : Fin (2 ^ 3),
      (if domStar2 (maskToFinset k) = true ∧ decide ((0 : Fin 3) ∈ maskToFinset k) = b
        then (-4 : ℤ) ^ (maskToFinset k).card else 0) =
      (if (k.1.testBit 0 || (k.1.testBit 1 && k.1.testBit 2)) = true ∧ k.1.testBit 0 = b
        then (-4 : ℤ) ^ popCount k.1 3 else 0) := by
    intro k; rw [maskToFinset_card]; simp [domStar2, maskToFinset]
  simp_rw [hrew]
  rw [sum_fin_eq_sumRangeZ (f := fun k =>
    if (k.testBit 0 || (k.testBit 1 && k.testBit 2)) = true ∧ k.testBit 0 = b
      then (-4 : ℤ) ^ popCount k 3 else 0)]
  cases b <;> decide

private lemma sum_Star5 (b : Bool) :
    (Finset.univ : Finset (Finset (Fin 6))).sum
      (fun s => if domStar5 s = true ∧ decide ((0 : Fin 6) ∈ s) = b then (-4 : ℤ) ^ s.card else 0) = wStar5 b := by
  rw [sum_finset_eq_sum_mask]
  have hrew : ∀ k : Fin (2 ^ 6),
      (if domStar5 (maskToFinset k) = true ∧ decide ((0 : Fin 6) ∈ maskToFinset k) = b
        then (-4 : ℤ) ^ (maskToFinset k).card else 0) =
      (if (k.1.testBit 0 || (k.1.testBit 1 && k.1.testBit 2 && k.1.testBit 3 && k.1.testBit 4 && k.1.testBit 5)) = true ∧
          k.1.testBit 0 = b
        then (-4 : ℤ) ^ popCount k.1 6 else 0) := by
    intro k; rw [maskToFinset_card]; simp [domStar5, maskToFinset]
  simp_rw [hrew]
  rw [sum_fin_eq_sumRangeZ (f := fun k =>
    if (k.testBit 0 || (k.testBit 1 && k.testBit 2 && k.testBit 3 && k.testBit 4 && k.testBit 5)) = true ∧
        k.testBit 0 = b
      then (-4 : ℤ) ^ popCount k 6 else 0)]
  cases b <;> decide

private lemma sum_C9 (b : Bool) :
    (Finset.univ : Finset (Finset (Fin 9))).sum
      (fun s => if domC9 s = true ∧ decide ((0 : Fin 9) ∈ s) = b then (-4 : ℤ) ^ s.card else 0) = wC9 b := by
  rw [sum_finset_eq_sum_mask]
  have hrew : ∀ k : Fin (2 ^ 9),
      (if domC9 (maskToFinset k) = true ∧ decide ((0 : Fin 9) ∈ maskToFinset k) = b
        then (-4 : ℤ) ^ (maskToFinset k).card else 0) =
      (if domC9Mask k.1 = true ∧ k.1.testBit 0 = b
        then (-4 : ℤ) ^ popCount k.1 9 else 0) := by
    intro k
    rw [maskToFinset_card]
    have h1 : domC9 (maskToFinset k) = domC9Mask k.1 := by
      unfold domC9
      have : finsetToMask (maskToFinset k) = k := (bitmaskEquiv 9).left_inv k
      rw [this]
    have h2 : decide ((0 : Fin 9) ∈ maskToFinset k) = k.1.testBit 0 := by simp [maskToFinset]
    rw [h1, h2]
  simp_rw [hrew]
  rw [sum_fin_eq_sumRangeZ (f := fun k =>
    if domC9Mask k = true ∧ k.testBit 0 = b then (-4 : ℤ) ^ popCount k 9 else 0)]
  rw [show (2 ^ 9 : ℕ) = 16 * 32 from rfl, sumRangeZ_16_mul]
  cases b <;> decide

-- Factored 128-term outer sum (instant algebraic reduction, zero 4096-term decide!)
private def innerCore (sc : ℕ) (sr : ℕ) : ℤ :=
  if coreDomMask sc
      (sr.testBit 0) (sr.testBit 1) (sr.testBit 2) (sr.testBit 3)
      (sr.testBit 4) (sr.testBit 5) (sr.testBit 6) (sr.testBit 7) = true
  then wK2 (sr.testBit 0) * wK2 (sr.testBit 1) * wK2 (sr.testBit 2) * wK2 (sr.testBit 3) *
    wStar5 (sr.testBit 4) * wStar2 (sr.testBit 5) * wStar2 (sr.testBit 6) * wC9 (sr.testBit 7)
  else 0

private def outerTerm (sc : ℕ) (r4 r5 r6 : Bool) : ℤ :=
  let c0 := sc.testBit 0 || sc.testBit 1 || sc.testBit 3 || r4
  let c1 := sc.testBit 0 || sc.testBit 1 || sc.testBit 2 || r4 || r5
  let c2 := sc.testBit 1 || sc.testBit 2 || sc.testBit 3 || r5 || r6
  let c3 := sc.testBit 0 || sc.testBit 2 || sc.testBit 3 || r6
  if c1 then
    (if c0 then wK2 false + wK2 true else wK2 true) *
    (if c2 then (wK2 false + wK2 true) ^ 3 else (wK2 false + wK2 true) ^ 3 - wK2 false ^ 3) *
    wStar5 r4 * wStar2 r5 * wStar2 r6 *
    (if c3 then wC9 false + wC9 true else wC9 true)
  else 0

private lemma sumRangeZ_congr (f g : ℕ → ℤ) (N : ℕ) (h : ∀ k < N, f k = g k) :
    sumRangeZ f N = sumRangeZ g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeZ]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private lemma sumRangeZ_add (f g : ℕ → ℤ) (N : ℕ) :
    sumRangeZ (fun k => f k + g k) N = sumRangeZ f N + sumRangeZ g N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumRangeZ, ih]; ring

private def innerCoreB (b0 b1 b2 b3 : Bool) (sr : ℕ) : ℤ :=
  if ((b0 || b1 || b3 || sr.testBit 0 || sr.testBit 4) &&
      (b0 || b1 || b2 || sr.testBit 4 || sr.testBit 5) &&
      (b1 || b2 || b3 || sr.testBit 1 || sr.testBit 2 || sr.testBit 3 || sr.testBit 5 || sr.testBit 6) &&
      (b0 || b2 || b3 || sr.testBit 6 || sr.testBit 7)) = true
  then wK2 (sr.testBit 0) * wK2 (sr.testBit 1) * wK2 (sr.testBit 2) * wK2 (sr.testBit 3) *
    wStar5 (sr.testBit 4) * wStar2 (sr.testBit 5) * wStar2 (sr.testBit 6) * wC9 (sr.testBit 7)
  else 0

private def outerTermB (b0 b1 b2 b3 r4 r5 r6 : Bool) : ℤ :=
  let c0 := b0 || b1 || b3 || r4
  let c1 := b0 || b1 || b2 || r4 || r5
  let c2 := b1 || b2 || b3 || r5 || r6
  let c3 := b0 || b2 || b3 || r6
  if c1 then
    (if c0 then wK2 false + wK2 true else wK2 true) *
    (if c2 then (wK2 false + wK2 true) ^ 3 else (wK2 false + wK2 true) ^ 3 - wK2 false ^ 3) *
    wStar5 r4 * wStar2 r5 * wStar2 r6 *
    (if c3 then wC9 false + wC9 true else wC9 true)
  else 0

private lemma innerCoreB_block (b0 b1 b2 b3 : Bool) (k : Fin 8) :
    ((innerCoreB b0 b1 b2 b3 (16 * k.1) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 1) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 2) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 3) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 4) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 5) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 6) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 7) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 8) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 9) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 10) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 11) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 12) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 13) +
      innerCoreB b0 b1 b2 b3 (16 * k.1 + 14) + innerCoreB b0 b1 b2 b3 (16 * k.1 + 15)) +
     (innerCoreB b0 b1 b2 b3 (128 + 16 * k.1) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 1)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 2)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 3)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 4)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 5)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 6)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 7)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 8)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 9)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 10)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 11)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 12)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 13)) +
      innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 14)) + innerCoreB b0 b1 b2 b3 (128 + (16 * k.1 + 15)))) =
    outerTermB b0 b1 b2 b3 (k.1.testBit 0) (k.1.testBit 1) (k.1.testBit 2) := by
  fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma innerCore_sum_eq (sc : ℕ) :
    sumRangeZ (innerCore sc) 256 =
    (outerTerm sc false false false + outerTerm sc false false true) +
    (outerTerm sc false true false + outerTerm sc false true true) +
    (outerTerm sc true false false + outerTerm sc true false true) +
    (outerTerm sc true true false + outerTerm sc true true true) := by
  have heq : innerCore sc = innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) := by
    funext sr; rfl
  rw [heq]
  have h256 : (256 : ℕ) = 128 + 128 := rfl
  rw [h256, sumRangeZ_shift]
  have h128 : (128 : ℕ) = 16 * 8 := rfl
  rw [h128, sumRangeZ_16_mul, sumRangeZ_16_mul, ← sumRangeZ_add]
  have h8 : ∀ k < 8,
      ((innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 1) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 2) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 3) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 4) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 5) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 6) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 7) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 8) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 9) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 10) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 11) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 12) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 13) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 14) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (16 * k + 15)) +
       (innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + 16 * k) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 1)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 2)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 3)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 4)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 5)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 6)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 7)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 8)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 9)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 10)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 11)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 12)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 13)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 14)) +
        innerCoreB (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) (128 + (16 * k + 15)))) =
      outerTerm sc (k.testBit 0) (k.testBit 1) (k.testBit 2) := by
    intro k hk
    exact innerCoreB_block (sc.testBit 0) (sc.testBit 1) (sc.testBit 2) (sc.testBit 3) ⟨k, hk⟩
  rw [sumRangeZ_congr _ _ 8 h8]
  simp only [sumRangeZ]
  simp only [show (0 : ℕ).testBit 0 = false by decide, show (0 : ℕ).testBit 1 = false by decide,
    show (0 : ℕ).testBit 2 = false by decide,
    show (1 : ℕ).testBit 0 = true by decide, show (1 : ℕ).testBit 1 = false by decide,
    show (1 : ℕ).testBit 2 = false by decide,
    show (2 : ℕ).testBit 0 = false by decide, show (2 : ℕ).testBit 1 = true by decide,
    show (2 : ℕ).testBit 2 = false by decide,
    show (3 : ℕ).testBit 0 = true by decide, show (3 : ℕ).testBit 1 = true by decide,
    show (3 : ℕ).testBit 2 = false by decide,
    show (4 : ℕ).testBit 0 = false by decide, show (4 : ℕ).testBit 1 = false by decide,
    show (4 : ℕ).testBit 2 = true by decide,
    show (5 : ℕ).testBit 0 = true by decide, show (5 : ℕ).testBit 1 = false by decide,
    show (5 : ℕ).testBit 2 = true by decide,
    show (6 : ℕ).testBit 0 = false by decide, show (6 : ℕ).testBit 1 = true by decide,
    show (6 : ℕ).testBit 2 = true by decide,
    show (7 : ℕ).testBit 0 = true by decide, show (7 : ℕ).testBit 1 = true by decide,
    show (7 : ℕ).testBit 2 = true by decide]
  ring

private lemma outer_sum_zero_all :
    sumRangeZ (fun sc => (-4 : ℤ) ^ popCount sc 4 *
      ((outerTerm sc false false false + outerTerm sc false false true) +
       (outerTerm sc false true false + outerTerm sc false true true) +
       (outerTerm sc true false false + outerTerm sc true false true) +
       (outerTerm sc true true false + outerTerm sc true true true))) 16 = 0 := by
  decide

private def joinG33
    (sc : Finset (Fin 4)) (s0 s1 s2 s3 : Finset (Fin 2))
    (s4 : Finset (Fin 6)) (s5 s6 : Finset (Fin 3)) (s7 : Finset (Fin 9)) : Finset (Fin 33) :=
  (finAddEquiv 4 29).symm (sc,
    (finAddEquiv 2 27).symm (s0,
      (finAddEquiv 2 25).symm (s1,
        (finAddEquiv 2 23).symm (s2,
          (finAddEquiv 2 21).symm (s3,
            (finAddEquiv 6 15).symm (s4,
              (finAddEquiv 3 12).symm (s5,
                (finAddEquiv 3 9).symm (s6, s7))))))))

private lemma joinG33_card
    (sc : Finset (Fin 4)) (s0 s1 s2 s3 : Finset (Fin 2))
    (s4 : Finset (Fin 6)) (s5 s6 : Finset (Fin 3)) (s7 : Finset (Fin 9)) :
    (joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7).card =
    sc.card + s0.card + s1.card + s2.card + s3.card + s4.card + s5.card + s6.card + s7.card := by
  unfold joinG33
  rw [finAddEquiv_symm_card, finAddEquiv_symm_card, finAddEquiv_symm_card, finAddEquiv_symm_card,
    finAddEquiv_symm_card, finAddEquiv_symm_card, finAddEquiv_symm_card, finAddEquiv_symm_card]
  omega

private lemma mem_joinG33_iff
    (sc : Finset (Fin 4)) (s0 s1 s2 s3 : Finset (Fin 2))
    (s4 : Finset (Fin 6)) (s5 s6 : Finset (Fin 3)) (s7 : Finset (Fin 9)) (v : Fin 33) :
    v ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7 ↔
      (if h0 : v.1 < 4 then ⟨v.1, h0⟩ ∈ sc
      else if h1 : v.1 < 6 then ⟨v.1 - 4, by omega⟩ ∈ s0
      else if h2 : v.1 < 8 then ⟨v.1 - 6, by omega⟩ ∈ s1
      else if h3 : v.1 < 10 then ⟨v.1 - 8, by omega⟩ ∈ s2
      else if h4 : v.1 < 12 then ⟨v.1 - 10, by omega⟩ ∈ s3
      else if h5 : v.1 < 18 then ⟨v.1 - 12, by omega⟩ ∈ s4
      else if h6 : v.1 < 21 then ⟨v.1 - 18, by omega⟩ ∈ s5
      else if h7 : v.1 < 24 then ⟨v.1 - 21, by omega⟩ ∈ s6
      else ⟨v.1 - 24, by omega⟩ ∈ s7) := by
  unfold joinG33
  by_cases h0 : v.1 < 4
  · rw [dite_eq_left h0, mem_finAddEquiv_symm_lt 4 29 _ _ v h0]
  · rw [dite_eq_right h0, mem_finAddEquiv_symm_ge 4 29 _ _ v (by omega)]
    by_cases h1 : v.1 < 6
    · rw [dite_eq_left h1, mem_finAddEquiv_symm_lt 2 27 _ _ _ (by simp; omega)]
    · rw [dite_eq_right h1, mem_finAddEquiv_symm_ge 2 27 _ _ _ (by simp; omega)]
      by_cases h2 : v.1 < 8
      · rw [dite_eq_left h2, mem_finAddEquiv_symm_lt 2 25 _ _ _ (by simp; omega)]
        simp [Nat.sub_sub]
      · rw [dite_eq_right h2, mem_finAddEquiv_symm_ge 2 25 _ _ _ (by simp; omega)]
        by_cases h3 : v.1 < 10
        · rw [dite_eq_left h3, mem_finAddEquiv_symm_lt 2 23 _ _ _ (by simp; omega)]
          simp [Nat.sub_sub]
        · rw [dite_eq_right h3, mem_finAddEquiv_symm_ge 2 23 _ _ _ (by simp; omega)]
          by_cases h4 : v.1 < 12
          · rw [dite_eq_left h4, mem_finAddEquiv_symm_lt 2 21 _ _ _ (by simp; omega)]
            simp [Nat.sub_sub]
          · rw [dite_eq_right h4, mem_finAddEquiv_symm_ge 2 21 _ _ _ (by simp; omega)]
            by_cases h5 : v.1 < 18
            · rw [dite_eq_left h5, mem_finAddEquiv_symm_lt 6 15 _ _ _ (by simp; omega)]
              simp [Nat.sub_sub]
            · rw [dite_eq_right h5, mem_finAddEquiv_symm_ge 6 15 _ _ _ (by simp; omega)]
              by_cases h6 : v.1 < 21
              · rw [dite_eq_left h6, mem_finAddEquiv_symm_lt 3 12 _ _ _ (by simp; omega)]
                simp [Nat.sub_sub]
              · rw [dite_eq_right h6, mem_finAddEquiv_symm_ge 3 12 _ _ _ (by simp; omega)]
                by_cases h7 : v.1 < 24
                · rw [dite_eq_left h7, mem_finAddEquiv_symm_lt 3 9 _ _ _ (by simp; omega)]
                  simp [Nat.sub_sub]
                · rw [dite_eq_right h7, mem_finAddEquiv_symm_ge 3 9 _ _ _ (by simp; omega)]
                  simp [Nat.sub_sub]

private lemma domC9_iff (s7 : Finset (Fin 9)) :
    domC9 s7 = true ↔
      ((0 : Fin 9) ∈ s7 ∨ (1 : Fin 9) ∈ s7) ∧
      ((0 : Fin 9) ∈ s7 ∨ (2 : Fin 9) ∈ s7 ∨ (3 : Fin 9) ∈ s7) ∧
      ((2 : Fin 9) ∈ s7 ∨ (3 : Fin 9) ∈ s7 ∨ (4 : Fin 9) ∈ s7) ∧
      ((3 : Fin 9) ∈ s7 ∨ (4 : Fin 9) ∈ s7 ∨ (5 : Fin 9) ∈ s7 ∨ (7 : Fin 9) ∈ s7) ∧
      ((4 : Fin 9) ∈ s7 ∨ (5 : Fin 9) ∈ s7 ∨ (6 : Fin 9) ∈ s7) ∧
      ((5 : Fin 9) ∈ s7 ∨ (6 : Fin 9) ∈ s7) ∧
      ((4 : Fin 9) ∈ s7 ∨ (7 : Fin 9) ∈ s7 ∨ (8 : Fin 9) ∈ s7) ∧
      ((7 : Fin 9) ∈ s7 ∨ (8 : Fin 9) ∈ s7) := by
  unfold domC9 domC9Mask finsetToMask
  have h0 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 0 = decide ((0 : Fin 9) ∈ s7) := testBit_finset_sum s7 0
  have h1 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 1 = decide ((1 : Fin 9) ∈ s7) := testBit_finset_sum s7 1
  have h2 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 2 = decide ((2 : Fin 9) ∈ s7) := testBit_finset_sum s7 2
  have h3 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 3 = decide ((3 : Fin 9) ∈ s7) := testBit_finset_sum s7 3
  have h4 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 4 = decide ((4 : Fin 9) ∈ s7) := testBit_finset_sum s7 4
  have h5 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 5 = decide ((5 : Fin 9) ∈ s7) := testBit_finset_sum s7 5
  have h6 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 6 = decide ((6 : Fin 9) ∈ s7) := testBit_finset_sum s7 6
  have h7 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 7 = decide ((7 : Fin 9) ∈ s7) := testBit_finset_sum s7 7
  have h8 : (s7.sum (fun i : Fin 9 => 2 ^ i.1)).testBit 8 = decide ((8 : Fin 9) ∈ s7) := testBit_finset_sum s7 8
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

private lemma coreDomBool_iff (sc : Finset (Fin 4)) (r0 r1 r2 r3 r4 r5 r6 r7 : Bool) :
    coreDomBool sc r0 r1 r2 r3 r4 r5 r6 r7 = true ↔
      ((0 : Fin 4) ∈ sc ∨ (1 : Fin 4) ∈ sc ∨ (3 : Fin 4) ∈ sc ∨ r0 = true ∨ r4 = true) ∧
      ((0 : Fin 4) ∈ sc ∨ (1 : Fin 4) ∈ sc ∨ (2 : Fin 4) ∈ sc ∨ r4 = true ∨ r5 = true) ∧
      ((1 : Fin 4) ∈ sc ∨ (2 : Fin 4) ∈ sc ∨ (3 : Fin 4) ∈ sc ∨ r1 = true ∨ r2 = true ∨ r3 = true ∨ r5 = true ∨ r6 = true) ∧
      ((0 : Fin 4) ∈ sc ∨ (2 : Fin 4) ∈ sc ∨ (3 : Fin 4) ∈ sc ∨ r6 = true ∨ r7 = true) := by
  unfold coreDomBool coreDomMask finsetToMask
  have h0 : (sc.sum (fun i : Fin 4 => 2 ^ i.1)).testBit 0 = decide ((0 : Fin 4) ∈ sc) := testBit_finset_sum sc 0
  have h1 : (sc.sum (fun i : Fin 4 => 2 ^ i.1)).testBit 1 = decide ((1 : Fin 4) ∈ sc) := testBit_finset_sum sc 1
  have h2 : (sc.sum (fun i : Fin 4 => 2 ^ i.1)).testBit 2 = decide ((2 : Fin 4) ∈ sc) := testBit_finset_sum sc 2
  have h3 : (sc.sum (fun i : Fin 4 => 2 ^ i.1)).testBit 3 = decide ((3 : Fin 4) ∈ sc) := testBit_finset_sum sc 3
  simp only [h0, h1, h2, h3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

private def closedNb33 (v : Fin 33) : Finset (Fin 33) :=
  match v.1 with
  | 0 => {0, 1, 3, 4, 12}
  | 1 => {0, 1, 2, 12, 18}
  | 2 => {1, 2, 3, 6, 8, 10, 18, 21}
  | 3 => {0, 2, 3, 21, 24}
  | 4 => {0, 4, 5}
  | 5 => {4, 5}
  | 6 => {2, 6, 7}
  | 7 => {6, 7}
  | 8 => {2, 8, 9}
  | 9 => {8, 9}
  | 10 => {2, 10, 11}
  | 11 => {10, 11}
  | 12 => {0, 1, 12, 13, 14, 15, 16, 17}
  | 13 => {12, 13} | 14 => {12, 14} | 15 => {12, 15} | 16 => {12, 16} | 17 => {12, 17}
  | 18 => {1, 2, 18, 19, 20}
  | 19 => {18, 19} | 20 => {18, 20}
  | 21 => {2, 3, 21, 22, 23}
  | 22 => {21, 22} | 23 => {21, 23}
  | 24 => {3, 24, 25, 26}
  | 25 => {24, 25}
  | 26 => {24, 26, 27}
  | 27 => {26, 27, 28}
  | 28 => {27, 28, 29, 31}
  | 29 => {28, 29, 30}
  | 30 => {29, 30}
  | 31 => {28, 31, 32}
  | 32 => {31, 32}
  | _ => ∅

private lemma closedNb33_eq : ∀ v : Fin 33,
    Finset.univ.filter (fun w : Fin 33 => w = v ∨ adjRel33 v w = true) = closedNb33 v := by
  decide

private lemma G33_dom_iff
    (sc : Finset (Fin 4)) (s0 s1 s2 s3 : Finset (Fin 2))
    (s4 : Finset (Fin 6)) (s5 s6 : Finset (Fin 3)) (s7 : Finset (Fin 9)) :
    (∀ v : Fin 33, v ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7 ∨
      ∃ w ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7, G33.Adj v w) ↔
    (coreDomBool sc
      (decide ((0 : Fin 2) ∈ s0)) (decide ((0 : Fin 2) ∈ s1))
      (decide ((0 : Fin 2) ∈ s2)) (decide ((0 : Fin 2) ∈ s3))
      (decide ((0 : Fin 6) ∈ s4)) (decide ((0 : Fin 3) ∈ s5))
      (decide ((0 : Fin 3) ∈ s6)) (decide ((0 : Fin 9) ∈ s7)) = true ∧
      domK2 s0 = true ∧ domK2 s1 = true ∧ domK2 s2 = true ∧ domK2 s3 = true ∧
      domStar5 s4 = true ∧ domStar2 s5 = true ∧ domStar2 s6 = true ∧ domC9 s7 = true) := by
  let S := joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7
  have hm : ∀ v : Fin 33, v ∈ S ↔ _ := mem_joinG33_iff sc s0 s1 s2 s3 s4 s5 s6 s7
  have hnb : ∀ v : Fin 33, (v ∈ S ∨ ∃ w ∈ S, G33.Adj v w) ↔ ∃ w ∈ closedNb33 v, w ∈ S := by
    intro v
    rw [← closedNb33_eq v]
    constructor
    · rintro (hv | ⟨w, hw, hadj⟩)
      · exact ⟨v, by simp, hv⟩
      · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hadj⟩, hw⟩
    · rintro ⟨w, hwf, hwS⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwf
      rcases hwf with rfl | hadj
      · exact Or.inl hwS
      · exact Or.inr ⟨w, hwS, hadj⟩
  change (∀ v : Fin 33, v ∈ S ∨ ∃ w ∈ S, G33.Adj v w) ↔ _
  simp_rw [hnb]
  simp only [domK2, domStar2, domStar5, coreDomBool_iff, domC9_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  have m0 : (0 : Fin 33) ∈ S ↔ (0 : Fin 4) ∈ sc := by rw [hm]; simp
  have m1 : (1 : Fin 33) ∈ S ↔ (1 : Fin 4) ∈ sc := by rw [hm]; simp
  have m2 : (2 : Fin 33) ∈ S ↔ (2 : Fin 4) ∈ sc := by rw [hm]; simp
  have m3 : (3 : Fin 33) ∈ S ↔ (3 : Fin 4) ∈ sc := by rw [hm]; simp
  have m4 : (4 : Fin 33) ∈ S ↔ (0 : Fin 2) ∈ s0 := by rw [hm]; simp
  have m5 : (5 : Fin 33) ∈ S ↔ (1 : Fin 2) ∈ s0 := by rw [hm]; simp
  have m6 : (6 : Fin 33) ∈ S ↔ (0 : Fin 2) ∈ s1 := by rw [hm]; simp
  have m7 : (7 : Fin 33) ∈ S ↔ (1 : Fin 2) ∈ s1 := by rw [hm]; simp
  have m8 : (8 : Fin 33) ∈ S ↔ (0 : Fin 2) ∈ s2 := by rw [hm]; simp
  have m9 : (9 : Fin 33) ∈ S ↔ (1 : Fin 2) ∈ s2 := by rw [hm]; simp
  have m10 : (10 : Fin 33) ∈ S ↔ (0 : Fin 2) ∈ s3 := by rw [hm]; simp
  have m11 : (11 : Fin 33) ∈ S ↔ (1 : Fin 2) ∈ s3 := by rw [hm]; simp
  have m12 : (12 : Fin 33) ∈ S ↔ (0 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m13 : (13 : Fin 33) ∈ S ↔ (1 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m14 : (14 : Fin 33) ∈ S ↔ (2 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m15 : (15 : Fin 33) ∈ S ↔ (3 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m16 : (16 : Fin 33) ∈ S ↔ (4 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m17 : (17 : Fin 33) ∈ S ↔ (5 : Fin 6) ∈ s4 := by rw [hm]; simp
  have m18 : (18 : Fin 33) ∈ S ↔ (0 : Fin 3) ∈ s5 := by rw [hm]; simp
  have m19 : (19 : Fin 33) ∈ S ↔ (1 : Fin 3) ∈ s5 := by rw [hm]; simp
  have m20 : (20 : Fin 33) ∈ S ↔ (2 : Fin 3) ∈ s5 := by rw [hm]; simp
  have m21 : (21 : Fin 33) ∈ S ↔ (0 : Fin 3) ∈ s6 := by rw [hm]; simp
  have m22 : (22 : Fin 33) ∈ S ↔ (1 : Fin 3) ∈ s6 := by rw [hm]; simp
  have m23 : (23 : Fin 33) ∈ S ↔ (2 : Fin 3) ∈ s6 := by rw [hm]; simp
  have m24 : (24 : Fin 33) ∈ S ↔ (0 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m25 : (25 : Fin 33) ∈ S ↔ (1 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m26 : (26 : Fin 33) ∈ S ↔ (2 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m27 : (27 : Fin 33) ∈ S ↔ (3 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m28 : (28 : Fin 33) ∈ S ↔ (4 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m29 : (29 : Fin 33) ∈ S ↔ (5 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m30 : (30 : Fin 33) ∈ S ↔ (6 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m31 : (31 : Fin 33) ∈ S ↔ (7 : Fin 9) ∈ s7 := by rw [hm]; simp
  have m32 : (32 : Fin 33) ∈ S ↔ (8 : Fin 9) ∈ s7 := by rw [hm]; simp
  have nb0 : closedNb33 0 = {0, 1, 3, 4, 12} := rfl
  have nb1 : closedNb33 1 = {0, 1, 2, 12, 18} := rfl
  have nb2 : closedNb33 2 = {1, 2, 3, 6, 8, 10, 18, 21} := rfl
  have nb3 : closedNb33 3 = {0, 2, 3, 21, 24} := rfl
  have nb4 : closedNb33 4 = {0, 4, 5} := rfl
  have nb5 : closedNb33 5 = {4, 5} := rfl
  have nb6 : closedNb33 6 = {2, 6, 7} := rfl
  have nb7 : closedNb33 7 = {6, 7} := rfl
  have nb8 : closedNb33 8 = {2, 8, 9} := rfl
  have nb9 : closedNb33 9 = {8, 9} := rfl
  have nb10 : closedNb33 10 = {2, 10, 11} := rfl
  have nb11 : closedNb33 11 = {10, 11} := rfl
  have nb12 : closedNb33 12 = {0, 1, 12, 13, 14, 15, 16, 17} := rfl
  have nb13 : closedNb33 13 = {12, 13} := rfl
  have nb14 : closedNb33 14 = {12, 14} := rfl
  have nb15 : closedNb33 15 = {12, 15} := rfl
  have nb16 : closedNb33 16 = {12, 16} := rfl
  have nb17 : closedNb33 17 = {12, 17} := rfl
  have nb18 : closedNb33 18 = {1, 2, 18, 19, 20} := rfl
  have nb19 : closedNb33 19 = {18, 19} := rfl
  have nb20 : closedNb33 20 = {18, 20} := rfl
  have nb21 : closedNb33 21 = {2, 3, 21, 22, 23} := rfl
  have nb22 : closedNb33 22 = {21, 22} := rfl
  have nb23 : closedNb33 23 = {21, 23} := rfl
  have nb24 : closedNb33 24 = {3, 24, 25, 26} := rfl
  have nb25 : closedNb33 25 = {24, 25} := rfl
  have nb26 : closedNb33 26 = {24, 26, 27} := rfl
  have nb27 : closedNb33 27 = {26, 27, 28} := rfl
  have nb28 : closedNb33 28 = {27, 28, 29, 31} := rfl
  have nb29 : closedNb33 29 = {28, 29, 30} := rfl
  have nb30 : closedNb33 30 = {29, 30} := rfl
  have nb31 : closedNb33 31 = {28, 31, 32} := rfl
  have nb32 : closedNb33 32 = {31, 32} := rfl
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h5 := h 5; have h7 := h 7; have h9 := h 9; have h11 := h 11
    have h13 := h 13; have h14 := h 14; have h15 := h 15; have h16 := h 16; have h17 := h 17
    have h19 := h 19; have h20 := h 20; have h22 := h 22; have h23 := h 23
    have h25 := h 25; have h26 := h 26; have h27 := h 27; have h28 := h 28
    have h29 := h 29; have h30 := h 30; have h31 := h 31; have h32 := h 32
    rw [nb0] at h0; rw [nb1] at h1; rw [nb2] at h2; rw [nb3] at h3
    rw [nb5] at h5; rw [nb7] at h7; rw [nb9] at h9; rw [nb11] at h11
    rw [nb13] at h13; rw [nb14] at h14; rw [nb15] at h15; rw [nb16] at h16; rw [nb17] at h17
    rw [nb19] at h19; rw [nb20] at h20; rw [nb22] at h22; rw [nb23] at h23
    rw [nb25] at h25; rw [nb26] at h26; rw [nb27] at h27; rw [nb28] at h28
    rw [nb29] at h29; rw [nb30] at h30; rw [nb31] at h31; rw [nb32] at h32
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19,
      m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32] at h0 h1 h2 h3 h5 h7 h9 h11 h13 h14 h15 h16 h17 h19 h20 h22 h23 h25 h26 h27 h28 h29 h30 h31 h32
    refine ⟨⟨h0, h1, h2, h3⟩, h5, h7, h9, h11, ?_, ?_, ?_,
      ⟨h25, h26, h27, h28, h29, h30, h31, h32⟩⟩
    · by_cases h12 : (0 : Fin 6) ∈ s4
      · exact Or.inl h12
      · exact Or.inr ⟨⟨⟨⟨h13.resolve_left h12, h14.resolve_left h12⟩, h15.resolve_left h12⟩,
          h16.resolve_left h12⟩, h17.resolve_left h12⟩
    · by_cases h18 : (0 : Fin 3) ∈ s5
      · exact Or.inl h18
      · exact Or.inr ⟨h19.resolve_left h18, h20.resolve_left h18⟩
    · by_cases h21 : (0 : Fin 3) ∈ s6
      · exact Or.inl h21
      · exact Or.inr ⟨h22.resolve_left h21, h23.resolve_left h21⟩
  · rintro ⟨⟨c0, c1, c2, c3⟩, k0, k1, k2, k3, st4, st5, st6,
      ⟨d25, d26, d27, d28, d29, d30, d31, d32⟩⟩ v
    fin_cases v
    all_goals dsimp only [closedNb33]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m0, m1, m3, m4, m12]; exact c0
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m0, m1, m2, m12, m18]; exact c1
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m1, m2, m3, m6, m8, m10, m18, m21]; exact c2
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m0, m2, m3, m21, m24]; exact c3
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m0, m4, m5]; exact Or.inr k0
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m4, m5]; exact k0
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m2, m6, m7]; exact Or.inr k1
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m6, m7]; exact k1
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m2, m8, m9]; exact Or.inr k2
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m8, m9]; exact k2
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m2, m10, m11]; exact Or.inr k3
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m10, m11]; exact k3
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m0, m1, m12, m13, m14, m15, m16, m17]; rcases st4 with h | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m12, m13]; rcases st4 with h | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m12, m14]; rcases st4 with h | ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m12, m15]; rcases st4 with h | ⟨⟨⟨_, h⟩, _⟩, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m12, m16]; rcases st4 with h | ⟨⟨_, h⟩, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m12, m17]; rcases st4 with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m1, m2, m18, m19, m20]; rcases st5 with h | ⟨h, _⟩ <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m18, m19]; rcases st5 with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m18, m20]; rcases st5 with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m2, m3, m21, m22, m23]; rcases st6 with h | ⟨h, _⟩ <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m21, m22]; rcases st6 with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m21, m23]; rcases st6 with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m3, m24, m25, m26]; rcases d25 with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m24, m25]; exact d25
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m24, m26, m27]; exact d26
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m26, m27, m28]; exact d27
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m27, m28, m29, m31]; exact d28
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m28, m29, m30]; exact d29
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m29, m30]; exact d30
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m28, m31, m32]; exact d31
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, m31, m32]; exact d32

private lemma factor_sum_last {α β : Type*} [Fintype α] [Fintype β]
    (g : β → ℤ) (h : α → β → ℤ) (c : β → ℤ) (hc : ∀ b, (Finset.univ : Finset α).sum (fun a => h a b) = c b) :
    (Finset.univ : Finset α).sum (fun a => (Finset.univ : Finset β).sum (fun b => g b * h a b)) =
    (Finset.univ : Finset β).sum (fun b => g b * c b) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, hc b]

private lemma factor_sum_8
    {A0 A1 A2 A3 A4 A5 A6 A7 B : Type}
    [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3]
    [Fintype A4] [Fintype A5] [Fintype A6] [Fintype A7] [Fintype B]
    (g : B → ℤ)
    (f0 : A0 → B → ℤ) (f1 : A1 → B → ℤ) (f2 : A2 → B → ℤ) (f3 : A3 → B → ℤ)
    (f4 : A4 → B → ℤ) (f5 : A5 → B → ℤ) (f6 : A6 → B → ℤ) (f7 : A7 → B → ℤ)
    (c0 c1 c2 c3 c4 c5 c6 c7 : B → ℤ)
    (h0 : ∀ b, (Finset.univ : Finset A0).sum (fun a => f0 a b) = c0 b)
    (h1 : ∀ b, (Finset.univ : Finset A1).sum (fun a => f1 a b) = c1 b)
    (h2 : ∀ b, (Finset.univ : Finset A2).sum (fun a => f2 a b) = c2 b)
    (h3 : ∀ b, (Finset.univ : Finset A3).sum (fun a => f3 a b) = c3 b)
    (h4 : ∀ b, (Finset.univ : Finset A4).sum (fun a => f4 a b) = c4 b)
    (h5 : ∀ b, (Finset.univ : Finset A5).sum (fun a => f5 a b) = c5 b)
    (h6 : ∀ b, (Finset.univ : Finset A6).sum (fun a => f6 a b) = c6 b)
    (h7 : ∀ b, (Finset.univ : Finset A7).sum (fun a => f7 a b) = c7 b) :
    (Finset.univ : Finset A0).sum (fun a0 =>
      (Finset.univ : Finset A1).sum (fun a1 =>
        (Finset.univ : Finset A2).sum (fun a2 =>
          (Finset.univ : Finset A3).sum (fun a3 =>
            (Finset.univ : Finset A4).sum (fun a4 =>
              (Finset.univ : Finset A5).sum (fun a5 =>
                (Finset.univ : Finset A6).sum (fun a6 =>
                  (Finset.univ : Finset A7).sum (fun a7 =>
                    (Finset.univ : Finset B).sum (fun b =>
                      g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b *
                      f4 a4 b * f5 a5 b * f6 a6 b * f7 a7 b))))))))) =
    (Finset.univ : Finset B).sum (fun b =>
      g b * c0 b * c1 b * c2 b * c3 b * c4 b * c5 b * c6 b * c7 b) := by
  have step : ∀ {α : Type} [Fintype α] (G : B → ℤ) (H : α → B → ℤ) (T : B → ℤ) (C : B → ℤ)
      (hC : ∀ b, (Finset.univ : Finset α).sum (fun a => H a b) = C b),
      (Finset.univ : Finset α).sum (fun a => (Finset.univ : Finset B).sum (fun b => G b * H a b * T b)) =
      (Finset.univ : Finset B).sum (fun b => G b * C b * T b) := by
    intro α _ G H T C hC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hC b]
  have s7 : ∀ a0 a1 a2 a3 a4 a5 a6,
      (Finset.univ : Finset A7).sum (fun a7 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * f5 a5 b * f6 a6 b * f7 a7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * f5 a5 b * f6 a6 b * c7 b) :=
    fun a0 a1 a2 a3 a4 a5 a6 => factor_sum_last _ f7 c7 h7
  simp_rw [s7]
  have s6 : ∀ a0 a1 a2 a3 a4 a5,
      (Finset.univ : Finset A6).sum (fun a6 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * f5 a5 b * f6 a6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * f5 a5 b * c6 b * c7 b) :=
    fun a0 a1 a2 a3 a4 a5 => step _ f6 c7 c6 h6
  simp_rw [s6]
  have s5 : ∀ a0 a1 a2 a3 a4,
      (Finset.univ : Finset A5).sum (fun a5 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * f5 a5 b * c6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * c5 b * c6 b * c7 b) := by
    intro a0 a1 a2 a3 a4
    have := step (fun b => g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b) f5 (fun b => c6 b * c7 b) c5 h5
    simpa [mul_assoc] using this
  simp_rw [s5]
  have s4 : ∀ a0 a1 a2 a3,
      (Finset.univ : Finset A4).sum (fun a4 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * f4 a4 b * c5 b * c6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * c4 b * c5 b * c6 b * c7 b) := by
    intro a0 a1 a2 a3
    have := step (fun b => g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b) f4 (fun b => c5 b * c6 b * c7 b) c4 h4
    simpa [mul_assoc] using this
  simp_rw [s4]
  have s3 : ∀ a0 a1 a2,
      (Finset.univ : Finset A3).sum (fun a3 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * f3 a3 b * c4 b * c5 b * c6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * c3 b * c4 b * c5 b * c6 b * c7 b) := by
    intro a0 a1 a2
    have := step (fun b => g b * f0 a0 b * f1 a1 b * f2 a2 b) f3 (fun b => c4 b * c5 b * c6 b * c7 b) c3 h3
    simpa [mul_assoc] using this
  simp_rw [s3]
  have s2 : ∀ a0 a1,
      (Finset.univ : Finset A2).sum (fun a2 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * f2 a2 b * c3 b * c4 b * c5 b * c6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * c2 b * c3 b * c4 b * c5 b * c6 b * c7 b) := by
    intro a0 a1
    have := step (fun b => g b * f0 a0 b * f1 a1 b) f2 (fun b => c3 b * c4 b * c5 b * c6 b * c7 b) c2 h2
    simpa [mul_assoc] using this
  simp_rw [s2]
  have s1 : ∀ a0,
      (Finset.univ : Finset A1).sum (fun a1 => (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * f1 a1 b * c2 b * c3 b * c4 b * c5 b * c6 b * c7 b)) =
      (Finset.univ : Finset B).sum (fun b =>
        g b * f0 a0 b * c1 b * c2 b * c3 b * c4 b * c5 b * c6 b * c7 b) := by
    intro a0
    have := step (fun b => g b * f0 a0 b) f1 (fun b => c2 b * c3 b * c4 b * c5 b * c6 b * c7 b) c1 h1
    simpa [mul_assoc] using this
  simp_rw [s1]
  have := step g f0 (fun b => c1 b * c2 b * c3 b * c4 b * c5 b * c6 b * c7 b) c0 h0
  simpa [mul_assoc] using this

private lemma domPoly_G33_eval_neg4 : (domPoly G33).eval (-4) = 0 := by
  classical
  unfold domPoly
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_filter]
  have hcast :
      ((Finset.univ : Finset (Finset (Fin 33))).sum (fun S =>
        if ∀ v : Fin 33, v ∈ S ∨ ∃ w ∈ S, G33.Adj v w then (-4 : ℚ) ^ S.card else 0)) =
      (((Finset.univ : Finset (Finset (Fin 33))).sum (fun S =>
        if ∀ v : Fin 33, v ∈ S ∨ ∃ w ∈ S, G33.Adj v w then (-4 : ℤ) ^ S.card else 0) : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hcast]
  suffices hZ : (Finset.univ : Finset (Finset (Fin 33))).sum (fun S =>
      if ∀ v : Fin 33, v ∈ S ∨ ∃ w ∈ S, G33.Adj v w then (-4 : ℤ) ^ S.card else 0) = 0 by
    rw [hZ]; simp
  have hsplit1 : ∀ {a b : ℕ} (f : Finset (Fin (a + b)) → ℤ),
      (Finset.univ : Finset (Finset (Fin (a + b)))).sum f =
      (Finset.univ : Finset (Finset (Fin a))).sum (fun A =>
        (Finset.univ : Finset (Finset (Fin b))).sum (fun B => f ((finAddEquiv a b).symm (A, B)))) := by
    intro a b f
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (finAddEquiv a b).symm _ _ (fun _ => rfl)).symm
  rw [hsplit1 (a := 4) (b := 29)]
  simp_rw [hsplit1 (a := 2) (b := 27), hsplit1 (a := 2) (b := 25), hsplit1 (a := 2) (b := 23),
    hsplit1 (a := 2) (b := 21), hsplit1 (a := 6) (b := 15), hsplit1 (a := 3) (b := 12),
    hsplit1 (a := 3) (b := 9)]
  have hbody : ∀ sc s0 s1 s2 s3 s4 s5 s6 s7,
      (if ∀ v : Fin 33, v ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7 ∨
          ∃ w ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7, G33.Adj v w
        then (-4 : ℤ) ^ (joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7).card else 0) =
      (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr =>
        (if coreDomBool sc
            (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
            (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) = true
          then (-4 : ℤ) ^ sc.card else 0) *
        (if domK2 s0 = true ∧ decide ((0 : Fin 2) ∈ s0) = sr.1.testBit 0 then (-4 : ℤ) ^ s0.card else 0) *
        (if domK2 s1 = true ∧ decide ((0 : Fin 2) ∈ s1) = sr.1.testBit 1 then (-4 : ℤ) ^ s1.card else 0) *
        (if domK2 s2 = true ∧ decide ((0 : Fin 2) ∈ s2) = sr.1.testBit 2 then (-4 : ℤ) ^ s2.card else 0) *
        (if domK2 s3 = true ∧ decide ((0 : Fin 2) ∈ s3) = sr.1.testBit 3 then (-4 : ℤ) ^ s3.card else 0) *
        (if domStar5 s4 = true ∧ decide ((0 : Fin 6) ∈ s4) = sr.1.testBit 4 then (-4 : ℤ) ^ s4.card else 0) *
        (if domStar2 s5 = true ∧ decide ((0 : Fin 3) ∈ s5) = sr.1.testBit 5 then (-4 : ℤ) ^ s5.card else 0) *
        (if domStar2 s6 = true ∧ decide ((0 : Fin 3) ∈ s6) = sr.1.testBit 6 then (-4 : ℤ) ^ s6.card else 0) *
        (if domC9 s7 = true ∧ decide ((0 : Fin 9) ∈ s7) = sr.1.testBit 7 then (-4 : ℤ) ^ s7.card else 0)) := by
    intro sc s0 s1 s2 s3 s4 s5 s6 s7
    let rSet : Finset (Fin 8) :=
      Finset.univ.filter (fun j : Fin 8 =>
        match j.1 with
        | 0 => (0 : Fin 2) ∈ s0
        | 1 => (0 : Fin 2) ∈ s1
        | 2 => (0 : Fin 2) ∈ s2
        | 3 => (0 : Fin 2) ∈ s3
        | 4 => (0 : Fin 6) ∈ s4
        | 5 => (0 : Fin 3) ∈ s5
        | 6 => (0 : Fin 3) ∈ s6
        | 7 => (0 : Fin 9) ∈ s7
        | _ => False)
    let sr0 : Fin (2 ^ 8) := finsetToMask rSet
    have hb0 : sr0.1.testBit 0 = decide ((0 : Fin 2) ∈ s0) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 0
    have hb1 : sr0.1.testBit 1 = decide ((0 : Fin 2) ∈ s1) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 1
    have hb2 : sr0.1.testBit 2 = decide ((0 : Fin 2) ∈ s2) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 2
    have hb3 : sr0.1.testBit 3 = decide ((0 : Fin 2) ∈ s3) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 3
    have hb4 : sr0.1.testBit 4 = decide ((0 : Fin 6) ∈ s4) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 4
    have hb5 : sr0.1.testBit 5 = decide ((0 : Fin 3) ∈ s5) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 5
    have hb6 : sr0.1.testBit 6 = decide ((0 : Fin 3) ∈ s6) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 6
    have hb7 : sr0.1.testBit 7 = decide ((0 : Fin 9) ∈ s7) := by
      simpa [sr0, finsetToMask, rSet] using testBit_finset_sum rSet 7
    rw [Finset.sum_eq_single sr0]
    · rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, if_congr (G33_dom_iff sc s0 s1 s2 s3 s4 s5 s6 s7) rfl rfl, joinG33_card]
      by_cases hall :
          coreDomBool sc (decide ((0 : Fin 2) ∈ s0)) (decide ((0 : Fin 2) ∈ s1))
            (decide ((0 : Fin 2) ∈ s2)) (decide ((0 : Fin 2) ∈ s3))
            (decide ((0 : Fin 6) ∈ s4)) (decide ((0 : Fin 3) ∈ s5))
            (decide ((0 : Fin 3) ∈ s6)) (decide ((0 : Fin 9) ∈ s7)) = true ∧
          domK2 s0 = true ∧ domK2 s1 = true ∧ domK2 s2 = true ∧ domK2 s3 = true ∧
          domStar5 s4 = true ∧ domStar2 s5 = true ∧ domStar2 s6 = true ∧ domC9 s7 = true
      · rcases hall with ⟨hc, h0, h1, h2, h3, h4, h5, h6, h7⟩
        simp only [hc, h0, h1, h2, h3, h4, h5, h6, h7, and_self, ite_true, pow_add]
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hall h))]
        by_cases hc : coreDomBool sc (decide ((0 : Fin 2) ∈ s0)) (decide ((0 : Fin 2) ∈ s1))
            (decide ((0 : Fin 2) ∈ s2)) (decide ((0 : Fin 2) ∈ s3))
            (decide ((0 : Fin 6) ∈ s4)) (decide ((0 : Fin 3) ∈ s5))
            (decide ((0 : Fin 3) ∈ s6)) (decide ((0 : Fin 9) ∈ s7)) = true
        swap; · simp [hc]
        by_cases h0 : domK2 s0 = true; swap; · simp [h0]
        by_cases h1 : domK2 s1 = true; swap; · simp [h1]
        by_cases h2 : domK2 s2 = true; swap; · simp [h2]
        by_cases h3 : domK2 s3 = true; swap; · simp [h3]
        by_cases h4 : domStar5 s4 = true; swap; · simp [h4]
        by_cases h5 : domStar2 s5 = true; swap; · simp [h5]
        by_cases h6 : domStar2 s6 = true; swap; · simp [h6]
        by_cases h7 : domC9 s7 = true; swap; · simp [h7]
        exact False.elim (hall ⟨hc, h0, h1, h2, h3, h4, h5, h6, h7⟩)
    · intro sr _ hne
      have hdiff : ∃ j : Fin 8, sr.1.testBit j.1 ≠ sr0.1.testBit j.1 := by
        by_contra hall
        push Not at hall
        apply hne
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < 8
        · exact hall ⟨k, hk⟩
        · have hlt1 : sr.1 < 2 ^ k := lt_of_lt_of_le sr.2 (Nat.pow_le_pow_right (by decide) (by omega))
          have hlt2 : sr0.1 < 2 ^ k := lt_of_lt_of_le sr0.2 (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
      obtain ⟨j, hj⟩ := hdiff
      fin_cases j
      · have : decide ((0 : Fin 2) ∈ s0) ≠ sr.1.testBit 0 := by rw [← hb0]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 2) ∈ s1) ≠ sr.1.testBit 1 := by rw [← hb1]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 2) ∈ s2) ≠ sr.1.testBit 2 := by rw [← hb2]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 2) ∈ s3) ≠ sr.1.testBit 3 := by rw [← hb3]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 6) ∈ s4) ≠ sr.1.testBit 4 := by rw [← hb4]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 3) ∈ s5) ≠ sr.1.testBit 5 := by rw [← hb5]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 3) ∈ s6) ≠ sr.1.testBit 6 := by rw [← hb6]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero, zero_mul]
      · have : decide ((0 : Fin 9) ∈ s7) ≠ sr.1.testBit 7 := by rw [← hb7]; exact hj.symm
        simp only [this, and_false, ite_false, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  change (Finset.univ : Finset (Finset (Fin 4))).sum (fun sc =>
    (Finset.univ : Finset (Finset (Fin 2))).sum (fun s0 =>
      (Finset.univ : Finset (Finset (Fin 2))).sum (fun s1 =>
        (Finset.univ : Finset (Finset (Fin 2))).sum (fun s2 =>
          (Finset.univ : Finset (Finset (Fin 2))).sum (fun s3 =>
            (Finset.univ : Finset (Finset (Fin 6))).sum (fun s4 =>
              (Finset.univ : Finset (Finset (Fin 3))).sum (fun s5 =>
                (Finset.univ : Finset (Finset (Fin 3))).sum (fun s6 =>
                  (Finset.univ : Finset (Finset (Fin 9))).sum (fun s7 =>
                    if ∀ v : Fin 33, v ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7 ∨
                        ∃ w ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7, G33.Adj v w
                      then (-4 : ℤ) ^ (joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7).card else 0))))))))) = 0
  have hstep1 :
      (Finset.univ : Finset (Finset (Fin 4))).sum (fun sc =>
        (Finset.univ : Finset (Finset (Fin 2))).sum (fun s0 =>
          (Finset.univ : Finset (Finset (Fin 2))).sum (fun s1 =>
            (Finset.univ : Finset (Finset (Fin 2))).sum (fun s2 =>
              (Finset.univ : Finset (Finset (Fin 2))).sum (fun s3 =>
                (Finset.univ : Finset (Finset (Fin 6))).sum (fun s4 =>
                  (Finset.univ : Finset (Finset (Fin 3))).sum (fun s5 =>
                    (Finset.univ : Finset (Finset (Fin 3))).sum (fun s6 =>
                      (Finset.univ : Finset (Finset (Fin 9))).sum (fun s7 =>
                        if ∀ v : Fin 33, v ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7 ∨
                            ∃ w ∈ joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7, G33.Adj v w
                          then (-4 : ℤ) ^ (joinG33 sc s0 s1 s2 s3 s4 s5 s6 s7).card else 0))))))))) =
      (Finset.univ : Finset (Finset (Fin 4))).sum (fun sc =>
        (Finset.univ : Finset (Finset (Fin 2))).sum (fun s0 =>
          (Finset.univ : Finset (Finset (Fin 2))).sum (fun s1 =>
            (Finset.univ : Finset (Finset (Fin 2))).sum (fun s2 =>
              (Finset.univ : Finset (Finset (Fin 2))).sum (fun s3 =>
                (Finset.univ : Finset (Finset (Fin 6))).sum (fun s4 =>
                  (Finset.univ : Finset (Finset (Fin 3))).sum (fun s5 =>
                    (Finset.univ : Finset (Finset (Fin 3))).sum (fun s6 =>
                      (Finset.univ : Finset (Finset (Fin 9))).sum (fun s7 =>
                        (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr =>
                          (if coreDomBool sc
                              (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
                              (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) = true
                            then (-4 : ℤ) ^ sc.card else 0) *
                          (if domK2 s0 = true ∧ decide ((0 : Fin 2) ∈ s0) = sr.1.testBit 0 then (-4 : ℤ) ^ s0.card else 0) *
                          (if domK2 s1 = true ∧ decide ((0 : Fin 2) ∈ s1) = sr.1.testBit 1 then (-4 : ℤ) ^ s1.card else 0) *
                          (if domK2 s2 = true ∧ decide ((0 : Fin 2) ∈ s2) = sr.1.testBit 2 then (-4 : ℤ) ^ s2.card else 0) *
                          (if domK2 s3 = true ∧ decide ((0 : Fin 2) ∈ s3) = sr.1.testBit 3 then (-4 : ℤ) ^ s3.card else 0) *
                          (if domStar5 s4 = true ∧ decide ((0 : Fin 6) ∈ s4) = sr.1.testBit 4 then (-4 : ℤ) ^ s4.card else 0) *
                          (if domStar2 s5 = true ∧ decide ((0 : Fin 3) ∈ s5) = sr.1.testBit 5 then (-4 : ℤ) ^ s5.card else 0) *
                          (if domStar2 s6 = true ∧ decide ((0 : Fin 3) ∈ s6) = sr.1.testBit 6 then (-4 : ℤ) ^ s6.card else 0) *
                          (if domC9 s7 = true ∧ decide ((0 : Fin 9) ∈ s7) = sr.1.testBit 7 then (-4 : ℤ) ^ s7.card else 0))))))))))) := by
    refine Finset.sum_congr rfl fun sc _ => ?_
    refine Finset.sum_congr rfl fun s0 _ => ?_
    refine Finset.sum_congr rfl fun s1 _ => ?_
    refine Finset.sum_congr rfl fun s2 _ => ?_
    refine Finset.sum_congr rfl fun s3 _ => ?_
    refine Finset.sum_congr rfl fun s4 _ => ?_
    refine Finset.sum_congr rfl fun s5 _ => ?_
    refine Finset.sum_congr rfl fun s6 _ => ?_
    refine Finset.sum_congr rfl fun s7 _ => ?_
    exact hbody sc s0 s1 s2 s3 s4 s5 s6 s7
  rw [hstep1]
  have hfac : ∀ sc : Finset (Fin 4),
      (Finset.univ : Finset (Finset (Fin 2))).sum (fun s0 =>
        (Finset.univ : Finset (Finset (Fin 2))).sum (fun s1 =>
          (Finset.univ : Finset (Finset (Fin 2))).sum (fun s2 =>
            (Finset.univ : Finset (Finset (Fin 2))).sum (fun s3 =>
              (Finset.univ : Finset (Finset (Fin 6))).sum (fun s4 =>
                (Finset.univ : Finset (Finset (Fin 3))).sum (fun s5 =>
                  (Finset.univ : Finset (Finset (Fin 3))).sum (fun s6 =>
                    (Finset.univ : Finset (Finset (Fin 9))).sum (fun s7 =>
                      (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr =>
                        (if coreDomBool sc
                            (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
                            (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) = true
                          then (-4 : ℤ) ^ sc.card else 0) *
                        (if domK2 s0 = true ∧ decide ((0 : Fin 2) ∈ s0) = sr.1.testBit 0 then (-4 : ℤ) ^ s0.card else 0) *
                        (if domK2 s1 = true ∧ decide ((0 : Fin 2) ∈ s1) = sr.1.testBit 1 then (-4 : ℤ) ^ s1.card else 0) *
                        (if domK2 s2 = true ∧ decide ((0 : Fin 2) ∈ s2) = sr.1.testBit 2 then (-4 : ℤ) ^ s2.card else 0) *
                        (if domK2 s3 = true ∧ decide ((0 : Fin 2) ∈ s3) = sr.1.testBit 3 then (-4 : ℤ) ^ s3.card else 0) *
                        (if domStar5 s4 = true ∧ decide ((0 : Fin 6) ∈ s4) = sr.1.testBit 4 then (-4 : ℤ) ^ s4.card else 0) *
                        (if domStar2 s5 = true ∧ decide ((0 : Fin 3) ∈ s5) = sr.1.testBit 5 then (-4 : ℤ) ^ s5.card else 0) *
                        (if domStar2 s6 = true ∧ decide ((0 : Fin 3) ∈ s6) = sr.1.testBit 6 then (-4 : ℤ) ^ s6.card else 0) *
                        (if domC9 s7 = true ∧ decide ((0 : Fin 9) ∈ s7) = sr.1.testBit 7 then (-4 : ℤ) ^ s7.card else 0)))))))))) =
      (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr =>
        (if coreDomBool sc
            (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
            (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) = true
          then (-4 : ℤ) ^ sc.card else 0) *
        wK2 (sr.1.testBit 0) * wK2 (sr.1.testBit 1) * wK2 (sr.1.testBit 2) * wK2 (sr.1.testBit 3) *
        wStar5 (sr.1.testBit 4) * wStar2 (sr.1.testBit 5) * wStar2 (sr.1.testBit 6) * wC9 (sr.1.testBit 7)) :=
    fun sc => factor_sum_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun sr => sum_K2 _) (fun sr => sum_K2 _) (fun sr => sum_K2 _) (fun sr => sum_K2 _)
      (fun sr => sum_Star5 _) (fun sr => sum_Star2 _) (fun sr => sum_Star2 _) (fun sr => sum_C9 _)
  rw [Finset.sum_congr rfl (fun sc _ => hfac sc)]
  rw [sum_finset_eq_sum_mask]
  have hclean :
      (Finset.univ : Finset (Fin (2 ^ 4))).sum (fun sc =>
        (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr =>
          (if coreDomBool (maskToFinset sc)
              (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
              (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) = true
            then (-4 : ℤ) ^ (maskToFinset sc).card else 0) *
          wK2 (sr.1.testBit 0) * wK2 (sr.1.testBit 1) * wK2 (sr.1.testBit 2) * wK2 (sr.1.testBit 3) *
          wStar5 (sr.1.testBit 4) * wStar2 (sr.1.testBit 5) * wStar2 (sr.1.testBit 6) * wC9 (sr.1.testBit 7))) =
      (Finset.univ : Finset (Fin (2 ^ 4))).sum (fun sc =>
        (-4 : ℤ) ^ popCount sc.1 4 *
        (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr => innerCore sc.1 sr.1)) := by
    refine Finset.sum_congr rfl fun sc _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sr _ => ?_
    have hcd : coreDomBool (maskToFinset sc)
        (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
        (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) =
        coreDomMask sc.1
        (sr.1.testBit 0) (sr.1.testBit 1) (sr.1.testBit 2) (sr.1.testBit 3)
        (sr.1.testBit 4) (sr.1.testBit 5) (sr.1.testBit 6) (sr.1.testBit 7) := by
      unfold coreDomBool
      have : finsetToMask (maskToFinset sc) = sc := (bitmaskEquiv 4).left_inv sc
      rw [this]
    rw [hcd, maskToFinset_card]
    unfold innerCore
    split_ifs <;> ring
  rw [hclean]
  have hinner : ∀ sc : Fin (2 ^ 4),
      (Finset.univ : Finset (Fin (2 ^ 8))).sum (fun sr => innerCore sc.1 sr.1) =
      (outerTerm sc.1 false false false + outerTerm sc.1 false false true) +
      (outerTerm sc.1 false true false + outerTerm sc.1 false true true) +
      (outerTerm sc.1 true false false + outerTerm sc.1 true false true) +
      (outerTerm sc.1 true true false + outerTerm sc.1 true true true) := by
    intro sc
    rw [sum_fin_eq_sumRangeZ (f := innerCore sc.1)]
    exact innerCore_sum_eq sc.1
  simp_rw [hinner]
  rw [sum_fin_eq_sumRangeZ (f := fun sc => (-4 : ℤ) ^ popCount sc 4 *
    ((outerTerm sc false false false + outerTerm sc false false true) +
     (outerTerm sc false true false + outerTerm sc false true true) +
     (outerTerm sc true false false + outerTerm sc true false true) +
     (outerTerm sc true true false + outerTerm sc true true true)))]
  exact outer_sum_zero_all

private lemma pF20_dvd_domPoly_blowUp5_G33 : pF20 ∣ domPoly (blowUp5 G33) := by
  have hdvd : (X - C (-4 : ℚ)) ∣ domPoly G33 :=
    Polynomial.dvd_iff_isRoot.mpr domPoly_G33_eval_neg4
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q.comp ((X + 1) ^ 5 - 1), ?_⟩
  rw [domPoly_blowUp5, hQ, Polynomial.mul_comp]
  congr 1
  simp only [pF20, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  ring_nf
  simp [map_ofNat]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨33 * 5, blowUp5 G33, pF20, ?_, ?_, ?_, ?_, ?_⟩
  · exact blowUp5_connected G33_connected
  · exact pF20_irreducible
  · exact pF20_natDegree
  · exact pF20_dvd_domPoly_blowUp5_G33
  · exact pF20_gal_card
