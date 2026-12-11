import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℚ),
      let dominatingSets := (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => ∀ v : Fin n, v ∈ S ∨ ∃ w ∈ S, G.Adj v w)
      let dominationPolynomial := dominatingSets.sum
        (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card)
      G.Connected ∧ Irreducible p ∧ p.natDegree = 5 ∧
        p ∣ dominationPolynomial ∧ Nat.card p.Gal = 20
