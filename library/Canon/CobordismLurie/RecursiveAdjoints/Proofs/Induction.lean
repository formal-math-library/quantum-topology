import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep

/-!
# The induction for adjoints by recursion

A condition on complete fold Segal spaces which agrees with adjoints for 1-morphisms and passes
to all spaces of arrows when the dimension goes up agrees with adjoints for `k`-morphisms for
`0 < k < n`.

## Main results

* `CobordismLurie.RecursiveAdjoints.iff_admitsAdjoints_of_step`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.RecursiveAdjoints

/-- A condition which agrees with adjoints for 1-morphisms and recurses through the spaces of
arrows is adjoints for `k`-morphisms. -/
theorem iff_admitsAdjoints_of_step
    {R : ∀ (_ : ℕ) {n : ℕ}, NUpleSimplicialSpace.{u} n → Prop}
    (base : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)), IsCompleteNFoldSegal X →
      (R 1 X ↔ AdmitsAdjoints 1 X))
    (step : ∀ {k n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)), IsCompleteNFoldSegal X →
      0 < k → k < n → (R (k + 1) X ↔ ∀ a b, R k (X.homSpace a b))) :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} n), IsCompleteNFoldSegal X →
      0 < k → k < n → (R k X ↔ AdmitsAdjoints k X) := by
  intro k
  induction k with
  | zero => intro n X _ hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro n X hX _ hkn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact base X hX
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [step X hX hk (by omega), admitsAdjoints_succ_iff hX hk (by omega)]
      exact forall_congr' fun a => forall_congr' fun b =>
        ih _ (isCompleteNFoldSegal_homSpace hX a b) hk (by omega)

end CobordismLurie.RecursiveAdjoints
