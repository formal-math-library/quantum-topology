import Canon.Export.FiniteType.CrossingCountMulOfPure.Statements
import Canon.Lemmas.Export.FiniteType.PureFirstExponent

/-!
# Additivity of crossing counts: proof

Proof of the statement in `Statements`.
-/

namespace Export

open Braid

/-- The crossing count is additive when the first factor is pure.

Route: on words,
`Braid.weightedExponent_append` for the cocycle rule and `Braid.weightedExponent_congr` for the
independence of the word, through `Export.weightedExponent_eq_add_of_pure`. -/
theorem crossingCount_mul_of_pure_proved {n : ℕ} {κ : Type*} (a b : BraidGroup n)
    (ha : a ∈ PureBraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b f z := by
  have key : ∀ c : BraidGroup n, BraidGroup.mk n
      (FreeGroup.mk (FreeGroup.toWord (BraidGroup.mk_surjective n c).choose)) = c := fun c => by
    rw [FreeGroup.mk_toWord]
    exact (BraidGroup.mk_surjective n c).choose_spec
  exact weightedExponent_eq_add_of_pure _ (by rw [key]; exact ha)
    (by rw [key, key, key]) f

end Export
