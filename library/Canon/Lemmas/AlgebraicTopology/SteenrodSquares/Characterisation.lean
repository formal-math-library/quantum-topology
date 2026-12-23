/-
The Steenrod squares are the operations with the seven properties.
-/
import Canon.Lemmas.AlgebraicTopology.SteenrodSquares.Unique

/-!
# The Steenrod squares as the operations with the seven properties

## Main results

* `AlgebraicTopology.isSteenrodSquares_iff`: a family of operations on the cohomology modulo 2 of
  all spaces has the seven properties exactly when it is the family of the squares `steenrodSq`.
-/

universe u

namespace AlgebraicTopology

/-- **The Steenrod squares are determined by their properties.**  Operations
`Sqⁱ : Hⁿ(X; ℤ/2) → Hⁿ⁺ⁱ(X; ℤ/2)` of all spaces `X` have the seven properties of
`AlgebraicTopology.IsSteenrodSquares` (naturality, additivity, the Cartan formula, stability, the
values on the classes of degree at most `i`, `Sq⁰ = id` and `Sq¹` the Bockstein homomorphism) if and
only if they are the squares `AlgebraicTopology.steenrodSq`. -/
theorem isSteenrodSquares_iff {Sq : ∀ (i : ℕ) {n m : ℕ}, n + i = m → ∀ (X : Type u)
      [TopologicalSpace X], relativeCohomology (ZMod 2) X (ZMod 2) ∅ n →
        relativeCohomology (ZMod 2) X (ZMod 2) ∅ m} :
    IsSteenrodSquares Sq ↔ ∀ (i : ℕ) {n m : ℕ} (h : n + i = m) (X : Type u) [TopologicalSpace X]
      (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n), Sq i h X a = steenrodSq i ∅ h a := by
  refine ⟨fun h => eq_steenrodSq h.map h.cup h.self h.eq_zero_of_lt h.zero, fun h => ?_⟩
  convert isSteenrodSquares_steenrodSq.{u} using 1
  funext i n m hi X _ a
  exact h i hi X a

end AlgebraicTopology
