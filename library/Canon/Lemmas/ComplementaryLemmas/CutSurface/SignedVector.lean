/-
The affine flags of SL₂(ℝ) up to sign, and their positive configurations.
-/
import Canon.Skein.Teichmuller.FockGoncharov.PositiveConfiguration

/-!
# Vectors of the plane up to sign

An affine flag of `SL₂(ℝ)` is a nonzero vector of the plane, its flag is the line through it, and
`s_G = -1`. Vectors are positive when each turns clockwise from all that come before it. Two vectors
cannot both turn clockwise from the other, but with a change of sign they can: so positive cyclic
configurations exist only up to sign.

## Main definitions

* `ComplementaryLemmas.SignedVector.SignedFlag`: the nonzero vectors up to sign.
* `ComplementaryLemmas.SignedVector.lineOf`: the line through a vector.
* `ComplementaryLemmas.SignedVector.vectorPositive`: the classes up to sign of the positive configurations
  of vectors.
-/

open MulAction Matrix.SpecialLinearGroup
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.SignedVector

/-- The stabiliser `± U` in `SL₂(ℝ)` of the vector `e₁` up to sign. -/
def signUnipotent : Subgroup SL(2, ℝ) where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 0 0 = g.1 1 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  one_mem' := by simp
  inv_mem' {g} h := by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two, h.1, h.2]

/-- The affine flags of `SL₂(ℝ)` up to `s_G = −1`: the nonzero vectors of the plane up to sign. -/
abbrev SignedFlag : Type := SL(2, ℝ) ⧸ signUnipotent

theorem signUnipotent_le : signUnipotent ≤ upperBorel := fun g h i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h.1 | exact absurd hij (by decide)

/-- The line through a vector. -/
def lineOf : SignedFlag → FlagVariety 1 ℝ := Subgroup.quotientMapOfLE signUnipotent_le

/-- The vector `h e₁` turns clockwise from `g e₁`. -/
def IsClockwise (g h : SL(2, ℝ)) : Prop := g.1 0 0 * h.1 1 0 < g.1 1 0 * h.1 0 0

/-- The classes up to sign of the positive configurations of vectors. -/
def vectorPositive (k : ℕ) : Set (configurationSpace SL(2, ℝ) SignedFlag (Fin k)) :=
  {ψ | ∃ g : Fin k → SL(2, ℝ), configurationSpace.mk (fun i => (g i : SignedFlag)) = ψ ∧
    ∀ i j, i < j → IsClockwise (g i) (g j)}

/-- A vector does not turn clockwise from itself, nor from its negative. -/
theorem not_isClockwise_of_eq {g h : SL(2, ℝ)} (e : (g : SignedFlag) = h) : ¬IsClockwise g h := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ signUnipotent, h = g * u :=
    ⟨g⁻¹ * h, QuotientGroup.eq.1 e, by group⟩
  unfold IsClockwise
  have h1 : u.1 1 0 = 0 := hu.1
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h1, mul_zero,
    add_zero, not_lt]
  exact le_of_eq (by ring)

end ComplementaryLemmas.SignedVector
