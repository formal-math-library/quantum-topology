import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Ring.Int.Field

namespace BorelWidening.RepIntNat

/-- In the `ℤ`-linear representation of the multiplicative monoid `ℕ` on `ℤ[ℕ]` induced by
multiplication, an object of `Rep ℤ ℕ`, the action `ρ 0` is not injective (the basis vectors
at `1` and at `0` both go to the one at `0`); `ℤ` is not a field and `0` is not a unit of `ℕ`.
Catalogue: ht-def-category-of-g-representations. -/
theorem not_injective_rho_zero_and_not_isField_and_not_isUnit :
    ¬ Function.Injective ((Rep.ofMulAction ℤ ℕ ℕ).ρ 0) ∧ ¬ IsField ℤ ∧
      ¬ IsUnit (0 : ℕ) := by
  refine ⟨fun h => ?_, Int.not_isField, not_isUnit_zero⟩
  have h1 : (Rep.ofMulAction ℤ ℕ ℕ).ρ 0 (MonoidAlgebra.single 1 1) =
      (Rep.ofMulAction ℤ ℕ ℕ).ρ 0 (MonoidAlgebra.single 0 1) := by
    simp [Representation.ofMulAction_single]
  have h2 := (MonoidAlgebra.single_left_inj one_ne_zero).1 (h h1)
  exact one_ne_zero h2

/-- The group case, which contains the printed one: for a group `G : Type` over any ring `k : Type`,
the action `A.ρ g` of every element on
every `A : Rep.{0} k G` is bijective.
Catalogue: ht-def-category-of-g-representations. -/
theorem bijective_rho_of_group (k : Type) [Ring k] (G : Type) [Group G] (A : Rep.{0} k G)
    (g : G) : Function.Bijective (A.ρ g) := by
  refine ⟨fun x y hxy => ?_, fun y => ⟨A.ρ g⁻¹ y, ?_⟩⟩
  · have := congrArg (A.ρ g⁻¹) hxy
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · simp [← Module.End.mul_apply, ← map_mul]

end BorelWidening.RepIntNat
