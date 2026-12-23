/-
The loops on the objects of the Kazhdan-Lusztig category.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Currents
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop

/-!
# The commutators of loops in the Kazhdan–Lusztig category

The loops in a Lie algebra act on the objects of the Kazhdan–Lusztig category of level `κ`, and the
commutator of `x tᵐ` and `y tⁿ` is `[x, y] tᵐ⁺ⁿ`, plus `m κ(x, y)` if `m + n = 0`.

## Main results

* `ComplementaryLemmas.KacMoodyModules.lie_loopAction`
-/

universe u v w

noncomputable section

open AlgebraicGeometry LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyModules

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {g : Type v} [LieRing g] [LieAlgebra k g] {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g}
  {hs : κ.IsSymm} {P : ArcGroup.HarishChandraPair k H g κ hκ hs}
  (M : ArcGroup.KazhdanLusztig.{u, v, w} k H g κ hκ hs P)

/-- The action of the loops on an object of the Kazhdan–Lusztig category. -/
def loopAction : formalLoopAlgebra k g →ₗ[k] Module.End k M.carrier :=
  (Algebra.lsmul k k M.carrier).toLinearMap ∘ₗ Sugawara.loopMap κ hκ hs

/-- The commutator of the loops `x tᵐ` and `y tⁿ` is `[x, y] tᵐ⁺ⁿ`, plus `m κ(x, y)` if
`m + n = 0`. -/
theorem lie_loopAction (x y : g) (m n : ℤ) :
    ⁅loopAction M (FormalLoopAlgebra.mode k x m), loopAction M (FormalLoopAlgebra.mode k y n)⁆ =
      loopAction M (FormalLoopAlgebra.mode k ⁅x, y⁆ (m + n)) +
        algebraMap k _ (if m + n = 0 then m * κ x y else 0) := by
  change Algebra.lsmul k k M.carrier _ * Algebra.lsmul k k M.carrier _ -
    Algebra.lsmul k k M.carrier _ * Algebra.lsmul k k M.carrier _ = _
  rw [Sugawara.loopMap_apply, Sugawara.loopMap_apply, ← map_mul, ← map_mul, ← map_sub,
    Sugawara.loop_mul_loop_sub, Sugawara.lie_mode, Sugawara.cocycleMap_mode, map_add,
    AlgHom.commutes]
  rfl

end ComplementaryLemmas.KacMoodyModules
