/-
The number of a trivalent graph can be computed in any homogeneous basis.
-/
import Canon.Lemmas.LieSuper.BasisChange
import Canon.LieSuper.GraphWeightSystem

/-!
# The weight system on trivalent graphs in any basis

The number that a metrized Lie superalgebra gives to a trivalent graph is the one coefficient of
the tensor of the graph as a diagram without legs.  In the definition the tensor is computed in
one homogeneous basis; every other one gives the same number.

## Main results

* `Checks.LieSuper.graphWeightSystem_apply`: the weight system in a given basis.
-/

namespace Checks.LieSuper

open Jacobi LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight system of a Lie superalgebra on trivalent graphs is the one coefficient of the
tensor of a diagram without legs, in any homogeneous basis. -/
theorem graphWeightSystem_apply (k : Type*) [CommRing k] [Algebra k K] {g : LieSuperalgebraB K L}
    (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι) (x : Space k (Fin 0)) :
    g.graphWeightSystem k B x = g.diagramTensor k B b 0 x Fin.elim0 := by
  refine LinearMap.congr_fun (Space.hom_ext fun n D => ?_ : g.graphWeightSystem k B =
    LinearMap.proj (R := k) (φ := fun _ => K) Fin.elim0 ∘ₗ g.diagramTensor k B b 0) x
  unfold graphWeightSystem diagramTensor
  split_ifs with h
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Space.lift_of]
    have h := sum_tensorCoeff_mul_prod_repr (B := B) b g.finiteHomogeneousBasis D Fin.elim0
    simpa only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Subsingleton.elim (default : Fin 0 → _) Fin.elim0] using h
  · rfl

end Checks.LieSuper
