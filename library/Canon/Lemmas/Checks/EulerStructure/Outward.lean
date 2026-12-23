/-
Relative vector fields do not depend on which boundary charts are used.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Manifold.OutwardTransfer
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms carry relative vector fields to relative vector fields

The boundary clause of `SmoothEulerStructure.IsRelativeVectorField` is phrased in the preferred
chart around each boundary point.  This file shows that the clause says exactly that the vector
points outward, a property which diffeomorphisms respect.  Hence no choice of charts matters.

## Contents

* `Checks.EulerStructure.isOutward_iff` compares the boundary clause with
  `Manifold.IsOutwardPointing`.
* `Checks.EulerStructure.isRelativeVectorField_diffeomorph` pushes a relative vector field
  forward through a diffeomorphism.
-/

open scoped ContDiff Manifold
open scoped Topology
open Set

noncomputable section

namespace Checks.EulerStructure

open SmoothEulerStructure

variable
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [TopologicalSpace A]
  {K : ModelWithCorners ℝ V A} {X : Type*} [TopologicalSpace X] [ChartedSpace A X]

variable
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : Type*} [TopologicalSpace B]
  {L : ModelWithCorners ℝ W B} {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y]

/-- At a boundary point, the chart condition `SmoothEulerStructure.IsOutward` holds for exactly
the outward pointing vectors. -/
theorem isOutward_iff {a : X} (ha : K.IsBoundaryPoint a)
    (w : TangentSpace K a) : IsOutward K a w ↔
      Manifold.IsOutwardPointing K a w := by
  have basis := nhdsGT_basis (0 : ℝ)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases basis.eventually_iff.mp h with ⟨ε, ε_pos, inside⟩
    exact ⟨ha, ε, ε_pos, fun t t_pos t_lt => @inside t ⟨t_pos, t_lt⟩⟩
  · rcases h with ⟨-, ε, ε_pos, inside⟩
    exact basis.eventually_iff.mpr ⟨ε, ε_pos, fun t ht => inside t ht.1 ht.2⟩

/-- Pushing a relative vector field forward through a diffeomorphism yields a relative vector
field on the target. -/
theorem isRelativeVectorField_diffeomorph
    [IsManifold K 1 X] [IsManifold L 1 Y] [FiniteDimensional ℝ V]
    (Ψ : X ≃ₘ^1⟮K, L⟯ Y) {ξ : (a : X) → TangentSpace K a}
    (hξ : IsRelativeVectorField K ξ) :
    IsRelativeVectorField L (fun b =>
      (mfderiv K L Ψ (Ψ.symm b) (ξ (Ψ.symm b)) : TangentSpace L b)) := by
  obtain ⟨cont, nonzero, outward⟩ := hξ
  refine ⟨?_, ?_, ?_⟩
  · -- Continuity: go back by the inverse, apply the old section, then the tangent map.
    have tangent_cont : Continuous (tangentMap K L Ψ) :=
      Ψ.contMDiff.continuous_tangentMap le_rfl
    refine ((tangent_cont.comp cont).comp Ψ.symm.continuous).congr fun b => ?_
    exact congrArg (fun c =>
      (⟨c, mfderiv K L Ψ (Ψ.symm b) (ξ (Ψ.symm b))⟩ : TangentBundle L Y))
      (Ψ.apply_symm_apply b)
  · -- No zeros: an invertible derivative kills only the zero vector.
    intro b hb
    refine nonzero (Ψ.symm b) ?_
    have e_zero := map_zero (Ψ.mfderivToContinuousLinearEquiv one_ne_zero (Ψ.symm b))
    exact (Ψ.mfderivToContinuousLinearEquiv one_ne_zero (Ψ.symm b)).injective
      (hb.trans e_zero.symm)
  · -- Boundary: transfer the outward pointing vector from the preimage point.
    intro b hb
    obtain ⟨a, rfl⟩ := Ψ.surjective b
    have ha : K.IsBoundaryPoint a :=
      ((Ψ.isLocalDiffeomorph a).isBoundaryPoint_iff one_ne_zero).mpr hb
    have pushed : Manifold.IsOutwardPointing L (Ψ a) (mfderiv K L Ψ a (ξ a)) :=
      ((isOutward_iff ha (ξ a)).mp (outward a ha)).map_mfderiv
        (Ψ.contMDiff.mdifferentiable one_ne_zero a)
        (Ψ.mfderivToContinuousLinearEquiv one_ne_zero a).bijective hb
    have key : ∀ c : X, c = a →
        IsOutward L (Ψ a) (mfderiv K L Ψ c (ξ c) : TangentSpace L (Ψ a)) := by
      rintro c rfl
      exact (isOutward_iff hb _).mpr pushed
    exact key (Ψ.symm (Ψ a)) (Ψ.symm_apply_apply a)

end Checks.EulerStructure
