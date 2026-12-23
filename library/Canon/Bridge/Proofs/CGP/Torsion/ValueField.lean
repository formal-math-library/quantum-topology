/-
The vector field on a copy that corresponds to a smooth Euler structure.
-/
import Canon.EulerStructure.Smooth
import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth Euler structures on a copy

A field that represents a smooth Euler structure of a manifold, pulled back along a
diffeomorphism, is a nonsingular vector field on the source; fields representing one structure
are pulled back to homologous ones.

## Main definitions

* `SmoothEulerStructure.pullField e u hu`: the pulled back field.

## Main results

* `SmoothEulerStructure.mfderiv_pullField`: its image under the differential is the field.
* `SmoothEulerStructure.pullField_isHomologous`: one structure, one class on the source.
* `SmoothEulerStructure.pullField_refl`: the identity carries a field to itself.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmoothEulerStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)

/-- The field `u` pulled back along the diffeomorphism `e`. -/
def pullField (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u) :
    Canon.NonsingularVectorField 3 N where
  toFun x := mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (u (e x))
  continuous_toFun := by
    have h : Continuous fun x : N =>
        tangentMap (𝓡 3) (𝓡 3) e.symm (⟨e x, u (e x)⟩ : TangentBundle (𝓡 3) M) :=
      (e.symm.contMDiff.continuous_tangentMap (by simp)).comp (hu.1.comp e.continuous)
    exact h.congr fun x => Bundle.TotalSpace.ext (e.symm_apply_apply x) HEq.rfl
  ne_zero x h := hu.2.1 (e x) <|
    ((e.symm.mfderivToContinuousLinearEquiv (by simp) (e x)).map_eq_zero_iff).1 h

/-- The differential carries the pulled back field to the field. -/
theorem mfderiv_pullField (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (hu : IsRelativeVectorField (𝓡 3) u) (x : N) :
    (mfderiv (𝓡 3) (𝓡 3) e x (pullField e u hu x) : EuclideanSpace ℝ (Fin 3)) = u (e x) := by
  have h := mfderiv_comp (e x) (e.mdifferentiable (by simp) (e.symm (e x)))
    (e.symm.mdifferentiable (by simp) (e x))
  rw [show (e : N → M) ∘ e.symm = id from funext e.apply_symm_apply, mfderiv_id,
    e.symm_apply_apply] at h
  exact (DFunLike.congr_fun h (u (e x))).symm

/-- Fields representing one structure are pulled back to homologous fields. -/
theorem pullField_isHomologous [ConnectedSpace N]
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (h : mk u hu = mk v hv) :
    (pullField e u hu).IsHomologous (pullField e v hv) := by
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  obtain ⟨p⟩ := (ConnectedSpace.toNonempty : Nonempty N)
  obtain ⟨F, hF, hF', hF''⟩ := Quotient.exact h (e p)
  have hmem : ∀ x : ({p}ᶜ : Set N), e x ∈ connectedComponent (e p) \ {e p} := fun x =>
    ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, fun hx => x.2 (e.injective hx)⟩
  refine ⟨p, fun s x => mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (F s (e x)), ?_, fun s x hx => ?_,
    fun x => ?_, fun x => ?_⟩
  · have hc : Continuous fun q : unitInterval × ({p}ᶜ : Set N) =>
        (⟨e q.2, F q.1 (e q.2)⟩ : TangentBundle (𝓡 3) M) :=
      hF.comp_continuous (f := fun q : unitInterval × ({p}ᶜ : Set N) => ((q.1 : ℝ), e q.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (e.continuous.comp (continuous_subtype_val.comp continuous_snd)))
        fun q => ⟨q.1.2, hmem q.2⟩
    refine ((e.symm.contMDiff.continuous_tangentMap (by simp)).comp hc).congr fun q => ?_
    exact Bundle.TotalSpace.ext (e.symm_apply_apply _) HEq.rfl
  · exact (hF' s s.2 _ (hmem x)).1 <|
      ((e.symm.mfderivToContinuousLinearEquiv (by simp) (e x)).map_eq_zero_iff).1 hx
  · exact congrArg (mfderiv (𝓡 3) (𝓡 3) e.symm (e x)) (hF'' _ (hmem x)).1
  · exact congrArg (mfderiv (𝓡 3) (𝓡 3) e.symm (e x)) (hF'' _ (hmem x)).2

/-- Pulling back along the identity changes nothing. -/
theorem pullField_refl (v : Canon.NonsingularVectorField 3 M) (hv : IsRelativeVectorField (𝓡 3) v) :
    pullField (Diffeomorph.refl (𝓡 3) M ∞) v hv = v := by
  obtain ⟨v, _, _⟩ := v
  unfold pullField
  congr 1
  exact funext fun x => congrArg (fun D => D (v x)) (mfderiv_id (I := 𝓡 3) (x := x))

end SmoothEulerStructure
