/-
A field on a copy that is homologous to the copy of a structure, carried back to the manifold.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Transfer
import Canon.Bridge.Proofs.CGP.Torsion.ValueField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer

/-!
# Fields carried back from a copy

A nonsingular field on a copy which is homologous to the pulled back field of a smooth Euler
structure is carried by the diffeomorphism to a field of this structure.

## Main results

* `SmoothEulerStructure.isRelativeVectorField_pushField`
* `SmoothEulerStructure.mk_pushField_eq`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmoothEulerStructure

open Manifold3.IsChargeStructure (pushField pushField_apply pushField_eq_zero_iff)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)

/-- A nonsingular field carried by a diffeomorphism is a relative vector field. -/
theorem isRelativeVectorField_pushField (v : Canon.NonsingularVectorField 3 N) :
    IsRelativeVectorField (𝓡 3) (pushField e v.toFun) := by
  refine ⟨?_, fun y => ?_, fun y hy => ?_⟩
  · exact ((e.contMDiff.continuous_tangentMap (by simp)).comp
      (v.continuous_toFun.comp e.symm.continuous)).congr fun y =>
        Bundle.TotalSpace.ext (e.apply_symm_apply y) HEq.rfl
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact fun h => v.ne_zero x ((pushField_eq_zero_iff e x).1 h)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)

/-- **A field homologous to the pulled back one is carried to a field of the same structure.** -/
theorem mk_pushField_eq [T2Space M] [ConnectedSpace N] {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) {v : Canon.NonsingularVectorField 3 N}
    (h : (pullField e u hu).IsHomologous v) :
    mk (pushField e v.toFun) (isRelativeVectorField_pushField e v) = mk u hu := by
  have : T2Space N := e.symm.toHomeomorph.t2Space
  refine (Quotient.sound fun x => ?_).symm
  obtain ⟨H, hc, hne, h0, h1⟩ := h.areHomotopicOn (e.symm x)
  classical
  let F : ℝ → ∀ y : N, TangentSpace (𝓡 3) y := fun t y =>
    if hy : y = e.symm x then 0 else H (projIcc 0 1 zero_le_one t) ⟨y, hy⟩
  have hF : ∀ (t : ℝ) (y : N) (hy : y ≠ e.symm x),
      F t y = H (projIcc 0 1 zero_le_one t) ⟨y, hy⟩ := fun t y hy => dif_neg hy
  have hmem : ∀ y ∈ connectedComponent x \ {x}, e.symm y ≠ e.symm x :=
    fun y hy => fun e' => hy.2 (e.symm.injective e')
  refine ⟨fun t => pushField e (F t), ?_, fun t _ y hy => ⟨fun e' => ?_, fun hb => ?_⟩,
    fun y hy => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hK : Continuous fun a : ↥(Icc (0 : ℝ) 1 ×ˢ (connectedComponent x \ {x})) =>
        ((projIcc 0 1 zero_le_one a.1.1, ⟨e.symm a.1.2, hmem _ a.2.2⟩) :
          unitInterval × ↥({e.symm x}ᶜ : Set N)) :=
      (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((e.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    refine ((e.contMDiff.continuous_tangentMap (by simp)).comp (hc.comp hK)).congr fun a => ?_
    exact Bundle.TotalSpace.ext (e.apply_symm_apply _) (heq_of_eq
      (congrArg (mfderiv (𝓡 3) (𝓡 3) e (e.symm a.1.2)) (hF _ _ (hmem _ a.2.2)).symm))
  · obtain ⟨z, rfl⟩ := e.surjective y
    have hz : z ≠ e.symm x := by simpa using hmem _ hy
    exact hne _ _ ((hF t z hz).symm.trans ((pushField_eq_zero_iff e z).1 e'))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)
  all_goals
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz : z ≠ e.symm x := by simpa using hmem _ hy
  · refine (pushField_apply e (F 0) z).trans ?_
    rw [hF 0 z hz, projIcc_left, show H ⟨0, _⟩ ⟨z, hz⟩ = pullField e u hu z from h0 ⟨z, hz⟩]
    exact mfderiv_pullField e u hu z
  · refine ((pushField_apply e (F 1) z).trans ?_).trans (pushField_apply e v.toFun z).symm
    rw [hF 1 z hz, projIcc_right]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) e z) (h1 ⟨z, hz⟩)

end SmoothEulerStructure

end
