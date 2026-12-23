/-
Space in the 3-sphere over the half-space.
-/
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.StandardFrame
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.RibbonGraph.SpaceOrientation

/-!
# Space in the sphere over the half-space

* `FieldTheoryResults.SurgeryHQFT.spaceSphere`: the inverse stereographic projection into the sphere charted
  over the half-space, an orientation preserving smooth injective map.
* `FieldTheoryResults.SurgeryHQFT.toSpace`: triples of reals as points of Euclidean space, with their
  orientation.
-/

open Set Manifold RibbonGraphB DefectTQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- Space to the sphere over the half-space, by the inverse stereographic projection. -/
def spaceSphere (p : EuclideanSpace ℝ (Fin 3)) : SphereCobordism.Sphere :=
  Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
    (Knot.stereoInv p)

theorem spaceSphere_injective : Function.Injective spaceSphere :=
  (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).injective.comp Knot.stereoInv_injective

theorem contMDiff_spaceSphere : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ spaceSphere :=
  (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).contMDiff.comp Knot.contMDiff_stereoInv

theorem preserves_spaceSphere :
    (Manifold.Orientation.euclidean 3).Preserves SphereCobordism.orientation spaceSphere :=
  fun p => (ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) _).comp
    (Knot.preserves_stereoInv p)
    ((Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).mdifferentiable (by simp) _)
    ((Knot.contMDiff_stereoInv).mdifferentiable (by simp) p)

/-- The triple `(a, b, c)` as a point of Euclidean space. -/
def toSpace : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ((spaceCoord.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm :
      (ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

theorem toSpace_apply (a b c : ℝ) : toSpace (a, b, c) = !₂[a, b, c] := rfl

theorem preservesAt_toSpace (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) toSpace q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space
    finrank_euclideanSpace_fin (Module.Basis.ofEquivFun spaceCoord)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis rfl (Module.Basis.orientation_reindex _ _).symm ?_
  have hd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) toSpace q v = toSpace v := fun v => by
    rw [mfderiv_eq_fderiv, toSpace.fderiv]
    rfl
  have hb : ∀ i, toSpace ((Module.Basis.ofEquivFun spaceCoord) i) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := fun i => by
    obtain ⟨h0, h1, h2⟩ := spaceBasis_apply
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> rw [toSpace_apply] <;> ext j <;> fin_cases j <;> simp
  have e : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) toSpace q
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := funext fun i => (hd _).trans (hb i)
  exact lt_of_lt_of_eq one_pos ((Module.Basis.det_self _).symm.trans
    (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det e.symm))

end FieldTheoryResults.SurgeryHQFT

end
