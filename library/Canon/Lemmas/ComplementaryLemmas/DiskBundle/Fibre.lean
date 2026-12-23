import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Vertical

/-!
# The fibres of a disk bundle

## Main results

* `ComplementaryLemmas.DiskBundle.contMDiff_fibre`: the fibres are smooth in the total space.
* `ComplementaryLemmas.DiskBundle.contDiff_of_isVerticalFraming`: on every fibre, a trivialisation of the
  vertical tangent bundle is a smooth family of linear maps.
-/

open Manifold Bundle
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}
  [IsManifold J ∞ B] (Z : _root_.DiskBundle J B d)

omit [IsManifold J ∞ B] in
/-- The fibres of a disk bundle are smooth in the total space. -/
theorem contMDiff_fibre (b : B) : ContMDiff (𝓡 d) (J.prod (𝓡 d)) ∞
    fun x : EuclideanSpace ℝ (Fin d) ↦ (⟨b, x⟩ : Z.toFiberBundleCore.TotalSpace) := fun x ↦ by
  refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, contMDiffAt_id.congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)⟩
  exact congrArg (fun g : diffDiskBoundary d ↦ (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) y)
    (Z.coordChange_self _ _ (Z.mem_baseSet_at b))

/-- The tangent vectors of a fibre are vertical, with the same coordinates. -/
theorem mfderiv_fibre (b : B) (x v : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (J.prod (𝓡 d)) (fun x : EuclideanSpace ℝ (Fin d) ↦
      (⟨b, x⟩ : Z.toFiberBundleCore.TotalSpace)) x v = ((0, v) : EB × EuclideanSpace ℝ (Fin d)) := by
  have h := ((contMDiff_fibre Z b) x).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have h1 := hasMFDerivAt_unique ((hasMFDerivAt_bundleProj (Z := Z) ⟨b, x⟩).comp x h)
    (hasMFDerivAt_const b x)
  have h2 := hasMFDerivAt_unique ((hasMFDerivAt_snd_localTriv (Z := Z) ⟨b, x⟩).comp x h)
    ((hasMFDerivAt_id x).congr_of_eventuallyEq (.of_forall fun y ↦ congrArg
      (fun g : diffDiskBoundary d ↦ (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) y)
        (Z.coordChange_self _ _ (Z.mem_baseSet_at b))))
  exact Prod.ext (DFunLike.congr_fun h1 v) (DFunLike.congr_fun h2 v)

variable {Z} in
/-- On every fibre, a trivialisation of the vertical tangent bundle is a smooth family of linear
maps. -/
theorem contDiff_of_isVerticalFraming
    {τ : Z.toFiberBundleCore.TotalSpace → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : IsVerticalFraming Z τ) (b : B) (v : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin d) ↦ τ ⟨b, x⟩ v := by
  have hs : ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      fun x ↦ (⟨x, v⟩ : TangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 := (h.comp_contMDiff (((contMDiff_fibre Z b).contMDiff_tangentMap (by simp)).comp hs)
    fun x ↦ mem_verticalTangentBundle_iff.2 (congrArg Prod.fst (mfderiv_fibre Z b x v))).contDiff
  convert h1 using 1
  exact funext fun x ↦ congrArg (fun w : EB × EuclideanSpace ℝ (Fin d) ↦ τ ⟨b, x⟩ w.2)
    (mfderiv_fibre Z b x v).symm

end ComplementaryLemmas.DiskBundle
