/-
The radial collar of the unit sphere of any dimension.
-/
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# The radial collar of the unit sphere of any dimension

The radial map preserves orientation also for the sphere of dimension zero, whose two points carry
the signs of their coordinates.

## Main result

* `Manifold.preservesAt_radial_all`
-/

open Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The linear map of the line onto the Euclidean line. -/
def lineSpan : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)

/-- It preserves orientation. -/
theorem preservesAt_lineSpan (t : ℝ) :
    lineOrientation.PreservesAt (Orientation.euclidean 1) lineSpan t := by
  refine Orientation.preservesAt_of_basis_det_pos (finrank_self ℝ) finrank_euclideanSpace_fin
    (Basis.singleton (Fin 1) ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis rfl
    (Basis.orientation_reindex _ _).symm ?_
  have h : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det
      (fun i => lineSpan (Basis.singleton (Fin 1) ℝ i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, lineSpan]
  rw [mfderiv_eq_fderiv, lineSpan.fderiv]
  exact h.symm ▸ one_pos

/-- **The radial map preserves orientation**, the radial direction coming first, in every
dimension. -/
theorem preservesAt_radial_all {n : ℕ} {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hp : -1 < p.1) : (lineOrientation.prod (sphereOrientation n)).PreservesAt
      (Orientation.euclidean (n + 1)) radial p := by
  obtain rfl | hn := n.eq_zero_or_pos
  swap
  · exact preservesAt_radial hn hp
  have hr : radial (n := 0) =
      zeroSphereScale 1 (EuclideanSpace.single 0 1) ∘ Prod.map id lineSpan ∘ Prod.swap := by
    funext q
    ext i
    fin_cases i
    simp [radial, zeroSphereScale, lineSpan]
    ring
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) lineSpan p.1 :=
    lineSpan.differentiableAt.mdifferentiableAt
  have hs : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 0)) ((𝓡 0).prod 𝓘(ℝ, ℝ)) Prod.swap p :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hm : MDifferentiableAt ((𝓡 0).prod 𝓘(ℝ, ℝ)) ((𝓡 0).prod (𝓡 1)) (Prod.map id lineSpan)
      p.swap := mdifferentiableAt_id.prodMap hL
  rw [hr]
  exact (Orientation.preservesAt_zeroSphereScale_of_pos one_pos _ _).comp
    ((Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) (preservesAt_lineSpan _)
      mdifferentiableAt_id hL).comp
      (Orientation.preserves_prod_swap_of_even lineOrientation (sphereOrientation 0)
        (by rw [finrank_euclideanSpace_fin, mul_zero]; exact Even.zero) p) hm hs)
    ((contMDiff_zeroSphereScale 1 _).mdifferentiableAt (by simp)) (hm.comp p hs)

end Manifold
