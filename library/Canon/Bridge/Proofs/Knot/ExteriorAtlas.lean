import Canon.Bridge.Proofs.Knot.ExteriorIrreducible
import Canon.Bridge.Proofs.Knot.SolidTorus
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped

/-!
# The exterior of a tube of a knot as a smooth manifold with boundary

The exterior of a tube of a knot in the 3-sphere is the compact side of a regular level of a
smooth function, so it carries the structure of a smooth 3-manifold with boundary; as the exterior
of a tame solid torus it is irreducible and orientable.

## Main results

* `Knot.Tube.exists_exteriorAtlas`.
* `Knot.Tube.isIrreducible_exterior_other`, `Knot.Tube.isOrientableManifold_exterior`.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a tube of a knot of the 3-sphere is a smooth manifold with boundary. -/
theorem exists_exteriorAtlas (T : Tube K) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior, IsManifold (𝓡∂ 3) ∞ ↥T.exterior := by
  have hl := T.isLocalDiffeomorph_circleTube 0
  obtain ⟨H, hH, hreg, -, hpos⟩ := Canon.exists_tubeLevel (T.isOpenEmbedding_circleTube 0)
    hl.contMDiff fun p => ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hset : {x | 0 ≤ H x} = T.exterior := by
    rw [← T.knotExterior_solidTorus]
    ext x
    rw [mem_ofPred_eq, hpos]
    simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
  have hside : Canon.Chartwise.IsCompactSide H :=
    ⟨hH, hreg, by rw [hset]; exact T.isCompact_exterior⟩
  rw [← hset]
  obtain ⟨cs, hM, -⟩ := hside.exists_sideManifold
  exact ⟨cs, hM⟩

end Knot.Tube
