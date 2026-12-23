/-
The solid torus of a tube of a knot.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling

/-!
# The solid torus of a tube of a knot

A tube of a knot in the 3-sphere is a tame solid torus, and its exterior is the exterior of the
tube.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The solid torus of a tube of a knot, in the parameters `(z, w)` with `‖w‖ ≤ 1`. -/
def solidTorus (T : Tube K) : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Canon.closedUnitTube (T.circleTube 0)

/-- The solid torus of a tube of a knot is a tube. -/
theorem isTube_solidTorus (T : Tube K) : Canon.IsTube T.solidTorus :=
  ⟨T.circleTube 0, T.isOpenEmbedding_circleTube 0, fun _ => rfl⟩

/-- The exterior of the solid torus of a tube is the exterior of the tube. -/
theorem knotExterior_solidTorus (T : Tube K) :
    Canon.knotExterior T.solidTorus = T.exterior := by
  simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, exterior, openTube]
  refine congrArg compl (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    exact mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), (w : ℂ)),
      ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  · intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨(Circle.exp t, ⟨w, ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw, ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact T.circleTube_exp 0 t w

end Knot.Tube
