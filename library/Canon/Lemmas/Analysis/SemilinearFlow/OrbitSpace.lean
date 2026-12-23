/-
The distance of the orbits of a circle action on a Hilbert space.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation

/-!
# The distance of orbits

An action of the circle on a Hilbert space by isometries makes it a pseudometric space, in which the
distance of two points is that of their orbits.

## Main definitions

* `SemilinearFlow.orbitDist J x y`: the distance of the point `x` from the orbit of `y`.
* `SemilinearFlow.OrbitSpace hJ`: the points of the Hilbert space with the distance of orbits.

## Main results

* `SemilinearFlow.orbitDist_le`: the distance is at most that of two points on the orbits.
* `SemilinearFlow.exists_norm_sub_rotate_lt`: it is nearly that of two such points.
-/

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

variable (J) in
/-- The distance of the point `x` from the orbit of the point `y`. -/
def orbitDist (x y : H) : ℝ := ⨅ θ : ℝ, ‖x - rotate J θ y‖

/-- The distance is at most that of two points on the orbits. -/
theorem orbitDist_le (x y : H) (θ : ℝ) : orbitDist J x y ≤ ‖x - rotate J θ y‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ θ

/-- The distance is nearly that of two points on the orbits. -/
theorem exists_norm_sub_rotate_lt {x y : H} {r : ℝ} (h : orbitDist J x y < r) :
    ∃ θ : ℝ, ‖x - rotate J θ y‖ < r :=
  exists_lt_of_ciInf_lt h

/-- The points of the Hilbert space on which the circle acts, with the distance of orbits. -/
structure OrbitSpace (hJ : IsCircleAction b lam J) where
  /-- The point of the Hilbert space. -/
  point : H

instance (hJ : IsCircleAction b lam J) : PseudoMetricSpace (OrbitSpace hJ) where
  dist x y := orbitDist J x.point y.point
  dist_self x := by
    refine le_antisymm ((orbitDist_le _ _ 0).trans_eq ?_) (Real.iInf_nonneg fun _ => norm_nonneg _)
    rw [rotate_zero, ContinuousLinearMap.id_apply, sub_self, norm_zero]
  dist_comm x y := by
    refine (Equiv.neg ℝ).iInf_congr fun θ => ?_
    rw [← hJ.norm_rotate θ, map_sub, Equiv.neg_apply, hJ.rotate_rotate_neg, norm_sub_rev]
  dist_triangle x y z := le_ciInf_add_ciInf fun θ φ => by
    refine (orbitDist_le _ _ (θ + φ)).trans ?_
    rw [← hJ.rotate_rotate, ← hJ.norm_rotate θ (_ - rotate J φ _), map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem OrbitSpace.dist_def {hJ : IsCircleAction b lam J} (x y : OrbitSpace hJ) :
    dist x y = orbitDist J x.point y.point := rfl

end SemilinearFlow
