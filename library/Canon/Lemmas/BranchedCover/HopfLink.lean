/-
The Hopf link of the 3-sphere is a link.
-/
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.SphereRotation

/-!
# The Hopf link

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`.  The two great circles on which one of the complex
coordinates vanishes are disjoint smooth knots, so they form a link.

## Main results

* `FurtherNotions.isClassicalLink_hopf`: the two coordinate circles form a link.
-/

open Set Metric
open Knot.SphereTube (greatCircle carrier_greatCircle)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherNotions

/-- The isometry `(z, w) ↦ (w, z)` carries the great circle `w = 0` to the great circle `z = 0`. -/
theorem carrier_rotate_greatCircle_swapPairs : (greatCircle.rotate Manifold.swapPairs).carrier =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
  rw [Knot.Link.carrier_rotate, carrier_greatCircle, Equiv.image_eq_preimage_symm,
    Manifold.sphereEquiv_symm, Manifold.swapPairs_symm]
  ext x
  simp [Sphere3.greatCircle, Manifold.swapPairs_apply]

/-- The two great circles of the 3-sphere on which one of the complex coordinates vanishes form a
link, the Hopf link. -/
theorem isClassicalLink_hopf :
    IsClassicalLink {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x.1 0 = 0 ∧ x.1 1 = 0) ∨ (x.1 2 = 0 ∧ x.1 3 = 0)} := by
  have hdisj : Disjoint (greatCircle.rotate Manifold.swapPairs).carrier greatCircle.carrier := by
    rw [carrier_rotate_greatCircle_swapPairs, carrier_greatCircle, disjoint_left]
    rintro x ⟨h0, h1⟩ ⟨h2, h3⟩
    refine ne_zero_of_mem_unit_sphere x ?_
    ext i
    fin_cases i <;> assumption
  have hpair : Pairwise (Function.onFun Disjoint fun i : Fin 2 =>
      (![greatCircle.rotate Manifold.swapPairs, greatCircle] i).carrier) := by
    simpa [pairwise_fin_succ_iff, Function.onFun] using ⟨hdisj.symm, hdisj⟩
  refine ⟨2, .ofKnots _ hpair, ?_⟩
  rw [Knot.Link.carrier_ofKnots]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    carrier_rotate_greatCircle_swapPairs, carrier_greatCircle]
  rfl

end FurtherNotions
