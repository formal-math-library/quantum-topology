/-
The triangle identity for the unit and associativity isomorphisms of the gluing of bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoClassUnitLeft
import Canon.Lemmas.Bordism.Unoriented.TwoClassUnitRight
import Canon.Lemmas.Bordism.Unoriented.SeamSlide

/-!
# The triangle identity of the gluing of bordisms

For bordisms `S` from `M` to `N` and `S'` from `N` to `P` the two ways from
`(S ∪ cylinder) ∪ S'` to `S ∪ S'`, absorbing the cylinder into `S` or, after the associativity
isomorphism, into `S'`, differ by a slide across the seam.  Hence the classes of the mapping
cylinders agree.

## Main results

* `Unoriented.BordismB.TwoBordism.Class.triangle`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderChartUp)

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

namespace Class

variable {m : ℕ} {M N P : ClosedManifold m}

/-- **The triangle identity.**  The class of the mapping cylinder of the associativity
isomorphism, followed by the horizontal composite of the class of the cylinder over `S` and the
class of the left unit isomorphism of `S'`, is the horizontal composite of the class of the
right unit isomorphism of `S` and the class of the cylinder over `S'`. -/
theorem triangle (S : BordismB M N) (S' : BordismB N P) :
    vcomp (ofDiffeo (assocDiffeo S (BordismB.cylinder N) S'))
        (hcomp (isGluing_glueL_glueR S (glue (BordismB.cylinder N) S')) (isGluing_glueL_glueR S S')
          (Class.id S) (ofDiffeo (leftUnitDiffeo S' 1 one_pos))) =
      hcomp (isGluing_glueL_glueR (glue S (BordismB.cylinder N)) S') (isGluing_glueL_glueR S S')
        (ofDiffeo (rightUnitDiffeo S 1 one_pos)) (Class.id S') := by
  rw [← ofDiffeo_refl, ← ofDiffeo_refl, hcomp_ofDiffeo_glue, hcomp_ofDiffeo_glue, vcomp_ofDiffeo]
  set a := (assocDiffeo S (BordismB.cylinder N) S').trans
    (glueDiffeo (CollarDiffeo.refl S) (leftUnitDiffeo S' 1 one_pos)) with ha
  set b := glueDiffeo (rightUnitDiffeo S 1 one_pos) (CollarDiffeo.refl S') with hb
  refine (ofDiffeo_eq_of_symm_trans (p := a) (q := b) ?_).symm
  have h₁ : ∀ w, a (glueL _ S' (glueL S _ w)) = glueL S S' w := fun w => by
    simp [ha]
  have h₂ : ∀ c, a (glueL _ S' (glueR S _ c)) = glueR S S' (shrunkCollar S'.inCollar 1
      (cylinderChartUp stdReparam N.carrier (cylinderDiffeomorph N c))) :=
    fun c => by simp [ha]
  have h₃ : ∀ w, a (glueR _ S' w) =
      glueR S S' (collarTwist (shrunkCollar S'.inCollar 1) stdShift w) := fun w => by
    simp [ha]
  refine Class.mk_mappingCylinder_seamSlide (isGluing_glueL_glueR S S') one_pos stdShift
    strictMono_stdShift stdShift_of_le isCylinderReparam_stdReparam
    (a.symm.trans b).toDiffeomorph (fun w => ?_) (fun c => ?_) (fun w => ?_) _ _
  · rw [← h₁ w]
    change b (a.symm (a _)) = _
    rw [CollarDiffeo.symm_apply_apply]
    simp [hb]
  · rw [← (cylinderDiffeomorph N).apply_symm_apply c, ← h₂]
    change b (a.symm (a _)) = _
    rw [CollarDiffeo.symm_apply_apply]
    simp [hb]
  · rw [← h₃ w]
    change b (a.symm (a _)) = _
    rw [CollarDiffeo.symm_apply_apply]
    simp [hb]

end Class

end TwoBordism

end BordismB

end

end Unoriented
