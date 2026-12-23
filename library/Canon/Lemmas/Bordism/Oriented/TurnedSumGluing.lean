/-
A turn inside a gluing of two disjoint unions of oriented cylinders.
-/
import Canon.Bordism.CobBicat
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.Bordism.Oriented.TwoClassSum

/-!
# A turn of the second piece of an oriented gluing

Over the circle and the empty manifold, two disjoint unions of oriented cylinders glued along
their ends have an orientation-preserving isomorphism with themselves which fixes the first
piece pointwise and turns the second, and whose mapping cylinder is not equivalent to the
cylinder: squeezing the first piece away would otherwise undo the twist of a cylinder.

## Main results

* `BordismB.exists_turned_gluing`: this isomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open TwoBordism

/-- An isomorphism of a gluing of two disjoint unions of cylinders with itself which is the
identity on the first piece and whose class is not the identity. -/
theorem exists_turned_gluing :
    ∃ q : CollarDiffeo
        (glue ((cylinder circle).sum (cylinder (ClosedOrientedManifold.empty 1)))
          ((cylinder circle).sum (cylinder (ClosedOrientedManifold.empty 1))))
        (glue ((cylinder circle).sum (cylinder (ClosedOrientedManifold.empty 1)))
          ((cylinder circle).sum (cylinder (ClosedOrientedManifold.empty 1)))),
      Class.ofDiffeo q ≠ Class.id _ ∧ ∀ w, q (glueL _ _ w) = glueL _ _ w := by
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  let s := cylinderSumIso circle (ClosedOrientedManifold.empty 1)
  let C := cylinder (circle.sum (ClosedOrientedManifold.empty 1))
  let τ' := s.trans (τ.trans s.symm)
  refine ⟨glueDiffeo (CollarDiffeo.refl _) τ', ?_, fun w => glueDiffeo_glueL _ _ w⟩
  let g := glueDiffeo (CollarDiffeo.refl C) τ
  let G := glueDiffeo s s
  have hg : Class.ofDiffeo g ≠ Class.id (glue C C) := fun hg => hτ <| by
    have hw : Class.vcomp (Class.hglue (Class.id C) (Class.ofDiffeo τ))
          (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos)) =
        Class.vcomp (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos)) (Class.ofDiffeo τ) :=
      Class.hcomp_id_vcomp_leftUnitDiffeo (Class.ofDiffeo τ) one_pos
    rw [← Class.ofDiffeo_refl C, Class.hglue_ofDiffeo, hg, Class.id_vcomp] at hw
    have hw' := congrArg (Class.vcomp (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos).symm)) hw
    rw [Class.vcomp_ofDiffeo_symm', ← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm',
      Class.id_vcomp] at hw'
    exact hw'.symm
  have comm : (glueDiffeo (CollarDiffeo.refl _) τ').trans G = G.trans g := by
    refine (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun w => ?_) fun w => ?_
    · simp only [g, G, CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply]
      exact (glueDiffeo_glueL (CollarDiffeo.refl C) τ (s w)).symm
    · simp only [g, G, τ', CollarDiffeo.trans_apply, glueDiffeo_glueR,
        CollarDiffeo.apply_symm_apply]
      exact (glueDiffeo_glueR (CollarDiffeo.refl C) τ (s w)).symm
  intro hq
  refine ofDiffeo_trans_ne G hg ?_
  rw [← comm, ← Class.vcomp_ofDiffeo, hq, Class.id_vcomp]

end BordismB

end
