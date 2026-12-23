/-
A turn inside a gluing of two disjoint unions of cylinders.
-/
import Canon.Bordism.Unoriented.CobBicat
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist
import Canon.Lemmas.Bordism.Unoriented.TwoClassSum

/-!
# A turn of the second piece of a gluing

Over the circle and the empty manifold, two disjoint unions of cylinders glued along their ends
have an isomorphism with themselves which fixes the first piece pointwise and turns the second,
and whose mapping cylinder is not equivalent to the cylinder.

## Main results

* `Unoriented.BordismB.exists_turned_gluing`: this isomorphism.
-/

open scoped Manifold ContDiff

namespace Unoriented

noncomputable section

namespace BordismB

open TwoBordism

/-- An isomorphism of a gluing of two disjoint unions of cylinders with itself which is the
identity on the first piece and whose class is not the identity. -/
theorem exists_turned_gluing :
    ∃ q : CollarDiffeo
        (glue ((cylinder circleManifold).sum (cylinder (ClosedManifold.empty 1)))
          ((cylinder circleManifold).sum (cylinder (ClosedManifold.empty 1))))
        (glue ((cylinder circleManifold).sum (cylinder (ClosedManifold.empty 1)))
          ((cylinder circleManifold).sum (cylinder (ClosedManifold.empty 1)))),
      Class.ofDiffeo q ≠ Class.id _ ∧ ∀ w, q (glueL _ _ w) = glueL _ _ w := by
  let C : ClosedManifold 1 := circleManifold
  let E : ClosedManifold 1 := ClosedManifold.empty 1
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  let s := cylinderSumIso C E
  let τ' := s.trans (τ.trans s.symm)
  refine ⟨glueDiffeo (CollarDiffeo.refl _) τ', ?_, fun w => glueDiffeo_glueL _ _ w⟩
  let g := glueDiffeo (CollarDiffeo.refl (cylinder (C.sum E))) τ
  let G := glueDiffeo s s
  have hg : Class.ofDiffeo g ≠ Class.id (glue (cylinder (C.sum E)) (cylinder (C.sum E))) := by
    intro hg
    refine hτ ?_
    have hw := hglue_id_cylinder_left (Class.ofDiffeo τ)
    rw [← Class.ofDiffeo_refl (cylinder (C.sum E)), Class.hglue_ofDiffeo, hg] at hw
    have hw' := congrArg (fun η => Class.vcomp
      (Class.ofDiffeo (squeezeIn (cylinder (C.sum E))).symm)
        (Class.vcomp η (Class.ofDiffeo (squeezeIn (cylinder (C.sum E)))))) hw
    simp only [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp] at hw'
    rw [← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp] at hw'
    exact (Class.vcomp_id _).symm.trans hw'.symm
  have comm : (glueDiffeo (CollarDiffeo.refl _) τ').trans G = G.trans g := by
    refine (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun w => ?_) fun w => ?_
    · simp only [g, G, CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply]
      exact (glueDiffeo_glueL (CollarDiffeo.refl (cylinder (C.sum E))) τ (s w)).symm
    · simp only [g, G, τ', CollarDiffeo.trans_apply, glueDiffeo_glueR,
        CollarDiffeo.apply_symm_apply]
      exact (glueDiffeo_glueR (CollarDiffeo.refl (cylinder (C.sum E))) τ (s w)).symm
  intro hq
  refine ofDiffeo_trans_ne G hg ?_
  rw [← comm, ← Class.vcomp_ofDiffeo, hq, Class.id_vcomp]

end BordismB

end

end Unoriented
