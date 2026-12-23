/-
Isomorphisms of cylinders which keep every segment.
-/
import Canon.Bordism.Unoriented.CobBicat
import Canon.Lemmas.Bordism.Unoriented.CollarFibreSlide
import Canon.Lemmas.Bordism.Unoriented.TwoSideRelabel

/-!
# Isomorphisms of cylinders which keep every segment

An isomorphism of the cylinder over `M` with itself which carries each segment `[0, 1] × {x}`
into itself has the class of the cylinder: glued to a second cylinder and squeezed with it into
the incoming collar, it moves only points of that collar, each along its line.

## Main results

* `Unoriented.BordismB.ofDiffeo_eq_id_of_segments`: the statement for cylinders.
* `Unoriented.BordismB.ofDiffeo_eq_of_segments`: two isomorphisms onto a cylinder read through a
  diffeomorphism which send each point to points of one segment have the same class.
-/

open scoped Manifold ContDiff
open Set

namespace Unoriented

noncomputable section

namespace BordismB

open TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m}

/-- An isomorphism of a cylinder with itself which keeps every segment has the class of the
cylinder. -/
theorem ofDiffeo_eq_id_of_segments (q : CollarDiffeo (cylinder M) (cylinder M))
    (h : ∀ c, (cylinderDiffeomorph M (q c)).2 = (cylinderDiffeomorph M c).2) :
    Class.ofDiffeo q = Class.id (cylinder M) := by
  let g := glueDiffeo q (CollarDiffeo.refl (cylinder M))
  obtain ⟨p, ⟨σ, β, T, h₁, h₂, h₃⟩, -⟩ := exists_isSqueezeIn (cylinder M)
  have hR : ∀ w, g (glueR (cylinder M) (cylinder M) w) = glueR (cylinder M) (cylinder M) w :=
    glueDiffeo_glueR q (CollarDiffeo.refl (cylinder M))
  have hp : Class.ofDiffeo (g.trans p) = Class.ofDiffeo p := by
    refine Class.ofDiffeo_eq_of_inFibres p (g.trans p) (T := T) (fun t x => ?_) fun w hw => ?_
    · rcases glue_cases (cylinder M) (cylinder M) (p.symm ((cylinder M).inCollar (t, x))) with
        ⟨c, hc⟩ | ⟨c, hc⟩
      · have e : p (glueL _ _ c) = (cylinder M).inCollar (t, x) := by
          rw [← hc, CollarDiffeo.apply_symm_apply]
        have hx : (cylinderDiffeomorph M c).2 = x :=
          congrArg Prod.snd ((cylinder M).injective_inCollar ((h₁ _ _).symm.trans e) :)
        refine ⟨β (cylinderDiffeomorph M (q c)).1, ?_⟩
        rw [hc]
        change p (g (glueL _ _ c)) = _
        rw [glueDiffeo_glueL]
        exact (h₁ _ _).trans (congrArg
          (fun y => (cylinder M).inCollar (β (cylinderDiffeomorph M (q c)).1, y)) ((h c).trans hx))
      · refine ⟨t, ?_⟩
        rw [hc]
        change p (g (glueR _ _ c)) = _
        rw [hR, ← hc, CollarDiffeo.apply_symm_apply]
    · have e : p.symm w = glueR (cylinder M) (cylinder M) w := by
        conv_lhs => rw [← h₃ w hw]
        exact CollarDiffeo.symm_apply_apply _ _
      rw [e]
      exact (congrArg p (hR w)).trans (h₃ w hw)
  have hg : Class.ofDiffeo g = Class.id (glue (cylinder M) (cylinder M)) := by
    have hv := congrArg (Class.vcomp · (Class.ofDiffeo p.symm))
      ((Class.vcomp_ofDiffeo g p).trans hp)
    rwa [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id] at hv
  have hw := hglue_id_cylinder_right (Class.ofDiffeo q)
  rw [← Class.ofDiffeo_refl (cylinder M), Class.hglue_ofDiffeo, hg] at hw
  have hw' := congrArg (fun η => Class.vcomp (Class.ofDiffeo (squeezeOut (cylinder M)).symm)
    (Class.vcomp η (Class.ofDiffeo (squeezeOut (cylinder M))))) hw
  simp only [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.vcomp_id, Class.id_vcomp] at hw'
  rw [← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp] at hw'
  exact hw'.symm

/-- Two isomorphisms onto the cylinder over `M` read through a diffeomorphism have the same
class if they send every point to points of one segment. -/
theorem ofDiffeo_eq_of_segments {S : BordismB M N} {χ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (p p' : CollarDiffeo S (BordismB.ofDiffeo χ))
    (h : ∀ c, (cylinderDiffeomorph M (p' c)).2 = (cylinderDiffeomorph M (p c)).2) :
    Class.ofDiffeo p' = Class.ofDiffeo p := by
  refine Class.ofDiffeo_eq_of_symm_trans ?_
  let q := p.symm.trans p'
  let q₀ : CollarDiffeo (cylinder M) (cylinder M) :=
    { toDiffeomorph := q.toDiffeomorph
      inCollar := q.inCollar
      outCollar := by
        obtain ⟨ε, hε, ho⟩ := q.outCollar
        refine ⟨ε, hε, fun c hc => ?_⟩
        have e : (BordismB.ofDiffeo χ).outCollar (c.1, χ c.2) = (cylinder M).outCollar c :=
          congrArg (fun y => (cylinder M).outCollar (c.1, y)) (χ.symm_apply_apply c.2)
        exact (congrArg q e.symm).trans ((ho (c.1, χ c.2) hc).trans e) }
  have h₀ : Class.ofDiffeo q₀ = Class.id (cylinder M) := ofDiffeo_eq_id_of_segments q₀ fun c => by
    exact (h (p.symm c)).trans
      (congrArg (fun z => (cylinderDiffeomorph M z).2) (p.apply_symm_apply c))
  have e := congrArg (Class.relabelOut · χ) h₀
  rw [Class.relabelOut_ofDiffeo, Class.relabelOut_id] at e
  exact e

end BordismB

end

end Unoriented
