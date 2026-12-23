/-
Standard markings of the torus with one hole and the loops of the surface.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.OneHoledTransitive
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Rigidity
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMirror
import Canon.Lemmas.AdditionalLemmas.Lego.TorusArcs

/-!
# Standard markings of the torus with one hole

Every standard marking is the image of the standard one under a homeomorphism, and the class of the
image is determined by the action of the homeomorphism on the loops at the marked point.

## Main results

* `AdditionalLemmas.Lego.mk_eq_mk_iff_loopAction`: mapping classes are determined by their action on
  loops.
* `AdditionalLemmas.Lego.exists_eq_imageMarking`, `AdditionalLemmas.Lego.toClass_imageMarking_eq_iff`: the
  standard markings.
-/

open scoped Manifold ContDiff unitInterval
open Set Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm mapClass_eq_self)
open Path.Homotopic.Quotient (trans_assoc symm_trans_trans)

noncomputable section

namespace AdditionalLemmas.Lego

variable {h k : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- Each point of the boundary is joined to the marked point by a path in the boundary. -/
theorem exists_boundaryPath {x : Body} (hx : x ∈ (𝓡∂ 2).boundary Body) :
    ∃ γ : Path (chart outerPoint) x, ∀ t, γ t ∈ (𝓡∂ 2).boundary Body := by
  have h : IsPathConnected ((𝓡∂ 2).boundary Body) := by
    rw [← image_chart_outer]
    exact (isPathConnected_sphere (by simp) 0 zero_le_two).image'
      (continuousOn_chart.mono outer_subset)
  obtain ⟨γ, hγ⟩ := h.joinedIn _ outer_mem_boundary x hx
  exact ⟨γ, hγ⟩

/-- A homeomorphism which acts trivially on loops is isotopic to the identity. -/
theorem mk_eq_one_of_loopAction (e : loopAction h = 1) : HomeoMod.mk h = 1 := by
  refine mk_eq_one_of_keepsPaths (n := 0) isOfType_body fun x hx y hy hhx hhy P => ?_
  obtain ⟨γ, hγ⟩ := exists_boundaryPath hx
  obtain ⟨δ, hδ⟩ := exists_boundaryPath hy
  have hfix {z} {ε : Path (chart outerPoint) z} (hε : ∀ t, ε t ∈ (𝓡∂ 2).boundary Body)
      (hz : (h : Body ≃ₜ Body) z = z) : mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) apply_outer hz
        (.mk ε) = .mk ε :=
    mapClass_eq_self _ ε (fun t => h.2.2.1 _ (hε t)) _ _
  have key := DFunLike.congr_fun e
    ((Path.Homotopic.Quotient.mk γ).trans (P.trans (Path.Homotopic.Quotient.mk δ).symm))
  rw [loopAction_apply, mapClass_trans _ _ hhx, mapClass_trans _ _ hhy, mapClass_symm,
    hfix hγ, hfix hδ] at key
  have key' := congrArg (fun Q => (Path.Homotopic.Quotient.mk γ).symm.trans
    (Path.Homotopic.Quotient.trans Q (Path.Homotopic.Quotient.mk δ))) key
  simpa [trans_assoc, symm_trans_trans] using key'

/-- **The action on loops determines the mapping class.** -/
theorem mk_eq_mk_iff_loopAction : HomeoMod.mk h = HomeoMod.mk k ↔ loopAction h = loopAction k := by
  refine ⟨loopAction_eq_of_mk_eq, fun e => ?_⟩
  have := mk_eq_one_of_loopAction (h := k⁻¹ * h) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  exact (inv_mul_eq_one.1 this).symm

/-- **Standard markings** are images of one. -/
theorem exists_eq_imageMarking {N : Marking eSurface} (hN : N.IsStandard) :
    ∃ h : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking h marking := by
  obtain ⟨h, hh⟩ := exists_homeoGroup_isImage isOfType_body isStandard_marking hN
  exact ⟨h, eq_imageMarking h hh⟩

/-- **The class of the image** of the standard marking is the action on loops. -/
theorem toClass_imageMarking_eq_iff : (imageMarking (X := eSurface) h marking).toClass =
    (imageMarking (X := eSurface) k marking).toClass ↔ loopAction h = loopAction k := by
  refine ⟨fun e => ?_, fun e => toClass_imageMarking_of_mk_eq (mk_eq_mk_iff_loopAction.2 e) _⟩
  obtain ⟨g, hg, hM⟩ := exists_imageMarking_eq e
  rw [← imageMarking_mul] at hM
  have h1 := loopAction_eq_one_of_isImage (h := k⁻¹ * (g * h)) (by
    have := isImage_imageMarking (k⁻¹ * (g * h)) marking
    rwa [imageMarking_mul, hM, ← imageMarking_mul, inv_mul_cancel, imageMarking_one] at this)
  have h2 : loopAction g = 1 := by
    rw [← map_one loopAction]
    exact loopAction_eq_of_mk_eq (mk_eq_one_of_isIsotopy hg)
  rwa [map_mul, map_mul, h2, one_mul, map_inv, inv_mul_eq_one, eq_comm] at h1

end AdditionalLemmas.Lego
