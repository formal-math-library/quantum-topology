/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImage
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections

/-!
# Global sections of direct images

The global sections of the direct image to a scheme of a module on a stack are the global sections
of the module.  If they all extend to a module on a larger stack, they are those of this module.

## Main results

* `AlgebraicGeometry.StackModule.IsDirectImage.nonempty_linearEquiv`
* `AlgebraicGeometry.StackModule.nonempty_linearEquiv_pullback`
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π}

/-- **The global sections of a direct image** are the global sections of the module on the stack. -/
theorem IsDirectImage.nonempty_linearEquiv {M : Cocone π} {N : M.pt.left.Modules}
    [N.IsQuasicoherent] {c : ofQuasicoherent M.ι.app M.w N ⟶ L} (hc : IsDirectImage c) :
    letI := Module.compHom Γ(N, ⊤) M.pt.hom.appTop.hom
    Nonempty (Γ(N, ⊤) ≃ₗ[Γ(B, ⊤)] L.sections) := by
  let _ := Module.compHom Γ(N, ⊤) M.pt.hom.appTop.hom
  let f : Γ(N, ⊤) →ₗ[Γ(B, ⊤)] L.sections :=
    { toFun s := ⟨fun y ↦ (c.app y).app ⊤ (pullbackSectionHom (toPoint M y) N (by simp) s),
        mem_sections_iff_restrictLE.2 fun {a b} f ↦ (restrictLE_app c _ _).trans
          (congrArg ((c.app a).app ⊤) (restrictLE_ofQuasicoherent M.w N _ _ _ s))⟩
      map_add' s t := Subtype.ext (funext fun y ↦
        (congrArg ((c.app y).app ⊤) (map_add _ s t)).trans (map_add ((c.app y).app ⊤).hom _ _))
      map_smul' r s := Subtype.ext (funext fun y ↦ by
        refine (congrArg ((c.app y).app ⊤) (pullbackSection_smul N _ _ s)).trans ?_
        refine (Hom.app_smul (c.app y) _ _).trans ?_
        refine congrArg (· • _) ?_
        refine (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (toPoint M y)).symm _).trans ?_
        exact congr(Scheme.Hom.appTop $(Over.w (M.ι.app y)) r)) }
  refine ⟨.ofBijective f ⟨fun s t h ↦ ?_, fun σ ↦ ?_⟩⟩
  · exact (hc ⊤ (f t).1 fun a b g ↦ mem_sections_iff_restrictLE.1 (f t).2 g).unique
      (congrFun (congrArg Subtype.val h)) fun _ ↦ rfl
  · obtain ⟨s, hs, -⟩ := hc ⊤ σ.1 fun a b g ↦ mem_sections_iff_restrictLE.1 σ.2 g
    exact ⟨s, Subtype.ext (funext hs)⟩

/-- If every section of the inverse image of a module extends uniquely, the two modules have the
same sections. -/
theorem nonempty_linearEquiv_pullback {Z : Type w'} [Category.{v'} Z] {F : Z ⥤ Y}
    (h : ∀ σ ∈ (L.pullback F).sections, ∃! τ, τ ∈ L.sections ∧ ∀ z, τ (F.obj z) = σ z) :
    Nonempty (L.sections ≃ₗ[Γ(B, ⊤)] (L.pullback F).sections) := by
  let f : L.sections →ₗ[Γ(B, ⊤)] (L.pullback F).sections :=
    { toFun σ := ⟨fun z ↦ σ.1 (F.obj z), fun a b f ↦ σ.2 _ _ (F.map f)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨.ofBijective f ⟨fun s t hst ↦ Subtype.ext ?_, fun σ ↦ ?_⟩⟩
  · exact (h _ (f t).2).unique ⟨s.2, congrFun (congrArg Subtype.val hst)⟩ ⟨t.2, fun _ ↦ rfl⟩
  · obtain ⟨τ, ⟨hτ, hσ⟩, -⟩ := h σ.1 σ.2
    exact ⟨⟨τ, hτ⟩, Subtype.ext (funext hσ)⟩

end AlgebraicGeometry.StackModule
