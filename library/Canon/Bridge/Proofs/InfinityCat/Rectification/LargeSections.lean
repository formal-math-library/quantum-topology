/-
Sections over simplicial sets of any size over finite pointed sets.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong

/-!
# Sections and maps into relative nerves over finite pointed sets

A simplicial set over finite pointed sets, of any size, has sections of a straightened diagram,
taken over the lifted nerve of Segal's category; these are the maps to the relative nerve of the
diagram over finite pointed sets.

## Main definitions

* `InfinityCat.Rectification.mapOfSection`, `InfinityCat.Rectification.sectionOfMap`

## Main results

* `InfinityCat.Rectification.mapOfSection_sectionOfMap`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

noncomputable section

variable {X : SSet.{u}} {p : X ⟶ NFin.{u}} {G : FinPtd.{u} ⥤ SSet.{u}}

/-- The map to the relative nerve given by a section. -/
def mapOfSection
    (Φ : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ => True) :
    X ⟶ Canon.relativeNerve G :=
  PartialSection.toMap Φ ≫ (segalReindexIso G).hom

/-- The map of a section lies over finite pointed sets as its source does. -/
theorem mapOfSection_base
    (Φ : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ => True) :
    mapOfSection Φ ≫ relativeNerveBase G = p :=
  rfl

variable (f : X ⟶ Canon.relativeNerve G) (hf : f ≫ relativeNerveBase G = p)

include hf in
/-- The chain of a map to the relative nerve, read in Segal's category. -/
theorem base_comp_segalReindexIso_inv {m : SimplexCategoryᵒᵖ}
    (σ : ((⊤ : X.Subcomplex) : SSet.{u}).obj m) :
    (((⊤ : X.Subcomplex).ι ≫ f ≫ (segalReindexIso G).inv).app m σ).base =
      baseChain (p ≫ toSegalNerve) σ.1 :=
  congrArg (fun k : X ⟶ NFin.{u} => ((k.app m σ.1 : ComposableArrows FinPtd.{u} m.unop.len)) ⋙
    FinPtd.toSegal) hf

/-- The section given by a map to the relative nerve over finite pointed sets. -/
def sectionOfMap :
    PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ => True where
  val c _ x _ := (PartialSection.ofMap _ (base_comp_segalReindexIso_inv f hf)).val c x trivial
  val_map g x _ _ :=
    (PartialSection.ofMap _ (base_comp_segalReindexIso_inv f hf)).val_map g x trivial trivial
  val_push a _ x _ :=
    (PartialSection.ofMap _ (base_comp_segalReindexIso_inv f hf)).val_push a x trivial

/-- The map of the section of a map is the map. -/
theorem mapOfSection_sectionOfMap : mapOfSection (sectionOfMap f hf) = f := by
  have h := PartialSection.ι_toMap (Φ := sectionOfMap f hf) _
    (base_comp_segalReindexIso_inv f hf) fun _ _ _ _ => rfl
  rw [cancel_epi (⊤ : X.Subcomplex).ι] at h
  rw [mapOfSection, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

end InfinityCat.Rectification
