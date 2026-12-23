/-
An enriched coend does not depend on the choice of a universal cowedge.
-/
import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Enriched coends are unique

The enriched coend `∫^d G d ⊗ F d` is the object under a chosen universal cowedge.  The object under
any other universal cowedge is isomorphic to it by exactly one isomorphism that respects the legs.

## Main results

* `CategoryTheory.existsUnique_iso_enrichedCoend`
-/

namespace CategoryTheory

open MonoidalCategory Opposite ForgetEnrichment
open scoped MonoidalClosed

universe w u u₁ u₂

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
  {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M} {c : EnrichedCowedge G F}

/-- A universal cowedge has exactly one morphism to every other one. -/
theorem EnrichedCowedge.IsUniversal.existsUnique_hom (h : c.IsUniversal)
    (c' : EnrichedCowedge G F) : ∃! f : of V c.pt ⟶ of V c'.pt,
      ∀ d, c.ι d ≫ eHomWhiskerLeft V (of V (F.obj d)) f = c'.ι d :=
  h.underlying c'

/-- Morphisms from a universal cowedge to another cowedge and back compose to the identity. -/
theorem EnrichedCowedge.IsUniversal.comp_eq_id (h : c.IsUniversal) {c' : EnrichedCowedge G F}
    {f : of V c.pt ⟶ of V c'.pt} {g : of V c'.pt ⟶ of V c.pt}
    (hf : ∀ d, c.ι d ≫ eHomWhiskerLeft V (of V (F.obj d)) f = c'.ι d)
    (hg : ∀ d, c'.ι d ≫ eHomWhiskerLeft V (of V (F.obj d)) g = c.ι d) : f ≫ g = 𝟙 _ :=
  (h.existsUnique_hom c).unique
    (fun d => (congrArg (c.ι d ≫ ·) (eHomWhiskerLeft_comp V (of V (F.obj d)) f g)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (hf d)).trans (hg d))
    fun d => (congrArg (c.ι d ≫ ·) (eHomWhiskerLeft_id V (of V (F.obj d)) (of V c.pt))).trans <|
      Category.comp_id _

/-- **The chosen coend is harmless**: the object under any universal cowedge is isomorphic to the
enriched coend by exactly one isomorphism that respects the legs. -/
theorem existsUnique_iso_enrichedCoend [h : HasEnrichedCoend G F] (hc : c.IsUniversal) :
    ∃! e : of V (enrichedCoend G F) ≅ of V c.pt,
      ∀ d, (enrichedCoendCowedge G F).ι d ≫ eHomWhiskerLeft V (of V (F.obj d)) e.hom = c.ι d := by
  have h0 : (enrichedCoendCowedge G F).IsUniversal := h.exists_isUniversal.choose_spec
  obtain ⟨f, hf, hu⟩ := h0.existsUnique_hom c
  obtain ⟨g, hg, -⟩ := hc.existsUnique_hom (enrichedCoendCowedge G F)
  exact ⟨⟨f, g, h0.comp_eq_id hf hg, hc.comp_eq_id hg hf⟩, hf, fun e he => Iso.ext (hu _ he)⟩

end CategoryTheory
