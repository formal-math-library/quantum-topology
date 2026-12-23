import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Detecting equivalences of sources at the image of a left adjoint

Let `E : B ⥤ D` be left adjoint to `π : D ⥤ B`.  The mapping space out of a diagram on `D` is
the limit over `B` of the mapping spaces out of its products with the diagrams that the objects
`E b` corepresent, so a map of diagrams is inverted by the maps into an injectively fibrant
diagram as soon as its products with these diagrams are.  For pictures `E` picks out the boxes
without gaps and `π` remembers simplices and rotations only.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_of_adjunction`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {B D : Type} [SmallCategory B] [SmallCategory D] {E : B ⥤ D} {π : D ⥤ B}

/-- **Weak equivalences of mapping spaces are detected at the image of a left adjoint.** -/
theorem isWeakEquivalence_precomp_of_adjunction (adj : E ⊣ π) {X Y Z : D ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (m : X ⟶ Y)
    (h : ∀ b, Canon.IsWeakEquivalence
      (mapSpace.precomp (m ▷ Canon.mapSpace.corep (E.obj b)) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp m Z) := by
  have adj' := adj.whiskerLeft SSet.{0}
  have hfib : ∀ A : D ⥤ SSet.{0},
      Canon.IsInjectivelyFibrant (E ⋙ Canon.diagramExp A Z) := fun A ↦
    Canon.IsInjectivelyFibrant.of_adjunction adj'
      (Canon.isInjectivelyFibrant_diagramExp A hZ)
  let g := (MonoidalClosed.pre m).app Z
  let p := Functor.whiskerLeft E g
  have hl : ∀ b, Canon.IsWeakEquivalence (p.app b) := fun b ↦
    (Canon.mapSpace.isWeakEquivalence_pre_app_iff m Z (E.obj b)).2
      ((Canon.mapSpace.isWeakEquivalence_precomp_whiskerRight_corep_iff m Z _).2 (h b))
  have hp : Canon.IsWeakEquivalence (mapSpace.postcomp (𝟙_ (B ⥤ SSet.{0})) p) :=
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise (g := p) hl (hfib Y) (hfib X) _
  have hq := (Canon.mapSpace.isWeakEquivalence_postcomp_map_iff adj' (𝟙_ (B ⥤ SSet.{0})) g).1 hp
  have hp' := (Canon.mapSpace.isWeakEquivalence_postcomp_pre_iff m (π ⋙ 𝟙_ (B ⥤ SSet.{0})) Z).1 hq
  change Canon.IsWeakEquivalence (mapSpace.precomp (m ▷ 𝟙_ (D ⥤ SSet.{0})) Z) at hp'
  have hi : ∀ W : D ⥤ SSet.{0}, IsIso (mapSpace.precomp (ρ_ W).hom Z) := fun W ↦
    ⟨mapSpace.precomp (ρ_ W).inv Z,
      by rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have := hi X
  have := hi Y
  rw [← Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (mapSpace.precomp (ρ_ X).hom Z)),
    ← Canon.mapSpace.precomp_comp, ← rightUnitor_naturality, Canon.mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)]
  exact hp'

end HigherFusion

end
