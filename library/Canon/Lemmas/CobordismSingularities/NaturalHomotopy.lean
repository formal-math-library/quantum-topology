import Canon.CobordismSingularities.NaturalHomotopy
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Composites of homotopic maps of diagrams

Homotopic maps of diagrams of spaces stay homotopic after composition with fixed maps.

## Main results

* `CobordismSingularities.AreNaturallyHomotopic.precomp`, `.postcomp`: composition with a map
  before and after.
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial

namespace CobordismSingularities.AreNaturallyHomotopic

variable {D : Type w} [Category.{v} D] {A B C : D ⥤ SSet.{u}}

/-- A map followed by homotopic maps. -/
theorem precomp (k : C ⟶ A) {f g : A ⟶ B} (h : AreNaturallyHomotopic f g) :
    AreNaturallyHomotopic (k ≫ f) (k ≫ g) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    refine .rel _ _ ⟨fun d => HigherCat.homotopyPrecomp (k.app d) (H d), fun d d' a => ?_⟩
    show C.map a ▷ Δ[1] ≫ k.app d' ▷ Δ[1] ≫ (H d').h = (k.app d ▷ Δ[1] ≫ (H d).h) ≫ B.map a
    rw [← comp_whiskerRight_assoc, k.naturality, comp_whiskerRight_assoc, hH, Category.assoc]
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g l _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Homotopic maps followed by a map. -/
theorem postcomp {f g : A ⟶ B} (h : AreNaturallyHomotopic f g) (l : B ⟶ C) :
    AreNaturallyHomotopic (f ≫ l) (g ≫ l) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    refine .rel _ _ ⟨fun d => HigherCat.homotopyPostcomp (H d) (l.app d), fun d d' a => ?_⟩
    show A.map a ▷ Δ[1] ≫ (H d').h ≫ l.app d' = ((H d).h ≫ l.app d) ≫ C.map a
    rw [← Category.assoc, hH, Category.assoc, l.naturality, Category.assoc]
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g l _ _ ih ih' => exact .trans _ _ _ ih ih'

end CobordismSingularities.AreNaturallyHomotopic
