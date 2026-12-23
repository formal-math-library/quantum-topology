/-
Every closed oriented surface is a standard surface of a model with standard values.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Cover
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Surfaces
import Canon.Lemmas.BordismPresentation.Generation.Surface.StandardValues

/-!
# Standard surfaces cover all closed surfaces

For a model whose object is the circle and whose four generating 1-morphisms have the classes of
the pair of pants, the reversed pair of pants, the disc and the cap, every closed oriented surface
is identified by diffeomorphisms with the surface of a standard closed sentence.

## Main results

* `BordismPresentation.Generation.exists_iso_standardSurface`: the cover.
-/

open CategoryTheory Bicategory BordismB
open BordismPresentation.Surfaces

noncomputable section

namespace BordismPresentation.Generation

variable (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- **Every closed oriented surface is a standard one.** -/
theorem exists_iso_standardSurface (hobj : φ.obj = fun _ => circle)
    (hpants : classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : classOf (φ.hom .cap) ≍ Hom.mk cap) (L : ClosedOrientedManifold 2) :
    ∃ (hs : List ℕ) (e : L ≅ standardSurface φ hs),
      diffeoClasses 2 e.hom ∧ diffeoClasses 2 e.inv := by
  obtain ⟨obj, hom, hom₂, rel⟩ := φ
  subst hobj
  have : IsEmpty ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨S, e, he, he'⟩ := exists_iso_toSurface
    (M := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as)
    (N := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as) L
  obtain ⟨hs, ⟨p⟩⟩ := exists_collarDiffeo_closedStandard hom (eq_of_heq hpants)
    (eq_of_heq hcopants) (eq_of_heq hcup) (eq_of_heq hcap) S
  obtain ⟨e₂, h₂, h₂'⟩ := diffeoClasses_surfaceDiffeo p
  exact ⟨hs, e ≪≫ e₂, (diffeoClasses 2).comp_mem _ _ he h₂,
    (diffeoClasses 2).comp_mem _ _ h₂' he'⟩

end BordismPresentation.Generation
