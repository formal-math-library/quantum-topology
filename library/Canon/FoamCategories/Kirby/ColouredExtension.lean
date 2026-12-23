import Canon.FoamCategories.Kirby.KirbyColour
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Extending a functor of several tensor powers to colours

A colour is a filtered colimit of direct summands of finite sums of shifted tensor powers of the
essential circle. So a functor of tuples of these powers, with values in a category that is closed
under these operations, such as bigraded vector spaces, is extended to tuples of colours by asking
that the extension, with values in the same category, preserve finite sums and filtered colimits
in each variable. For values in a category without filtered colimits, such as a homotopy category
of complexes, one first passes to its ind-objects.

## Main definitions

* `FoamCat.colourEmbedding`: a shifted tensor power as a colour.
* `FoamCat.colourInsert`: a tuple with one further colour put at a given place.
* `FoamCat.IsColourExtension`: the extension to colours.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

variable (k : Type) [CommRing k]

/-- A shifted tensor power of the essential circle as a colour. -/
def colourEmbedding : ShiftedDottedTL k ⥤ AnnularColour k :=
  Mat_.embedding _ ⋙ toKaroubi (AnnularBarNatan k) ⋙ Ind.yoneda

variable {k}

/-- A colour for the place `i` and colours for all other places, put together to one tuple.

See more: hrw-kirby-color-khovanov p.68 -/
def colourInsert {C : Type*} [Category C] {r : ℕ} (i : Fin r) :
    ({j : Fin r // j ≠ i} → C) × C ⥤ (Fin r → C) :=
  Functor.pi' fun j =>
    if h : j = i then CategoryTheory.Prod.snd _ _
    else CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Pi.eval (fun _ => C) ⟨j, h⟩

/-- `Ψ` **extends `Φ` objectwise to colours**: both have values in the category `E`; in each
variable, the others being fixed, `Ψ` preserves finite sums and filtered colimits, and on tuples of
shifted tensor powers it is naturally isomorphic to `Φ`.

See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.34
Convention: the extension, which the source names by the same symbol, is a property, as it is determined only up to natural isomorphism; the target `E` is any category, bigraded vector spaces in the source; a target without filtered colimits is first composed with its embedding among ind-objects. -/
structure IsColourExtension {r : ℕ} {E : Type*} [Category E]
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ E)
    (Ψ : (Fin r → AnnularColour k) ⥤ E) : Prop where
  /-- Finite sums are preserved in each variable. -/
  preservesFiniteCoproducts : ∀ (i : Fin r) (X : {j : Fin r // j ≠ i} → AnnularColour k),
    PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ)
  /-- Filtered colimits are preserved in each variable. -/
  preservesFilteredColimits : ∀ (i : Fin r) (X : {j : Fin r // j ≠ i} → AnnularColour k),
    PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ)
  /-- On shifted tensor powers it is the given functor. -/
  restriction : Nonempty (Functor.pi (fun _ : Fin r => colourEmbedding k) ⋙ Ψ ≅ Φ)

end FoamCat
