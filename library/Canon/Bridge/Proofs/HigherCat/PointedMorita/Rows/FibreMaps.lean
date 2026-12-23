/-
Maps of fibres over a common base.
-/
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The maps of fibres given by maps over the base

A map over a simplicial set `S` restricts to the fibres over every vertex of `S`.  Composition
with it restricts to the maps over a given map into `S`, the fibres of composition with the
projections.

## Main definitions and results

* `SSet.fibreOverMap`
* `SSet.fibreOverMap_comp`, `SSet.ihom_map_comp_eq`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace SSet

variable {S W X Y : SSet.{u}} {pW : W ⟶ S} {pX : X ⟶ S} {pY : Y ⟶ S}

/-- A map over the base sends a fibre into the fibre over the same vertex. -/
theorem range_fibreOverMap_le (a : W ⟶ X) (ha : a ≫ pX = pW) (s : S _⦋0⦌) :
    Subcomplex.range ((fibre pW s).ι ≫ a) ≤ fibre pX s :=
  range_le_fibre _ _ _ (by rw [Category.assoc, ha, fibre_ι_comp])

/-- The map of fibres given by a map over the base. -/
noncomputable def fibreOverMap (a : W ⟶ X) (ha : a ≫ pX = pW) (s : S _⦋0⦌) :
    (fibre pW s : SSet.{u}) ⟶ (fibre pX s : SSet.{u}) :=
  Subcomplex.lift _ (range_fibreOverMap_le a ha s)

/-- The map of fibres followed by the inclusion. -/
@[reassoc (attr := simp)]
theorem fibreOverMap_ι (a : W ⟶ X) (ha : a ≫ pX = pW) (s : S _⦋0⦌) :
    fibreOverMap a ha s ≫ (fibre pX s).ι = (fibre pW s).ι ≫ a :=
  Subcomplex.lift_ι _ _

/-- The maps of fibres compose. -/
theorem fibreOverMap_comp (a : W ⟶ X) (ha : a ≫ pX = pW) (b : X ⟶ Y) (hb : b ≫ pY = pX)
    (s : S _⦋0⦌) :
    fibreOverMap a ha s ≫ fibreOverMap b hb s =
      fibreOverMap (a ≫ b) (by rw [Category.assoc, hb, ha]) s :=
  (cancel_mono (fibre pY s).ι).1 (by simp)

/-- Composition with a map over the base lies over composition with the projections. -/
theorem ihom_map_comp_eq (K : SSet.{u}) (a : W ⟶ X) (ha : a ≫ pX = pW) :
    (ihom K).map a ≫ (ihom K).map pX = (ihom K).map pW := by
  rw [← Functor.map_comp, ha]

end SSet
