import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.InfinityCat.SiftedColimits
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# Presheaves have sifted colimits

Colimits of presheaves are taken vertex by vertex, so presheaves of spaces have small sifted
colimits as soon as spaces are cocomplete.

See more: Lurie, *Higher topos theory*, Corollary 5.1.2.3.

## Main results

* `InfinityCat.hasSiftedColimits_presheaves`
-/

universe w

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- Presheaves of spaces have small sifted colimits when spaces are cocomplete. -/
theorem hasSiftedColimits_presheaves (hS : SSet.IsCocomplete.{w} kanComplexNerve.{w})
    (C : SSet.{w + 1}) : HasSiftedColimits.{w} (presheaves.{w} C) := fun K hK _ p => by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨h, x, hp, hh⟩ :=
    hasColimitsOfShape_functors (D := C.op) (hasColimitsOfShape_of_isCocomplete hS hK) p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq h x hp hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, ha])⟩

end InfinityCat
