import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The infinity-category of spaces is cocomplete

The colimit of a small diagram of spaces, built from its elements, is a colimit cocone in the
cocone space of the diagram.

See more: Lurie, *Higher topos theory*, Corollary 4.2.4.8.

## Main results

* `InfinityCat.isCocomplete_kanComplexNerve`
-/

universe w

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- The infinity-category of spaces is cocomplete. -/
theorem isCocomplete_kanComplexNerve : SSet.IsCocomplete.{w} kanComplexNerve.{w} :=
  fun K hK p => by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨h, x, hp, hh⟩ := hasColimitsOfShape_kanComplexNerve hK p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq h x hp hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, ha])⟩

end InfinityCat
