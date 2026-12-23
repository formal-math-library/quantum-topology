/-
A strict symmetric monoidal homomorphism is a strict homomorphism of bicategories.
-/
import Canon.Bordism.Bicategory
import Canon.Lemmas.Bicategory.StrictHomomorphismMaps

/-!
# Strict symmetric monoidal homomorphisms are strict

A symmetric monoidal homomorphism is strict (`SymmetricMonoidalHomomorphism.IsStrict`) when it is a
strict homomorphism of bicategories and its structure cells are coherence cells.  So its maps are a
strict homomorphism of bicategories in the form of `BordismB.BicategoryCells`.

## Main results

* `CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsStrict.bicategoryCells`.
-/

open BordismB

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsStrict

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {H : SymmetricMonoidalHomomorphism M N} (h : H.IsStrict)

include h

/-- The three maps of a strict homomorphism are a strict homomorphism of bicategories. -/
theorem bicategoryCells : BicategoryCells (.of N) M H.obj H.map H.map₂ :=
  ⟨⟨{ toPseudofunctor := H.toPseudofunctor
      map_id a := (h.mapId_eq a).1
      mapId_eq_eqToIso a := (h.mapId_eq a).2
      map_comp f g := (h.mapComp_eq f g).1
      mapComp_eq_eqToIso f g := (h.mapComp_eq f g).2 }, rfl⟩⟩

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsStrict
