import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Diagrams as diagrams on a product

A category `A` of diagrams of Kan complexes on `E` turns diagrams in `A` on a small category `J`
into diagrams of simplicial sets on `J × E`.  This passage keeps full faithfulness and saturation,
and turns levelwise weak equivalences into levelwise weak equivalences, so the morphisms of
localised categories of diagrams in `A` are again components of coherent transformations.  The
complete n-fold Segal spaces are the first example.

## Main definitions and results

* `CobordismGeneral.Models.indexFunctor J U`: diagrams in `A` as diagrams on `J × E`.
* `CobordismGeneral.Models.IsKanSaturated.index`: it is Kan saturated.
* `CobordismGeneral.Models.diagramEquivalences_index`: its class of maps is the levelwise one.
* `CobordismGeneral.Models.isKanSaturated_inftyNCat`: complete n-fold Segal spaces.
-/

universe v u w

open CategoryTheory Opposite HigherCat

namespace CobordismGeneral.Models

variable {A : Type u} [Category.{v} A] {E : Type} [SmallCategory E] (U : A ⥤ E ⥤ SSet.{w})
  (J : Type) [SmallCategory J]

/-- Diagrams on `J` in a category of diagrams on `E`, as diagrams on `J × E`. -/
abbrev indexFunctor : (J ⥤ A) ⥤ J × E ⥤ SSet.{w} :=
  (Functor.whiskeringRight J A (E ⥤ SSet.{w})).obj U ⋙ Functor.uncurry

/-- A constant diagram becomes the diagram pulled back along the projection. -/
def indexConstIso (a : A) :
    (indexFunctor U J).obj ((Functor.const J).obj a) ≅ CategoryTheory.Prod.snd J E ⋙ U.obj a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [indexFunctor]

variable {U J}

/-- The weak equivalences of diagrams are the levelwise ones. -/
theorem diagramEquivalences_index :
    diagramEquivalences (indexFunctor U J) = (diagramEquivalences U).functorCategory J := by
  ext F G α
  exact ⟨fun h j e => h (j, e), fun h x => h x.1 x.2⟩

/-- Saturation passes to diagrams. -/
theorem IsKanSaturated.index [U.Full] [U.Faithful] (hU : IsKanSaturated U) :
    IsKanSaturated (indexFunctor U J) where
  kan F x := hU.kan (F.obj x.1) x.2
  closed F Z f hf hZ := by
    let Z' : J ⥤ E ⥤ SSet.{w} := Functor.curry.obj Z
    have hZ' : ∀ j, U.essImage (Z'.obj j) := fun j =>
      hU.closed (F.obj j) (Z'.obj j)
        { app := fun e => f.app (j, e)
          naturality := fun e e' g => by
            have h := f.naturality ((𝟙 j, g) : (j, e) ⟶ (j, e'))
            simpa [indexFunctor, Z'] using h }
        (fun e => hf (j, e)) (fun e => hZ (j, e))
    let G : J ⥤ A :=
      { obj := fun j => (hZ' j).witness
        map := fun {i j} g =>
          U.preimage ((hZ' i).getIso.hom ≫ Z'.map g ≫ (hZ' j).getIso.inv)
        map_id := fun j => U.map_injective (by simp)
        map_comp := fun g h => U.map_injective (by simp) }
    exact ⟨G, ⟨Functor.uncurry.mapIso
      (NatIso.ofComponents (fun j => (hZ' j).getIso) fun g => by simp [G]) ≪≫
        eqToIso (Functor.uncurry_obj_curry_obj Z)⟩⟩

/-- Complete n-fold Segal spaces form a Kan saturated category of diagrams. -/
theorem isKanSaturated_inftyNCat (n : ℕ) :
    IsKanSaturated (ObjectProperty.ι (IsCompleteNFoldSegal.{w} (n := n))) where
  kan X k := X.property.2.1 k.unop
  closed X Z f hf hZ :=
    ⟨⟨Z, (isCompleteNFoldSegal_iff_of_isWeakEquivalence f hf (fun k => X.property.2.1 k.unop)
      hZ).1 X.property⟩, ⟨Iso.refl _⟩⟩

/-- The levelwise weak equivalences of complete n-fold Segal spaces. -/
theorem diagramEquivalences_inftyNCat (n : ℕ) :
    diagramEquivalences (ObjectProperty.ι (IsCompleteNFoldSegal.{w} (n := n))) =
      levelwiseWeakEquivalences n := by
  ext X Y f
  exact ⟨fun h k => h (op k), fun h k => h k.unop⟩

end CobordismGeneral.Models
