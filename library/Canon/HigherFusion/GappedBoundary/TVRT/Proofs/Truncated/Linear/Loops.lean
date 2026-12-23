/-
Endomorphisms of identities in 2-categories, along maps and spans of maps.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Lifted
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Linked
import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat

/-!
# Endomorphisms of identities along maps

The endomorphisms of the identity of an object of a 2-category are those of an object of a homotopy
category. A map that is fully faithful at the object, and a span of two such maps, carry them over
by an equivalence of the homotopy categories.

* `FurtherProofs.TVRT.linked_of_map`: the case of a map.
* `FurtherProofs.TVRT.linked_of_corresponds`: the case of a span.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion FusionFieldTheory

noncomputable section

universe u

namespace FurtherProofs.TVRT

theorem map_homMk_comp_eqToHom {Z W : NUpleSimplicialSpace.{u} 1} (g : Z ⟶ W) {z : Z.Obj}
    {w : W.Obj} (hz : objMap g z = w) (ℓ : (Z.homSpace z z).Obj) :
    (hoCat.map g).map (hoCat.homMk ℓ) ≫ eqToHom (congrArg hoCat.mk hz) =
      eqToHom (congrArg hoCat.mk hz) ≫ hoCat.homMk (objMap (homSpaceMapOfEq g hz hz) ℓ) := by
  subst hz
  rw [hoCat.map_map_homMk]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A map of 2-categories that is an equivalence on the endomorphisms of an object carries the
endomorphisms of its identity to those of the identity of its image. -/
theorem linked_of_map {Y Y' : NUpleSimplicialSpace.{u} 2} (f : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
    (h : objMap f y = y') (hf : (hoCat.map (homSpaceMapOfEq f h h)).IsEquivalence) :
    Linked (hoCat.mk (Y.idHom y)) (hoCat.mk (Y'.idHom y')) fun a b =>
      ∃ ℓ : (endId Y y).Obj, a = hoCat.homMk ℓ ∧ b = hoCat.homMk (objMap (endIdMap f h) ℓ) := by
  refine (Linked.of_functor (hoCat.map (homSpaceMapOfEq f h h))
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom f h)))).mono ?_
  rintro _ _ ⟨ℓ, rfl, rfl⟩
  exact map_homMk_comp_eqToHom (homSpaceMapOfEq f h h) (objMap_homSpaceMapOfEq_idHom f h) ℓ

/-- A map that is fully faithful at an object is an equivalence on the endomorphisms there. -/
theorem isEquivalence_map_of_isDwyerKanEquivalence {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y)
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y)
    (hf : IsDwyerKanEquivalence (homSpaceMap f x x)) :
    (hoCat.map (homSpaceMapOfEq f h h)).IsEquivalence := by
  subst h
  exact FurtherTheory.FusionLoops.HigherCat.HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
    (hX.homSpace _ _) (hY.homSpace _ _) _ hf

/-- Endomorphisms of identities correspond under a span of equivalences. -/
theorem linked_of_corresponds {W Y Y' : NUpleSimplicialSpace.{u} 2} {p : W ⟶ Y} {q : W ⟶ Y'}
    {w : W.Obj} {y : Y.Obj} {y' : Y'.Obj} (hp : objMap p w = y) (hq : objMap q w = y')
    (hp' : (hoCat.map (homSpaceMapOfEq p hp hp)).IsEquivalence)
    (hq' : (hoCat.map (homSpaceMapOfEq q hq hq)).IsEquivalence) :
    Linked (hoCat.mk (Y.idHom y)) (hoCat.mk (Y'.idHom y')) fun a b =>
      ∃ (ℓ : (endId Y y).Obj) (ℓ' : (endId Y' y').Obj), Corresponds p q hp hq ℓ ℓ' ∧
        a = hoCat.homMk ℓ ∧ b = hoCat.homMk ℓ' := by
  refine ((linked_of_map p hp hp').symm.trans (linked_of_map q hq hq')).mono ?_
  rintro _ _ ⟨ℓ, ℓ', ⟨L, h, h'⟩, rfl, rfl⟩
  exact ⟨hoCat.homMk L, ⟨L, rfl, (hoCat.homMk_eq_of_isEquivalentObj h).symm⟩, L, rfl,
    (hoCat.homMk_eq_of_isEquivalentObj h').symm⟩

end FurtherProofs.TVRT
