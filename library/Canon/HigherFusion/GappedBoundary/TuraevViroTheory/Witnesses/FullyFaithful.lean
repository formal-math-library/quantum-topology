import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Fully faithful maps reflect equivalence of objects

A map of complete fold Segal spaces that is a Dwyer–Kan equivalence on the spaces of arrows
between any two objects is fully faithful on homotopy categories, so objects with equivalent images
are equivalent.

* `HigherCat.isEquivalentObj_of_isDwyerKanEquivalence_homSpaceMap`.
-/

universe u

open CategoryTheory

namespace HigherCat

open NUpleSimplicialSpace HoCatSanity

/-- A fully faithful map of complete fold Segal spaces reflects equivalence of objects. -/
theorem isEquivalentObj_of_isDwyerKanEquivalence_homSpaceMap {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y)
    (hf : ∀ x y : X.Obj, IsDwyerKanEquivalence (homSpaceMap f x y)) {x y : X.Obj}
    (h : IsEquivalentObj Y (objMap f x) (objMap f y)) : IsEquivalentObj X x y := by
  have hS := (isCompleteSegalSpace_zeroSlice hX).1
  have full : ∀ (a b : X.Obj) (g : (hoCat.map f).obj (hoCat.mk a) ⟶ (hoCat.map f).obj (hoCat.mk b)),
      ∃ g' : hoCat.mk a ⟶ hoCat.mk b, (hoCat.map f).map g' = g := fun a b g => by
    obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq (x := objMap f a) (y := objMap f b)
      (isCompleteSegalSpace_zeroSlice hY).1 g
    obtain ⟨q, hq⟩ := (hf a b).surjective_quot_map (Quot.mk _ c)
    obtain ⟨d, rfl⟩ := Quot.exists_rep q
    exact ⟨hoCat.homMk d, (hoCat.map_map_homMk f d).trans (.trans (congrArg (fun c =>
      (CategoryTheory.Quotient.functor (hoRel Y)).map ((Paths.of (HoQuiver Y)).map c)) hq) hc)⟩
  have faithful : ∀ (a b : X.Obj) (g g' : hoCat.mk a ⟶ hoCat.mk b),
      (hoCat.map f).map g = (hoCat.map f).map g' → g = g' := fun a b g g' e => by
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hS g
    obtain ⟨d, rfl⟩ := hoCat.exists_homMk_eq hS g'
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at e
    exact hoCat.homMk_eq_of_isEquivalentObj ((hf a b).isEquivalentObj_of_map
      (isCompleteNFoldSegal_homSpace hX a b) (isCompleteNFoldSegal_homSpace hY _ _)
        ((hoCat.homMk_eq_iff_of_isNFoldSegal hY.1 _ _).1 e))
  obtain ⟨i⟩ : Nonempty ((hoCat.map f).obj (hoCat.mk x) ≅ (hoCat.map f).obj (hoCat.mk y)) :=
    hoCat.nonempty_iso_of_isEquivalentObj h
  obtain ⟨u, hu⟩ := full x y i.hom
  obtain ⟨v, hv⟩ := full y x i.inv
  refine isEquivalentObj_of_hoCat_iso hX ⟨u, v, faithful x x _ _ ?_, faithful y y _ _ ?_⟩
  · rw [(hoCat.map f).map_comp, hu, hv, i.hom_inv_id, (hoCat.map f).map_id]
  · rw [(hoCat.map f).map_comp, hu, hv, i.inv_hom_id, (hoCat.map f).map_id]

end HigherCat
