/-
The recursive definitions of the homotopy category and of Dwyer-Kan equivalences, as they are
printed for n-fold Segal spaces.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Homotopy categories and Dwyer–Kan equivalences of n-fold Segal spaces

Calaque and Scheimbauer define the homotopy category of an n-fold Segal space by recursion
(Definition 2.11): the morphisms from `x` to `y` are the isomorphism classes of the objects of the
homotopy category of the (n-1)-fold Segal space of morphisms. A map is a Dwyer–Kan equivalence
(Definition 2.12) when its functor on homotopy categories is essentially surjective and its maps on
spaces of morphisms are Dwyer–Kan equivalences. Both hold for the definitions of the library.

## Main statements

* `Checks.HomotopyCategory.homEquiv`, `Checks.HomotopyCategory.homEquivComponents`
* `Checks.HomotopyCategory.isDwyerKanEquivalence_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherCat.HoCatSanity

namespace Checks.HomotopyCategory

variable {n : ℕ}

/-- Objects of an (n+1)-fold Segal space are equivalent when they are isomorphic in the homotopy
category. -/
theorem isEquivalentObj_iff_nonempty_iso {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (x y : X.Obj) :
    IsEquivalentObj X x y ↔ Nonempty (HigherCat.hoCat.mk x ≅ HigherCat.hoCat.mk y) := by
  refine ⟨nonempty_hoCat_iso_of_isEquivalentObj, fun ⟨i⟩ => ?_⟩
  have hz := IsNFoldSegal.isSegalSpace_zeroSlice hX
  have key {x y : X.Obj} (i : HigherCat.hoCat.mk x ≅ HigherCat.hoCat.mk y)
      {a : (X.homSpace x y).Obj} {b : (X.homSpace y x).Obj} (ha : i.hom = hoCat.homMk a)
      (hb : i.inv = hoCat.homMk b) :
      ∃ t : (X.compSpace x y x).Obj, Quot.mk _ (objMap (X.compFirst x y x) t) =
          (Quot.mk _ a : ArrowClass X x y) ∧
        Quot.mk _ (objMap (X.compSecond x y x) t) = (Quot.mk _ b : ArrowClass X y x) ∧
        Quot.mk _ (objMap (X.compComposite x y x) t) =
          (Quot.mk _ (X.idHom x) : ArrowClass X x x) := by
    obtain ⟨t, h₁, h₂⟩ := hasComposites_of_isSegalSpace X hz x y x (Quot.mk _ a) (Quot.mk _ b)
    refine ⟨t, h₁, h₂, Quot.sound ((hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).1 ?_)⟩
    rw [← hoCat.homMk_comp, hoCat.homMk_congr h₁, hoCat.homMk_congr h₂, ← ha, ← hb, i.hom_inv_id,
      hoCat.homMk_idHom]
  obtain ⟨a, ha⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hz i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hz i.inv
  exact ⟨Quot.mk _ a, Quot.mk _ b, key i ha hb, key i.symm hb ha⟩

/-- **Definition 2.11.** The morphisms from `x` to `y` in the homotopy category of an (n+2)-fold
Segal space are the isomorphism classes of objects in the homotopy category of the (n+1)-fold Segal
space of morphisms from `x` to `y`. -/
noncomputable def homEquiv {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
    (x y : X.Obj) : Quotient (isIsomorphicSetoid (HigherCat.hoCat (X.homSpace x y))) ≃
      (HigherCat.hoCat.mk x ⟶ HigherCat.hoCat.mk y) :=
  .ofBijective (Quotient.lift (fun p => HigherCat.hoCat.homMk (X := X) (x := x) (y := y) p.as)
    fun p q h => (hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).2
      ((isEquivalentObj_iff_nonempty_iso (hX.homSpace x y) _ _).2 h)) (by
    refine ⟨fun p q => Quotient.inductionOn₂ p q fun p q h => Quotient.sound
      ((isEquivalentObj_iff_nonempty_iso (hX.homSpace x y) _ _).1
        ((hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).1 h)), fun f => ?_⟩
    obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X
      (IsNFoldSegal.isSegalSpace_zeroSlice hX) f
    exact ⟨⟦HigherCat.hoCat.mk a⟧, rfl⟩)

/-- The isomorphism class of an arrow is sent to the morphism that the arrow gives. -/
theorem homEquiv_mk {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) :
    homEquiv hX x y ⟦HigherCat.hoCat.mk a⟧ = HigherCat.hoCat.homMk a :=
  rfl

/-- The morphisms from `x` to `y` in the homotopy category of a Segal space are the path components
of the space of morphisms from `x` to `y`. -/
noncomputable def homEquivComponents {X : NUpleSimplicialSpace.{u} 1} (hX : IsNFoldSegal X)
    (x y : X.Obj) : SSet.π₀ ((X.homSpace x y).obj (op (zeroIndex 0))) ≃
      (HigherCat.hoCat.mk x ⟶ HigherCat.hoCat.mk y) :=
  .ofBijective (SSet.π₀.lift (fun a => HigherCat.hoCat.homMk (X := X) (x := x) (y := y) a)
    fun _ _ e => (hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).2 (SSet.π₀.sound e)) (by
    refine ⟨fun p q h => ?_, fun f => ?_⟩
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective p
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective q
      exact (hoCat.homMk_eq_iff_of_isNFoldSegal hX a b).1 h
    · obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X
        (IsNFoldSegal.isSegalSpace_zeroSlice hX) f
      exact ⟨SSet.π₀.mk a, rfl⟩)

/-- **Definition 2.12.** A map to an (n+1)-fold Segal space is a Dwyer–Kan equivalence when the
functor on homotopy categories is essentially surjective and the maps on spaces of morphisms are
Dwyer–Kan equivalences. -/
theorem isDwyerKanEquivalence_iff {X Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsNFoldSegal Y)
    (f : X ⟶ Y) :
    IsDwyerKanEquivalence f ↔ (HigherCat.hoCat.map f).EssSurj ∧
      ∀ x x' : X.Obj, IsDwyerKanEquivalence (homSpaceMap f x x') := by
  refine and_congr_left fun _ => ⟨fun h => ⟨fun q => ?_⟩, fun h y => ?_⟩
  · obtain ⟨x, hx⟩ := h q.as
    exact ⟨HigherCat.hoCat.mk x, (isEquivalentObj_iff_nonempty_iso hY _ _).1 hx⟩
  · obtain ⟨p, hp⟩ := h.mem_essImage (HigherCat.hoCat.mk y)
    exact ⟨p.as, (isEquivalentObj_iff_nonempty_iso hY _ _).2 hp⟩

end Checks.HomotopyCategory
