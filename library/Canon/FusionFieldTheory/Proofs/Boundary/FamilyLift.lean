/-
Classes of arrows and cells of paths with equal images.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FamilyDescent
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.FusionFieldTheory.Powers.EqualizerHoCat

/-!
# Classes of arrows and cells

A map of fold Segal spaces carries the cell of a class of higher arrows to the cell of the image
class, and a class with equal images in a complete target comes from a fibred equaliser.

## Main results

* `FusionFieldTheory.Boundary.cellsHom_map_eq_iff`: images of cells of classes.
* `FusionFieldTheory.Boundary.exists_map_eq_of_equalized_complete`: lifting classes.
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

section Cells

/-- Renaming the ends of a morphism. -/
theorem eq_conj_iff {C : Type*} [Category C] {a b a' b' : C} (ea : a = a') (eb : b = b')
    (f : a ⟶ b) (g : a' ⟶ b') :
    f = eqToHom ea ≫ g ≫ eqToHom eb.symm ↔ eqToHom ea.symm ≫ f ≫ eqToHom eb = g := by
  subst ea eb
  simp

variable {n : ℕ} {X' X : NUpleSimplicialSpace.{u} (n + 2)} (hX' : IsCompleteNFoldSegal X')
  (hX : IsCompleteNFoldSegal X) (φ : X' ⟶ X) {x y : X'.Obj} {x₀ y₀ : X.Obj}
  (hx : objMap φ x = x₀) (hy : objMap φ y = y₀) {p q : (X'.homSpace x y).Obj}
  {p₀ q₀ : (X.homSpace x₀ y₀).Obj} (hp : objMap (homSpaceMapOfEq φ hx hy) p = p₀)
  (hq : objMap (homSpaceMapOfEq φ hx hy) q = q₀)

/-- A cell which is the image of a class, renamed, goes to the image of the class. -/
theorem cellsHom_map_eq_iff (α : hoCat.mk p ⟶ hoCat.mk q) (θ : hoCat.mk p₀ ⟶ hoCat.mk q₀) :
    (cellsHom hX' hX φ hx hy).map ((arrFunctor hX' x y).map α) =
        eqToHom ((cellsHom_obj_arr hX' hX φ hx hy p).trans (congrArg (arr hX) hp)) ≫
          (arrFunctor hX x₀ y₀).map θ ≫
            eqToHom ((cellsHom_obj_arr hX' hX φ hx hy q).trans (congrArg (arr hX) hq)).symm ↔
      (eqToIso (congrArg hoCat.mk hp)).homCongr (eqToIso (congrArg hoCat.mk hq))
          ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α) = θ := by
  subst hp hq
  have e : eqToHom (cellsHom_obj_arr hX' hX φ hx hy p).symm ≫
      (cellsHom hX' hX φ hx hy).map ((arrFunctor hX' x y).map α) ≫
        eqToHom (cellsHom_obj_arr hX' hX φ hx hy q) =
      (arrFunctor hX x₀ y₀).map ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α) :=
    HoPoint.arrow_injective ((arrow_eqToHom_cell _ _ _).trans
      (arrow_cellsHom_map hX' hX φ hx hy α))
  refine (eq_conj_iff _ _ _ _).trans
    ⟨fun h => ((Category.id_comp _).trans (Category.comp_id _)).trans
      ((arrFunctor hX x₀ y₀).map_injective (e.symm.trans h)), fun h => e.trans
        (congrArg (arrFunctor hX x₀ y₀).map
          (((Category.id_comp _).trans (Category.comp_id _)).symm.trans h))⟩

end Cells

section Equalizer

variable {m : ℕ} {P L Z : NUpleSimplicialSpace.{u} (m + 1)} {r : P ⟶ L} {e₀ e₁ : L ⟶ Z}
  (h : ∀ j, IsFibredEqualizer (r.app j) (e₀.app j) (e₁.app j))
  (hL : IsSegalSpace L.zeroSlice) {x y : P.Obj} {x' y' : L.Obj} {x'' y'' : Z.Obj}
  (hx : objMap r x = x') (hy : objMap r y = y') (hx₀ : objMap e₀ x' = x'')
  (hy₀ : objMap e₀ y' = y'') (hx₁ : objMap e₁ x' = x'') (hy₁ : objMap e₁ y' = y'')

include h hL in
/-- A morphism with equal images in a complete target comes from the equaliser. -/
theorem exists_map_eq_of_equalized_complete (hZ : IsCompleteNFoldSegal Z)
    (φ : hoCat.mk x' ⟶ hoCat.mk y')
    (hφ : (eqToIso (congrArg hoCat.mk hx₀)).homCongr (eqToIso (congrArg hoCat.mk hy₀))
        ((hoCat.map e₀).map φ) =
      (eqToIso (congrArg hoCat.mk hx₁)).homCongr (eqToIso (congrArg hoCat.mk hy₁))
        ((hoCat.map e₁).map φ)) :
    ∃ ψ : hoCat.mk x ⟶ hoCat.mk y,
      (eqToIso (congrArg hoCat.mk hx)).homCongr (eqToIso (congrArg hoCat.mk hy))
        ((hoCat.map r).map ψ) = φ := by
  obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hL φ
  rw [homCongr_map_homMk e₀ hx₀ hy₀, homCongr_map_homMk e₁ hx₁ hy₁] at hφ
  have hπ := π₀_mk_eq_of_homMk_eq hZ hφ
  obtain ⟨p, hp⟩ := (isFibredEqualizer_homSpaceMapOfEq h hx hy hx₀ hy₀ hx₁ hy₁
    (op (zeroIndex m))).exists_π₀_eq c hπ
  refine ⟨hoCat.homMk p, (homCongr_map_homMk r hx hy p).trans ?_⟩
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hp)

end Equalizer

end FusionFieldTheory.Boundary
