/-
Classes of arrows transposed along adjoint arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.Lemmas.FusionFieldTheory.Extension.CyclicHom

/-!
# Transposing different arrows between arrows along adjoint arrows

In a complete fold Segal space let the 1-morphism of an arrow `d : x → y` be left adjoint to that
of `e : y → x`. Then two different classes of higher arrows from the identity of `x` to a composite
`d ; q` are the same as two different ones from `e` to `q`, on the level of homotopy categories of
spaces of arrows. Maps of fold Segal spaces carry such adjunctions to such adjunctions.

## Main results

* `FusionFieldTheory.Dualizable.nontrivial_idHom_comp_iff`: the transposition.
* `FusionFieldTheory.Dualizable.nonempty_adjunction_arr_objMap`: images of adjoint arrows.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge NUpleSimplicialSpace
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Dualizable

universe u

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj}

/-- Two different classes of arrows between arrows are two different 2-morphisms. -/
theorem nontrivial_hom_arr_iff (p q : (X.homSpace x y).Obj) :
    Nontrivial (hoCat.mk p ⟶ hoCat.mk q) ↔ Nontrivial (arr hX p ⟶ arr hX q) :=
  (Functor.FullyFaithful.ofFullyFaithful (arrFunctor hX x y)).homEquiv.nontrivial_congr

variable {d : (X.homSpace x y).Obj} {e : (X.homSpace y x).Obj}
  (adj : Bicategory.Adjunction (arr hX d) (arr hX e))

include adj in
/-- **Transposition.** For adjoint arrows `d` and `e` and an arrow `c` of the class of `d ; q`,
two different classes from the identity to `c` exist exactly when two from `e` to `q` do. -/
theorem nontrivial_idHom_comp_iff {q : (X.homSpace y x).Obj} {c : (X.homSpace x x).Obj}
    (hc : hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk q) :
    Nontrivial (hoCat.mk (X.idHom x) ⟶ hoCat.mk c) ↔ Nontrivial (hoCat.mk e ⟶ hoCat.mk q) := by
  rw [nontrivial_hom_arr_iff hX, nontrivial_hom_arr_iff hX]
  obtain ⟨c', hc', ⟨i⟩⟩ := exists_comp_arr_iso hX d q
  obtain ⟨j⟩ := nonempty_arr_iso hX (hc'.trans hc.symm)
  exact ((Iso.homCongr (arrIdIso hX x) (i ≪≫ j).symm).trans
    (Extension.idHomCompEquiv adj (arr hX q))).nontrivial_congr

variable {X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X') (hX' : IsCompleteNFoldSegal X')

include adj in
/-- **Images of adjoint arrows are adjoint.** -/
theorem nonempty_adjunction_arr_objMap :
    Nonempty (Bicategory.Adjunction
      (arr hX' (x := objMap φ x) (y := objMap φ y) (objMap (homSpaceMapOfEq φ rfl rfl) d))
      (arr hX' (objMap (homSpaceMapOfEq φ rfl rfl) e))) := by
  let μ := pinnedMarkMap (Bridge.cellsMap 1 φ)
    (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  have key : ∀ {a b a' b' : MarkedBicat (isMarked_cells hX')} {f : a ⟶ b} {g : b ⟶ a}
      {f' : a' ⟶ b'} {g' : b' ⟶ a'}, a.mark = a'.mark → b.mark = b'.mark →
      f.edge = f'.edge → g.edge = g'.edge → Bicategory.Adjunction f g →
      Nonempty (Bicategory.Adjunction f' g') := by
    rintro ⟨a⟩ ⟨b⟩ ⟨a'⟩ ⟨b'⟩ f g f' g' ha hb hf hg h
    obtain rfl : a = a' := ha
    obtain rfl : b = b' := hb
    obtain rfl : f = f' := MarkedArr.ext' hf
    obtain rfl : g = g' := MarkedArr.ext' hg
    exact ⟨h⟩
  exact key (mapPoint_objMark φ x) (mapPoint_objMark φ y)
    (mapPoint_edge_arrFunctor φ rfl rfl hX hX' d) (mapPoint_edge_arrFunctor φ rfl rfl hX hX' e)
    (μ.pseudofunctor.mapAdjunction adj)

end FusionFieldTheory.Dualizable
