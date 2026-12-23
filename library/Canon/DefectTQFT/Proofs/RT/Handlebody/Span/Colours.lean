/-
The count of colourings of a surface with a row of marked points.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The count of colourings

Cutting a surface of genus `h` with marked points of a list of signed colours down to a sphere
gives two marked points of one simple colour and opposite signs at each step; the count is the
sum over the colourings of the dimensions of the invariants of the final row.

## Main definitions

* `DefectTQFT.RT.colourCount`.

## Main results

* `DefectTQFT.RT.colourCount_perm`: the order of the list does not matter.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- Reordered lists have isomorphic products. -/
theorem nonempty_tensorList_iso_of_perm {l l' : List C} (h : l.Perm l') :
    Nonempty (tensorList l ≅ tensorList l') := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | @cons a l l' _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨tensorListCons a l ≪≫ whiskerLeftIso a e ≪≫ (tensorListCons a l').symm⟩
  | swap a b l =>
    exact ⟨tensorListCons b (a :: l) ≪≫ whiskerLeftIso b (tensorListCons a l) ≪≫
      (α_ b a _).symm ≪≫ whiskerRightIso (β_ b a) _ ≪≫ α_ a b _ ≪≫
      (whiskerLeftIso a (tensorListCons b l)).symm ≪≫ (tensorListCons a (b :: l)).symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := ih'
    exact ⟨e ≪≫ e'⟩

variable [RightRigidCategory C] (k : Type v) [Field k] [Preadditive C] [Linear k C]
  [Fintype (TensorCat.SimpleClass C)]

/-- The number of colourings of a surface of genus `h` with points of the signed colours `l`,
weighted by the invariants of the row after cutting. -/
def colourCount : List (C × Bool) → ℕ → ℕ
  | l, 0 => Module.finrank k (𝟙_ C ⟶ rowObj l)
  | l, h + 1 => ∑ a : TensorCat.SimpleClass C, colourCount (l ++ [(a.out, true), (a.out, false)]) h

/-- The count does not see the order of the list. -/
theorem colourCount_perm : ∀ (h : ℕ) {l l' : List (C × Bool)}, l.Perm l' →
    colourCount k l h = colourCount k l' h
  | 0, l, l', p => by
    obtain ⟨e⟩ := nonempty_tensorList_iso_of_perm (p.map endColour)
    exact (CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq
  | h + 1, l, l', p => Finset.sum_congr rfl fun _ _ =>
    colourCount_perm h (p.append_right _)

end DefectTQFT.RT

end
