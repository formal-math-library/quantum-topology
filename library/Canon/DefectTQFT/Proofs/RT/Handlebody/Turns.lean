/-
Full turns of neighbouring feet of the loops.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Legs

/-!
# Turns of neighbouring feet

A full turn of the feet `i, …, i + m - 1` of a row, and the maps of `F ^ n` which it induces
through the legs of the coend.

## Main definitions

* `DefectTQFT.HandlebodyModel.rowTurn`: the twist on a segment of a row.
* `DefectTQFT.HandlebodyModel.TurnsLegs`: a map of `F ^ n` is induced by such a twist.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
theorem take_append_segment (R : List (C × Bool)) (i m : ℕ) :
    R.take i ++ ((R.drop i).take m ++ (R.drop i).drop m) = R := by
  rw [List.take_append_drop, List.take_append_drop]

/-- The object of a row, cut before and after the segment of length `m` from `i` on. -/
def rowCut (R : List (C × Bool)) (i m : ℕ) :
    rowObj R ≅ rowObj (R.take i) ⊗ (rowObj ((R.drop i).take m) ⊗ rowObj ((R.drop i).drop m)) :=
  eqToIso ((congrArg rowObj (take_append_segment R i m).symm).trans
      (congrArg RibbonGraphB.tensorList List.map_append)) ≪≫ (tensorListAppend _ _).symm ≪≫
    whiskerLeftIso _ (eqToIso (congrArg RibbonGraphB.tensorList List.map_append) ≪≫
      (tensorListAppend _ _).symm)

/-- The twist on the segment of length `m` from `i` on. -/
def rowTurn (R : List (C × Bool)) (i m : ℕ) : rowObj R ⟶ rowObj R :=
  (rowCut R i m).hom ≫ _ ◁ θ.hom.app (rowObj ((R.drop i).take m)) ▷ _ ≫ (rowCut R i m).inv

/-- The map `K` of `F ^ n` is induced by the full turn of the segment of length `m` from `i` on
of the pairs of feet. -/
def TurnsLegs (F : BraidedCategory.CoendAlgebra C) (n i m : ℕ)
    (K : (Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n : C) ⟶
      (Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n : C)) : Prop :=
  ∀ X : Fin n → C, pairLegs F n X ≫ K = rowTurn θ (pairRow X) i m ≫ pairLegs F n X

end DefectTQFT.HandlebodyModel

end
