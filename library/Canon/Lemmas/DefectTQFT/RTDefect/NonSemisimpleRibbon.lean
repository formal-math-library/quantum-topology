/-
A ribbon category of lines which is not semisimple, and one which is.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.TensorCat.HomSystemSymmetric
import Canon.Lemmas.TensorCat.PointedBalance
import Canon.Lemmas.TensorCat.PointedPivotal
import Mathlib.Order.ULift

/-!
# Two symmetric categories of lines over the rationals

The lines of the ordered group of the integers, in the universe of large categories, form a
symmetric category with duals that is not semisimple; the line of the trivial group forms one
that is split semisimple.  In both the identity is a twist.

## Main results

* `DefectTQFT.RTDefect.not_isSemisimple_orderedLines`
* `DefectTQFT.RTDefect.isTwist_orderedLines`, `DefectTQFT.RTDefect.isTwist_unitLine`
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace DefectTQFT.RTDefect

instance addLeftMono_uliftInt : AddLeftMono (ULift.{1} ℤ) :=
  ⟨fun a _ _ h => Int.add_le_add_left h a.down⟩

instance addRightMono_uliftInt : AddRightMono (ULift.{1} ℤ) :=
  ⟨fun a _ _ h => Int.add_le_add_right h a.down⟩

/-- The lines of the ordered integers. -/
abbrev OrderedLines : Type 1 :=
  (HomSystem.ofLE ℚ ℚ (ULift.{1} ℤ)).Cat

/-- No line of the ordered integers is simple. -/
theorem not_simple_orderedLines (X : OrderedLines) : ¬ Simple X := fun h => by
  have hle : (⟨X.as.down - 1⟩ : ULift.{1} ℤ) ≤ X.as := sub_le_self X.as.down zero_le_one
  let Y : OrderedLines := ⟨⟨X.as.down - 1⟩⟩
  let f : Y ⟶ X := HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le hle 1)
  have : Mono f := ⟨fun g g' hgg' => HomSystem.hom_ext (by
    simpa [f] using congrArg Subtype.val hgg')⟩
  have : IsIso f := (Simple.mono_isIso_iff_nonzero f).2
    fun h0 => one_ne_zero (α := ℚ) (congrArg Subtype.val h0)
  have hinv : inv f = 0 :=
    HomSystem.eq_zero_of_not_le _ (not_le.2 (show X.as.down - 1 < X.as.down from sub_one_lt _))
  have hid : (𝟙 Y : Y ⟶ Y) = 0 := by rw [← IsIso.hom_inv_id f, hinv, Limits.comp_zero]
  exact one_ne_zero (α := ℚ) (congrArg Subtype.val hid)

/-- The lines of the ordered integers are not semisimple. -/
theorem not_isSemisimple_orderedLines : ¬ IsSemisimple OrderedLines := fun h =>
  one_ne_zero (α := ℚ) (congrArg Subtype.val ((Limits.IsZero.iff_id_eq_zero _).1
    ((h.isSemisimpleObject (𝟙_ OrderedLines)).isZero_of_forall_not_simple
      not_simple_orderedLines)))

/-- The identity is a twist of the lines of the ordered integers. -/
theorem isTwist_orderedLines : IsTwist (Iso.refl (𝟭 OrderedLines)) := fun X Y =>
  HomSystem.hom_ext (by simp)

/-- The bicharacter of the trivial group. -/
def unitBicharacter : Bicharacter PUnit.{2} ℚ where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

/-- The line of the trivial group. -/
abbrev UnitLine : Type 1 :=
  Pointed unitBicharacter

/-- The identity is a twist of the line of the trivial group. -/
theorem isTwist_unitLine : IsTwist (Iso.refl (𝟭 UnitLine)) := fun X Y => Pointed.hom_ext (by
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_tensorHom_id, Category.comp_id]
  rw [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_braiding_hom,
    Pointed.scalar_id]
  simp [unitBicharacter])

end DefectTQFT.RTDefect

end
