/-
An end that points down as the upward end of the dual colour.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.States
import Canon.Lyubashenko.Proofs.Contraction.ReversalLines

/-!
# Ends of dual colours

The identity from a downward end of a colour to the upward end of the dual colour turns, with the
isomorphism from the double dual on the other end of the arc.

## Main results

* `Kirby.KL.turns_reverse`: the change of colour turns.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The change of colour of an arc to the dual one turns. -/
theorem turns_reverse (X : C) :
    Turns (a := (X, false)) (b := ((Xᘁ : C), true)) (𝟙 (Xᘁ : C)) (doubleDualBackIso X).hom := by
  constructor
  · refine ⟨[(X, false), ((Xᘁ : C), false)], [], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(X, false), ((Xᘁ : C), false)]) ≫
        Slice.eval id boxMap (arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) []
          [((Xᘁ : C), false)] (𝟙 (Xᘁ : C))) ≫
        𝟙 (endsObject id [((Xᘁ : C), true), ((Xᘁ : C), false)]) ≫
        Slice.eval id boxMap ⟨[], .cap ((Xᘁ : C), true), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [(X, false), ((Xᘁ : C), false)]) ≫
        Slice.eval id boxMap (arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) [(X, false)] []
          (doubleDualBackIso X).hom) ≫
        𝟙 (endsObject id [(X, false), (X, true)]) ≫
        Slice.eval id boxMap ⟨[], .cap (X, false), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, capMap, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ leftEvaluation (Xᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← doubleDualBackIso_leftEvaluation]; monoidal
  · refine ⟨[((Xᘁ : C), false), (X, false)], [], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [((Xᘁ : C), false), (X, false)]) ≫
        Slice.eval id boxMap (arrowS (a := (X, false)) (b := ((Xᘁ : C), true))
          [((Xᘁ : C), false)] [] (𝟙 (Xᘁ : C))) ≫
        𝟙 (endsObject id [((Xᘁ : C), false), ((Xᘁ : C), true)]) ≫
        Slice.eval id boxMap ⟨[], .cap ((Xᘁ : C), false), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [((Xᘁ : C), false), (X, false)]) ≫
        Slice.eval id boxMap (arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) [] [(X, false)]
          (doubleDualBackIso X).hom) ≫
        𝟙 (endsObject id [(X, true), (X, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (X, true), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, capMap, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← doubleDualBackIso_evaluation]; monoidal
  · refine ⟨[], [((Xᘁ : C), true), (X, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (X, false), []⟩ ≫
        𝟙 (endsObject id [(X, false), (X, true)]) ≫
        Slice.eval id boxMap (arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) [] [(X, true)]
          (𝟙 (Xᘁ : C))) ≫
        𝟙 (endsObject id [((Xᘁ : C), true), (X, true)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup ((Xᘁ : C), true), []⟩ ≫
        𝟙 (endsObject id [((Xᘁ : C), true), ((Xᘁ : C), false)]) ≫
        Slice.eval id boxMap (arrowS (a := ((Xᘁ : C), false)) (b := (X, true))
          [((Xᘁ : C), true)] [] (doubleDualBackIso X).hom) ≫
        𝟙 (endsObject id [((Xᘁ : C), true), (X, true)])
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, cupMap, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ leftCoevaluation X ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← coevaluation_doubleDualBackIso]; monoidal
  · refine ⟨[], [(X, true), ((Xᘁ : C), true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (X, true), []⟩ ≫
        𝟙 (endsObject id [(X, true), (X, false)]) ≫
        Slice.eval id boxMap (arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) [(X, true)] []
          (𝟙 (Xᘁ : C))) ≫
        𝟙 (endsObject id [(X, true), ((Xᘁ : C), true)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup ((Xᘁ : C), false), []⟩ ≫
        𝟙 (endsObject id [((Xᘁ : C), false), ((Xᘁ : C), true)]) ≫
        Slice.eval id boxMap (arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) []
          [((Xᘁ : C), true)] (doubleDualBackIso X).hom) ≫
        𝟙 (endsObject id [(X, true), ((Xᘁ : C), true)])
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, cupMap, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← leftCoevaluation_doubleDualBackIso]; monoidal

end Kirby.KL
