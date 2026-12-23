/-
The legs of the coend on a pair of ends in either direction.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.States
import Canon.Lyubashenko.Proofs.Contraction.ReversalLines

/-!
# Legs on pairs of ends

A pair of neighbouring ends of one colour and opposite directions goes to the coend by the leg of
the object of its left end, the right end read through the double dual where it points up.
Morphisms that turn at a maximum turn at these legs.

## Main definitions

* `Kirby.KL.backHom`: the right end of a pair as the dual of the left one.
* `Kirby.KL.pairLeg`: the leg on a pair of ends.

## Main results

* `Kirby.KL.same_leg`: morphisms that turn at a maximum turn at the legs.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The object of the other end of an arc as the dual of that of the first end. -/
def backHom : ∀ a : TangleEnd C, endObject id a.flip ⟶ ((endObject id a : C)ᘁ : C)
  | (X, true) => 𝟙 (Xᘁ : C)
  | (X, false) => (doubleDualBackIso X).inv

/-- A maximum is the second evaluation of the object of its left end. -/
theorem capMap_back : ∀ a : TangleEnd C,
    capMap id a = endObject id a ◁ backHom a ≫ leftEvaluation (endObject id a)
  | (X, true) => by
    show leftEvaluation X = X ◁ 𝟙 (Xᘁ : C) ≫ leftEvaluation X
    rw [whiskerLeft_id, Category.id_comp]
  | (X, false) => by
    show ExactPairing.evaluation X (Xᘁ : C) =
      (Xᘁ : C) ◁ (doubleDualBackIso X).inv ≫ leftEvaluation (Xᘁ : C)
    rw [← doubleDualBackIso_leftEvaluation, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]

/-- The second evaluation tests morphisms into the dual. -/
theorem leftEvaluation_whisker_cancel {A W : C} {f g : W ⟶ (Aᘁ : C)}
    (e : A ◁ f ≫ leftEvaluation A = A ◁ g ≫ leftEvaluation A) : f = g := by
  let : ExactPairing (Aᘁ : C) A := leftExactPairing A
  have e' : ∀ k : W ⟶ (Aᘁ : C), (tensorLeftHomEquiv W (Aᘁ : C) A (𝟙_ C)).symm
      (k ≫ (ρ_ (Aᘁ : C)).inv) = A ◁ k ≫ leftEvaluation A := fun k => by
    rw [← leftExactPairing_evaluation, tensorLeftHomEquiv]
    simp only [Equiv.coe_fn_symm_mk]
    monoidal
  rw [← cancel_mono (ρ_ (Aᘁ : C)).inv, ← Equiv.apply_eq_iff_eq
    (tensorLeftHomEquiv W (Aᘁ : C) A (𝟙_ C)).symm, e' f, e' g, e]

/-- The leg on a pair of ends with the given left end. -/
def pairLeg {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (a : TangleEnd C) :
    Box C [a, a.flip] [(F, true)] :=
  endObject id a ◁ (backHom a ▷ 𝟙_ C) ≫
    (show lineObj [(endObject id a, true), (endObject id a, false)] ⟶ lineObj [(F, true)] from
      legBox j true (endObject id a))

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

theorem pairLeg_up (X : C) : pairLeg j (X, true) = legBox j true X := by
  show X ◁ (𝟙 (Xᘁ : C) ▷ 𝟙_ C) ≫ legBox j true X = _
  rw [id_whiskerRight, whiskerLeft_id]
  exact Category.id_comp _

theorem pairLeg_eq (a : TangleEnd C) :
    pairLeg j a = endObject id a ◁ ((ρ_ (endObject id a.flip)).hom ≫ backHom a) ≫
      (twist (endObject id a)).hom ▷ ((endObject id a : C)ᘁ : C) ≫
        (β_ (endObject id a) ((endObject id a : C)ᘁ : C)).hom ≫ j (endObject id a) ≫ (ρ_ F).inv :=
            by
  change endObject id a ◁ (backHom a ▷ 𝟙_ C) ≫
      (endObject id a ◁ (ρ_ ((endObject id a : C)ᘁ : C)).hom ≫
        (twist (endObject id a)).hom ▷ ((endObject id a : C)ᘁ : C) ≫
        (β_ (endObject id a) ((endObject id a : C)ᘁ : C)).hom) ≫
          j (endObject id a) ≫ (ρ_ F).inv = _
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, rightUnitor_naturality]

/-- Morphisms that turn at a maximum turn at the legs. -/
theorem same_leg (hj : IsRightDualCoend F j) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) (f' : endObject id b.flip ⟶ endObject id a.flip)
    (hc : Same [arrowS [] [b.flip] f, ⟨[], .cap b, []⟩] [arrowS [a] [] f', ⟨[], .cap a, []⟩]) :
    Same [arrowS [] [b.flip] f, ⟨[], .coupon (pairLeg j b), []⟩]
      [arrowS [a] [] f', ⟨[], .coupon (pairLeg j a), []⟩] := by
  -- the equation of the maxima
  have e : f ▷ endObject id b.flip ≫ capMap id b = endObject id a ◁ f' ≫ capMap id a := by
    obtain ⟨s, t, p, p', he⟩ := hc
    obtain rfl : [a, b.flip] = s := p.1
    obtain rfl : ([] : List (TangleEnd C)) = t := p.2.2
    change 𝟙 (endsObject id [a, b.flip]) ≫ Slice.eval id boxMap (arrowS [] [b.flip] f) ≫
        𝟙 (endsObject id [b, b.flip]) ≫ Slice.eval id boxMap ⟨[], .cap b, []⟩ ≫
        𝟙 (endsObject id []) =
      𝟙 (endsObject id [a, b.flip]) ≫ Slice.eval id boxMap (arrowS [a] [] f') ≫
        𝟙 (endsObject id [a, a.flip]) ≫ Slice.eval id boxMap ⟨[], .cap a, []⟩ ≫
        𝟙 (endsObject id []) at he
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv] at he
    refine Eq.trans ?_ ((congrArg (fun z => endObject id a ◁ (ρ_ (endObject id b.flip)).inv ≫ z)
      he).trans ?_)
    all_goals monoidal
  -- the morphisms on the two objects are mates
  have em : backHom b ≫ (fᘁ) = f' ≫ backHom a := by
    refine leftEvaluation_whisker_cancel ?_
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, ← capMap_back, ← e,
      capMap_back, ← whisker_exchange_assoc, leftEvaluation_naturality]
  refine ⟨[a, b.flip], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [a, b.flip]) ≫ Slice.eval id boxMap (arrowS [] [b.flip] f) ≫
      𝟙 (endsObject id [b, b.flip]) ≫ Slice.eval id boxMap ⟨[], .coupon (pairLeg j b), []⟩ ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [a, b.flip]) ≫ Slice.eval id boxMap (arrowS [a] [] f') ≫
      𝟙 (endsObject id [a, a.flip]) ≫ Slice.eval id boxMap ⟨[], .coupon (pairLeg j a), []⟩ ≫
      𝟙 (endsObject id [(F, true)])
  simp only [arrowS, arrow, boxMap, pairLeg_eq, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ endObject id b.flip ≫ endObject id b ◁ backHom b ≫
          (twist (endObject id b)).hom ▷ _ ≫ (β_ (endObject id b) _).hom ≫ j (endObject id b) ≫
          (ρ_ F).inv) := by monoidal
    _ = 𝟙 _ ⊗≫ (endObject id a ◁ f' ≫ endObject id a ◁ backHom a ≫
          (twist (endObject id a)).hom ▷ _ ≫ (β_ (endObject id a) _).hom ≫ j (endObject id a) ≫
          (ρ_ F).inv) := by
      refine congrArg (fun z => 𝟙 _ ⊗≫ z) ?_
      rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, twist_naturality,
        comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
        ← reassoc_of% (hj.dinatural f), ← BraidedCategory.braiding_naturality_right_assoc,
        ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, em, whiskerLeft_comp_assoc]
    _ = _ := by monoidal

end Kirby.KL
