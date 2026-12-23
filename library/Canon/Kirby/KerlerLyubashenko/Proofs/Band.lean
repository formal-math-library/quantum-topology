/-
A strand of either direction beside an upward strand as one upward strand.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.BundleTransport
import Canon.Lyubashenko.Proofs.Contraction.Merge
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect

/-!
# The bundle of a band

The object of an end is the colour of an upward strand.  The opposite end is the dual of it, so an
end and an upward strand beside it merge to one upward strand, with their nested minima and
maxima.

## Main definitions

* `Kirby.KL.flipDualIso`: the opposite end as the dual.
* `Kirby.KL.bandBundle`: an end and an upward strand as one strand.

## Main results

* `Kirby.KL.evalEq_band_cup`, `Kirby.KL.evalEq_band_cap`: merged nested minima and maxima.
* `Kirby.KL.evalEq_band_deco`: the coupons of a band are a turn and the merging.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The object of the opposite end is the dual of the object of an end. -/
def flipDualIso : ∀ c : TangleEnd C,
    endObject id c.flip ≅ endObject id (endObject id c, false)
  | (_, true) => Iso.refl _
  | (A, false) => (doubleDualBackIso A).symm

/-- A minimum, turned to the upward end of the same object. -/
theorem cupMap_flipDualIso : ∀ c : TangleEnd C,
    cupMap id c ≫ endObject id c ◁ (flipDualIso c).hom = cupMap id (endObject id c, true)
  | (A, true) => (congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)
  | (A, false) => by
    change leftCoevaluation A ≫ (Aᘁ : C) ◁ (doubleDualBackIso A).inv = η_ (Aᘁ : C) (Aᘁ : C)ᘁ
    rw [← coevaluation_doubleDualBackIso, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]

/-- A maximum, turned to the upward end of the same object. -/
theorem capMap_flipDualIso : ∀ c : TangleEnd C,
    endObject id c ◁ (flipDualIso c).hom ≫ capMap id (endObject id c, true) = capMap id c
  | (A, true) => (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)
  | (A, false) => by
    change (Aᘁ : C) ◁ (doubleDualBackIso A).inv ≫ leftEvaluation (Aᘁ : C) = ε_ A Aᘁ
    rw [← doubleDualBackIso_leftEvaluation, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]

/-- An end and an upward strand as one upward strand, with the returns. -/
def bandBundle (c : TangleEnd C) (U : C) : Bundle C where
  col := endObject id c ⊗ U
  ends := [c, (U, true)]
  ends' := [(U, false), c.flip]
  merge := mergeUp (endObject id c) U
  merge' := (Uᘁ : C) ◁ (flipDualIso c).hom ▷ 𝟙_ C ≫ mergeDown (endObject id c) U
  length_eq := rfl

theorem dualEnds_band (c : TangleEnd C) (U : C) :
    (bandBundle c U).ends' = dualEnds (bandBundle c U).ends := rfl

/-- Merged nested minima of a band are one minimum. -/
theorem evalEq_band_cup (c : TangleEnd C) (U : C) :
    Same (cupsWord (bandBundle c U).ends ++
        [⟨[], .coupon (bandBundle c U).merge, (bandBundle c U).ends'⟩,
          ⟨[((bandBundle c U).col, true)], .coupon (bandBundle c U).merge', []⟩])
      [⟨[], .cup ((bandBundle c U).col, true), []⟩] := by
  obtain ⟨s, t, p, p', e⟩ := evalEq_merge_cup (endObject id c) U
  obtain rfl : s = [] := p'.1.symm
  obtain rfl : t = [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)] := p'.2.symm
  refine ⟨[], _, ⟨rfl, rfl, rfl, rfl, rfl⟩, p', Eq.trans ?_ e⟩
  change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup c, []⟩ ≫
      𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap ⟨[c], .cup (U, true), [c.flip]⟩ ≫
      𝟙 (endsObject id [c, (U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap ⟨[], .coupon (bandBundle c U).merge, [(U, false), c.flip]⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c ⊗ U, true)], .coupon (bandBundle c U).merge', []⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)]) =
    𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (endObject id c, true), []⟩ ≫
      𝟙 (endsObject id [(endObject id c, true), (endObject id c, false)]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c, true)], .cup (U, true), [(endObject id c, false)]⟩ ≫
      𝟙 (endsObject id [(endObject id c, true), (U, true), (U, false), (endObject id c, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (mergeUp (endObject id c) U),
        [(U, false), (endObject id c, false)]⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), (endObject id c, false)]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c ⊗ U, true)], .coupon (mergeDown (endObject id c) U), []⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)])
  have hc := cupMap_flipDualIso c
  simp only [bandBundle, mergeUp, mergeDown, boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [← hc]
  simp only [show cupMap (id : C → C) (U, true) = η_ U (Uᘁ : C) from rfl]
  dsimp [endObject, TangleEnd.flip]
  generalize cupMap id c = η₀
  generalize (flipDualIso c).hom = d at *
  dsimp [endObject, TangleEnd.flip] at η₀ d ⊢
  calc
    _ = 𝟙 _ ⊗≫ η₀ ⊗≫ signedObject (c.1, c.2) ◁ (η_ U (Uᘁ : C) ▷ signedObject (c.1, !c.2) ≫
          (U ⊗ (Uᘁ : C)) ◁ d) ⊗≫ (signedObject (c.1, c.2) ⊗ U) ◁
            (rightDualTensorIso (signedObject (c.1, c.2)) U).inv ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- Merged nested maxima of a band are one maximum. -/
theorem evalEq_band_cap (c : TangleEnd C) (U : C) :
    Same [⟨[], .coupon (bandBundle c U).merge, (bandBundle c U).ends'⟩,
        ⟨[((bandBundle c U).col, true)], .coupon (bandBundle c U).merge', []⟩,
        ⟨[], .cap ((bandBundle c U).col, true), []⟩]
      (capsWord (bandBundle c U).ends) := by
  obtain ⟨s, t, p, p', e⟩ := evalEq_merge_cap (endObject id c) U
  obtain rfl : s = [(endObject id c, true), (U, true), (U, false), (endObject id c, false)] :=
    p'.1.symm
  obtain rfl : t = [] := p'.2.2.symm
  refine ⟨[c, (U, true), (U, false), c.flip], [], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  let d : endsObject id [c, (U, true), (U, false), c.flip] ⟶
      endsObject id [(endObject id c, true), (U, true), (U, false), (endObject id c, false)] :=
    endObject id c ◁ U ◁ (Uᘁ : C) ◁ (flipDualIso c).hom ▷ 𝟙_ C
  trans d ≫ evalPath id boxMap
    (mergeW [] [] (endObject id c) U ++ [⟨[], .cap (endObject id c ⊗ U, true), []⟩]) p
  · change 𝟙 (endsObject id [c, (U, true), (U, false), c.flip]) ≫
        Slice.eval id boxMap ⟨[], .coupon (bandBundle c U).merge, [(U, false), c.flip]⟩ ≫
        𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), c.flip]) ≫
        Slice.eval id boxMap
          ⟨[(endObject id c ⊗ U, true)], .coupon (bandBundle c U).merge', []⟩ ≫
        𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (endObject id c ⊗ U, true), []⟩ ≫ 𝟙 (endsObject id []) =
      d ≫ 𝟙 (endsObject id [(endObject id c, true), (U, true), (U, false),
          (endObject id c, false)]) ≫
        Slice.eval id boxMap ⟨[], .coupon (mergeUp (endObject id c) U),
          [(U, false), (endObject id c, false)]⟩ ≫
        𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), (endObject id c, false)]) ≫
        Slice.eval id boxMap
          ⟨[(endObject id c ⊗ U, true)], .coupon (mergeDown (endObject id c) U), []⟩ ≫
        𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (endObject id c ⊗ U, true), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [d, bandBundle, mergeUp, mergeDown, boxMap, Slice.eval, padEnds, Generator.eval,
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [show ∀ X : C, capMap (id : C → C) (X, true) = leftEvaluation X from fun _ => rfl]
    dsimp [endObject, TangleEnd.flip]
    generalize leftEvaluation (signedObject (c.1, c.2) ⊗ U) = ε₀
    generalize (flipDualIso c).hom = d₀
    dsimp [endObject, TangleEnd.flip] at ε₀ d₀ ⊢
    calc
      _ = 𝟙 _ ⊗≫ (signedObject (c.1, c.2) ⊗ U) ◁ ((Uᘁ : C) ◁ d₀) ⊗≫
            (signedObject (c.1, c.2) ⊗ U) ◁
              (rightDualTensorIso (signedObject (c.1, c.2)) U).inv ⊗≫ ε₀ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  rw [e]
  change d ≫ 𝟙 (endsObject id [(endObject id c, true), (U, true), (U, false),
        (endObject id c, false)]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c, true)], .cap (U, true), [(endObject id c, false)]⟩ ≫
      𝟙 (endsObject id [(endObject id c, true), (endObject id c, false)]) ≫
      Slice.eval id boxMap ⟨[], .cap (endObject id c, true), []⟩ ≫ 𝟙 (endsObject id []) =
    𝟙 (endsObject id [c, (U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap ⟨[c], .cap (U, true), [c.flip]⟩ ≫
      𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap ⟨[], .cap c, []⟩ ≫ 𝟙 (endsObject id [])
  simp only [d, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [← capMap_flipDualIso c]
  simp only [show ∀ X : C, capMap (id : C → C) (X, true) = leftEvaluation X from fun _ => rfl]
  dsimp [endObject, TangleEnd.flip]
  generalize leftEvaluation (signedObject (c.1, c.2)) = ε₀
  generalize (flipDualIso c).hom = d₀
  dsimp [endObject, TangleEnd.flip] at ε₀ d₀ ⊢
  calc
    _ = 𝟙 _ ⊗≫ signedObject (c.1, c.2) ◁ ((U ⊗ (Uᘁ : C)) ◁ d₀ ≫
          leftEvaluation U ▷ (signedObject (c.1, c.2))ᘁ) ⊗≫ ε₀ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- A maximum is a turn and the maximum of the upward end. -/
theorem evalEq_flip_cap (c : TangleEnd C) :
    Same [arrowS [] [c.flip] (b := (endObject id c, true)) (Iso.refl (endObject id c)).hom,
        arrowS [(endObject id c, true)] [] (flipDualIso c).hom,
        ⟨[], .cap (endObject id c, true), []⟩]
      [⟨[], .cap c, []⟩] := by
  refine ⟨[c, c.flip], [], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap (arrowS [] [c.flip] (b := (endObject id c, true))
        (Iso.refl (endObject id c)).hom) ≫
      𝟙 (endsObject id [(endObject id c, true), c.flip]) ≫
      Slice.eval id boxMap (arrowS [(endObject id c, true)] [] (flipDualIso c).hom) ≫
      𝟙 (endsObject id [(endObject id c, true), (endObject id c, false)]) ≫
      Slice.eval id boxMap ⟨[], .cap (endObject id c, true), []⟩ ≫ 𝟙 (endsObject id []) =
    𝟙 (endsObject id [c, c.flip]) ≫ Slice.eval id boxMap ⟨[], .cap c, []⟩ ≫ 𝟙 (endsObject id [])
  simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Iso.refl_hom,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [← capMap_flipDualIso c]
  simp only [show ∀ X : C, capMap (id : C → C) (X, true) = leftEvaluation X from fun _ => rfl]
  dsimp [endObject, TangleEnd.flip]
  generalize leftEvaluation (signedObject (c.1, c.2)) = ε₀
  generalize (flipDualIso c).hom = d₀
  dsimp [endObject, TangleEnd.flip] at ε₀ d₀ ⊢
  monoidal

/-- The coupons of a band are a turn of the outer return and the merging. -/
theorem evalEq_band_deco (c : TangleEnd C) (U : C) :
    Same [⟨[], .coupon (bandBundle c U).merge, (bandBundle c U).ends'⟩,
        ⟨[((bandBundle c U).col, true)], .coupon (bandBundle c U).merge', []⟩]
      (arrowS [] [(U, true), (U, false), c.flip] (b := (endObject id c, true))
          (Iso.refl (endObject id c)).hom ::
        arrowS [(endObject id c, true), (U, true), (U, false)] [] (flipDualIso c).hom ::
          mergeW [] [] (endObject id c) U) := by
  refine ⟨[c, (U, true), (U, false), c.flip],
    [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)], ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [c, (U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap ⟨[], .coupon (bandBundle c U).merge, [(U, false), c.flip]⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c ⊗ U, true)], .coupon (bandBundle c U).merge', []⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)]) =
    𝟙 (endsObject id [c, (U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap (arrowS [] [(U, true), (U, false), c.flip] (b := (endObject id c, true))
        (Iso.refl (endObject id c)).hom) ≫
      𝟙 (endsObject id [(endObject id c, true), (U, true), (U, false), c.flip]) ≫
      Slice.eval id boxMap (arrowS [(endObject id c, true), (U, true), (U, false)] []
        (flipDualIso c).hom) ≫
      𝟙 (endsObject id [(endObject id c, true), (U, true), (U, false), (endObject id c, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (mergeUp (endObject id c) U),
        [(U, false), (endObject id c, false)]⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (U, false), (endObject id c, false)]) ≫
      Slice.eval id boxMap
        ⟨[(endObject id c ⊗ U, true)], .coupon (mergeDown (endObject id c) U), []⟩ ≫
      𝟙 (endsObject id [(endObject id c ⊗ U, true), (endObject id c ⊗ U, false)])
  simp only [bandBundle, mergeUp, mergeDown, arrowS, arrow, boxMap, Slice.eval, padEnds,
    Generator.eval, Iso.refl_hom,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  generalize (flipDualIso c).hom = d₀
  dsimp [endObject, TangleEnd.flip] at d₀ ⊢
  monoidal

end Kirby.KL
