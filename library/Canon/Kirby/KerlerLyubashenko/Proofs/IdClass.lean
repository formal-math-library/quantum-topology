/-
The identity diagram of a pair on a state in which the pair is one arc.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Kirby.KerlerLyubashenko.Proofs.Cabling
import Canon.Kirby.KerlerLyubashenko.Proofs.Factor
import Canon.Kirby.KerlerLyubashenko.Proofs.RingMoves

/-!
# The identity diagrams fix the states of admissible tangles

When an element absorbs parallel strands, a dotted unknot around a strand and an arc closed by the
element turns that arc into the strand, so the identity diagram of a pair does not change a good
state in which the pair is one arc.

## Main results

* `Kirby.KL.eqv_run_idDiagramOne`: the identity diagram of a pair.
* `Kirby.KL.mate_run_idDiagram`, `Kirby.KL.eqv_run_idDiagram`: the identity diagrams.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

-- the dual of the unit is the chosen one
attribute [local instance 10000] unitChosenDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

section Local

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem endObject_up (X : C) : endObject id ((X, true) : TangleEnd C) = X := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem endObject_down (X : C) : endObject id ((X, false) : TangleEnd C) = (Xᘁ : C) := rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
theorem flip_up (X : C) : TangleEnd.flip ((X, true) : TangleEnd C) = (X, false) := rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
theorem flip_down (X : C) : TangleEnd.flip ((X, false) : TangleEnd C) = (X, true) := rfl

variable {F : C}

/-- Two parallel strands around a coend strand as one coend strand. -/
def absorbBox {B : C} (ΦB : B ⊗ (F ⊗ (Bᘁ : C)) ⟶ F) :
    Box C [(B, true), (F, true), (B, false)] [(F, true)] :=
  B ◁ (F ◁ (ρ_ (Bᘁ : C)).hom) ≫ ΦB ≫ (ρ_ F).inv

/-- An end and its turned partner around a coend strand as one coend strand. -/
def joinBox {c : TangleEnd C}
    (ΦE : endObject id c ⊗ (F ⊗ endObject id c.flip) ⟶ F) :
    Box C [c, (F, true), (endObject id c.flip, true)] [(F, true)] :=
  endObject id c ◁ (F ◁ (ρ_ (endObject id c.flip)).hom) ≫ ΦE ≫ (ρ_ F).inv

/-- The endomorphism `f` of the coend strand and then the joining with the end `c`. -/
def tailW {c : TangleEnd C} (f : F ⟶ F)
    (ΦE : endObject id c ⊗ (F ⊗ endObject id c.flip) ⟶ F) : List (Sl C) :=
  [arrowS [c] [(endObject id c.flip, true)] (a := (F, true)) (b := (F, true)) f,
    ⟨[], .coupon (joinBox ΦE), []⟩]

/-- The word by which a closed arc beside an end becomes a coend strand. -/
def liftW {c : TangleEnd C} (ΦB : endObject id c.flip ⊗ (F ⊗ ((endObject id c.flip)ᘁ : C)) ⟶ F)
    (f : F ⟶ F) (ΦE : endObject id c ⊗ (F ⊗ endObject id c.flip) ⟶ F) : List (Sl C) :=
  [arrowS [c] [(F, true)] (a := c.flip) (b := (endObject id c.flip, true))
      (𝟙 (endObject id c.flip)),
    ⟨[c, (endObject id c.flip, true), (F, true)], .cup (endObject id c.flip, false), []⟩,
    ⟨[c], .coupon (absorbBox ΦB), [(endObject id c.flip, true)]⟩] ++ tailW f ΦE

/-- The leg of a pair whose left end points up, read through the upward leg. -/
def legUp (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (X : C) : Box C [(X, true), (X, false)] [(F, true)] :=
  X ◁ (ρ_ (Xᘁ : C)).hom ≫ upLeg j X ≫ (ρ_ F).inv

theorem legS_up (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (l r : List (TangleEnd C)) (X : C) :
    legS j l r true X = ⟨l, .coupon (legUp j X), r⟩ := by
  refine congrArg (fun b : Box C [(X, true), (X, false)] [(F, true)] =>
    (⟨l, .coupon b, r⟩ : Sl C)) ?_
  change (X ◁ (ρ_ (Xᘁ : C)).hom ≫ (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ j X ≫
    (ρ_ F).inv = X ◁ (ρ_ (Xᘁ : C)).hom ≫ upLeg j X ≫ (ρ_ F).inv
  simp only [upLeg, Category.assoc]

variable {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (hj : IsRightDualCoend F j) {c : TangleEnd C}
  {h : 𝟭 C ⟶ 𝟭 C} {f : F ⟶ F} (hf : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X = j X ≫ f)
  {ΦB : endObject id c.flip ⊗ (F ⊗ ((endObject id c.flip)ᘁ : C)) ⟶ F}
  (hB : ∀ X : C, endObject id c.flip ◁ (upLeg j X ▷ ((endObject id c.flip)ᘁ : C)) ≫ ΦB =
    𝟙 _ ⊗≫ (endObject id c.flip ⊗ X) ◁ ((Xᘁ : C) ◁ 𝟙 ((endObject id c.flip)ᘁ : C) ≫
      (rightDualTensorIso (endObject id c.flip) X).inv) ≫ upLeg j (endObject id c.flip ⊗ X))
  {ΦE : endObject id c ⊗ (F ⊗ endObject id c.flip) ⟶ F}
  (hE : ∀ X : C, endObject id c ◁ (upLeg j X ▷ endObject id c.flip) ≫ ΦE =
    𝟙 _ ⊗≫ (endObject id c ⊗ X) ◁ ((Xᘁ : C) ◁ backHom c ≫
      (rightDualTensorIso (endObject id c) X).inv) ≫ upLeg j (endObject id c ⊗ X))

include hj hf hB hE in
/-- The family to be closed factors through the word. -/
theorem same_lift (U : C) :
    Same (legS j [c, c.flip] [] true U :: liftW ΦB f ΦE)
      [⟨[c], .coupon (show Box C [c.flip, (U, true)] [c.flip, (U, true)] from h.app _),
          [(U, false)]⟩,
        ⟨[], .cap c, [(U, true), (U, false)]⟩, legS j [] [] true U] := by
  have key := cable_ring hj (capMap_back c).symm (h := fun X => h.app X)
    (fun g => h.naturality g) hf hB hE U
  have hh : (show Box C [c.flip, (U, true)] [c.flip, (U, true)] from h.app _) =
      (endObject id c.flip ◁ (ρ_ U).hom ≫ h.app (endObject id c.flip ⊗ U) ≫
        endObject id c.flip ◁ (ρ_ U).inv : Box C [c.flip, (U, true)] [c.flip, (U, true)]) := by
    have k : ∀ {X Y : C} (e : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y),
        e.hom ≫ b = a ≫ e.hom → a = e.hom ≫ b ≫ e.inv := fun e a b hab => by
      rw [← Category.assoc, hab, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact k (whiskerLeftIso (endObject id c.flip) (ρ_ U)) _ _ (h.naturality _)
  rw [legS_up, legS_up]
  refine ⟨[c, c.flip, (U, true), (U, false)], [(F, true)],
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [hh]
  change 𝟙 (endsObject id [c, c.flip, (U, true), (U, false)]) ≫
      Slice.eval id boxMap ⟨[c, c.flip], .coupon (legUp j U), []⟩ ≫
      𝟙 (endsObject id [c, c.flip, (F, true)]) ≫
      Slice.eval id boxMap (arrowS [c] [(F, true)] (a := c.flip) (b := (endObject id c.flip, true))
          (𝟙 (endObject id c.flip))) ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (F, true)]) ≫
      Slice.eval id boxMap ⟨[c, (endObject id c.flip, true), (F, true)],
          .cup (endObject id c.flip, false), []⟩ ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (F, true),
          (endObject id c.flip, false), (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[c], .coupon (absorbBox ΦB), [(endObject id c.flip, true)]⟩ ≫
      𝟙 (endsObject id [c, (F, true), (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap (arrowS [c] [(endObject id c.flip, true)]
        (a := (F, true)) (b := (F, true)) f) ≫
      𝟙 (endsObject id [c, (F, true), (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (joinBox ΦE), []⟩ ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [c, c.flip, (U, true), (U, false)]) ≫
      Slice.eval id boxMap ⟨[c], .coupon (endObject id c.flip ◁ (ρ_ U).hom ≫
        h.app (endObject id c.flip ⊗ U) ≫ endObject id c.flip ◁ (ρ_ U).inv :
          Box C [c.flip, (U, true)] [c.flip, (U, true)]), [(U, false)]⟩ ≫
      𝟙 (endsObject id [c, c.flip, (U, true), (U, false)]) ≫
      Slice.eval id boxMap ⟨[], .cap c, [(U, true), (U, false)]⟩ ≫
      𝟙 (endsObject id [(U, true), (U, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (legUp j U), []⟩ ≫
      𝟙 (endsObject id [(F, true)])
  simp only [legUp,
    arrowS, arrow, boxMap, absorbBox, joinBox, Slice.eval, padEnds, Generator.eval, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    List.cons_append, List.nil_append, Category.id_comp, Category.comp_id]
  dsimp only [endObject_up, endObject_down, flip_up, flip_down, id_eq]
  calc
    _ = 𝟙 _ ⊗≫ (endObject id c ◁ endObject id c.flip ◁ upLeg j U ⊗≫
          endObject id c ◁ endObject id c.flip ◁ F ◁ leftCoevaluation (endObject id c.flip) ⊗≫
          endObject id c ◁ (ΦB ≫ f) ▷ endObject id c.flip ⊗≫ ΦE) ⊗≫ (ρ_ F).inv := by
      dsimp [upLeg]; monoidal
    _ = _ := by
      rw [key]; dsimp [upLeg]; monoidal

omit hj in
include hB in
/-- Merging two parallel strands around a closed arc. -/
theorem same_absorb (U : C) :
    Same [legS j [(endObject id c.flip, true)] [(endObject id c.flip, false)] true U,
        ⟨[], .coupon (absorbBox ΦB), []⟩]
      (mergeW [] [] (endObject id c.flip) U ++ [legS j [] [] true (endObject id c.flip ⊗ U)]) := by
  rw [legS_up, legS_up]
  generalize hX : endObject id c.flip = B at ΦB hB ⊢
  refine ⟨[(B, true), (U, true), (U, false), (B, false)], [(F, true)], ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [(B, true), (U, true), (U, false), (B, false)]) ≫
      Slice.eval id boxMap ⟨[(B, true)], .coupon (legUp j U), [(B, false)]⟩ ≫
      𝟙 (endsObject id [(B, true), (F, true), (B, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (absorbBox ΦB), []⟩ ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [(B, true), (U, true), (U, false), (B, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (mergeUp B U), [(U, false), (B, false)]⟩ ≫
      𝟙 (endsObject id [(B ⊗ U, true), (U, false), (B, false)]) ≫
      Slice.eval id boxMap ⟨[(B ⊗ U, true)], .coupon (mergeDown B U), []⟩ ≫
      𝟙 (endsObject id [(B ⊗ U, true), (B ⊗ U, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (legUp j (B ⊗ U)), []⟩ ≫
      𝟙 (endsObject id [(F, true)])
  simp only [legUp, mergeUp, mergeDown, boxMap, absorbBox, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, List.cons_append,
    List.nil_append, Category.id_comp, Category.comp_id]
  dsimp only [endObject_up, endObject_down, id_eq]
  calc
    _ = 𝟙 _ ⊗≫ (B ◁ (upLeg j U ▷ (Bᘁ : C)) ≫ ΦB) ⊗≫ (ρ_ F).inv := by
      dsimp [upLeg]; monoidal
    _ = _ := by
      rw [hB]; dsimp [upLeg]; monoidal

variable {α : 𝟙_ C ⟶ F}

omit hj hB hE in
/-- The element put in passes the turning and the minimum. -/
theorem same_point_turn :
    Same [pointS [c, c.flip] [] α,
        arrowS [c] [(F, true)] (a := c.flip) (b := (endObject id c.flip, true))
          (𝟙 (endObject id c.flip)),
        ⟨[c, (endObject id c.flip, true), (F, true)], .cup (endObject id c.flip, false), []⟩]
      [arrowS [c] [] (a := c.flip) (b := (endObject id c.flip, true)) (𝟙 (endObject id c.flip)),
        ⟨[c, (endObject id c.flip, true)], .cup (endObject id c.flip, false), []⟩,
        pointS [c, (endObject id c.flip, true)]
          [(endObject id c.flip, false), (endObject id c.flip, true)] α] := by
  refine ⟨[c, c.flip], [c, (endObject id c.flip, true), (F, true), (endObject id c.flip, false),
    (endObject id c.flip, true)], ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap (pointS [c, c.flip] [] α) ≫
      𝟙 (endsObject id [c, c.flip, (F, true)]) ≫
      Slice.eval id boxMap (arrowS [c] [(F, true)] (a := c.flip)
        (b := (endObject id c.flip, true)) (𝟙 (endObject id c.flip))) ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (F, true)]) ≫
      Slice.eval id boxMap ⟨[c, (endObject id c.flip, true), (F, true)],
        .cup (endObject id c.flip, false), []⟩ ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (F, true), (endObject id c.flip, false),
        (endObject id c.flip, true)]) =
    𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap (arrowS [c] [] (a := c.flip) (b := (endObject id c.flip, true))
        (𝟙 (endObject id c.flip))) ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[c, (endObject id c.flip, true)],
        .cup (endObject id c.flip, false), []⟩ ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (endObject id c.flip, false),
        (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap (pointS [c, (endObject id c.flip, true)]
        [(endObject id c.flip, false), (endObject id c.flip, true)] α) ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (F, true), (endObject id c.flip, false),
        (endObject id c.flip, true)])
  simp only [pointS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, List.cons_append,
    List.nil_append, Category.id_comp, Category.comp_id]
  dsimp only [endObject_up, endObject_down, flip_down, id_eq]
  calc
    _ = 𝟙 _ ⊗≫ endObject id c ◁ endObject id c.flip ◁
          (α ▷ 𝟙_ C ≫ F ◁ leftCoevaluation (endObject id c.flip)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

include hj hE in
/-- Behind the maximum the element put in gives the leg of the turned arc. -/
theorem same_final (hα : α ≫ f =
      η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C)) :
    Same ([arrowS [c] [] (a := c.flip) (b := (endObject id c.flip, true))
          (𝟙 (endObject id c.flip)),
        ⟨[c, (endObject id c.flip, true)], .cup (endObject id c.flip, false), []⟩,
        ⟨[c], .cap (endObject id c.flip, true), [(endObject id c.flip, true)]⟩,
        pointS [c] [(endObject id c.flip, true)] α] ++ tailW f ΦE)
      [⟨[], .coupon (pairLeg j c), []⟩] := by
  have key := cable_unit hj hE
  rw [← hα] at key
  refine ⟨[c, c.flip], [(F, true)], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap (arrowS [c] [] (a := c.flip) (b := (endObject id c.flip, true))
        (𝟙 (endObject id c.flip))) ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[c, (endObject id c.flip, true)],
        .cup (endObject id c.flip, false), []⟩ ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true), (endObject id c.flip, false),
        (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[c], .cap (endObject id c.flip, true),
        [(endObject id c.flip, true)]⟩ ≫
      𝟙 (endsObject id [c, (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap (pointS [c] [(endObject id c.flip, true)] α) ≫
      𝟙 (endsObject id [c, (F, true), (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap (arrowS [c] [(endObject id c.flip, true)] (a := (F, true))
        (b := (F, true)) f) ≫
      𝟙 (endsObject id [c, (F, true), (endObject id c.flip, true)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (joinBox ΦE), []⟩ ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [c, c.flip]) ≫
      Slice.eval id boxMap ⟨[], .coupon (pairLeg j c), []⟩ ≫
      𝟙 (endsObject id [(F, true)])
  simp only [pairLeg_eq, pointS, arrowS, arrow, boxMap, joinBox, Slice.eval, padEnds,
    Generator.eval,
    cupMap, capMap, Generator.src, Generator.tgt, Slice.tgt, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, List.cons_append,
    List.nil_append, Category.id_comp, Category.comp_id]
  dsimp only [endObject_up, endObject_down, flip_up, flip_down, id_eq]
  have hz : endObject id c.flip ◁ leftCoevaluation (endObject id c.flip) ⊗≫
      leftEvaluation (endObject id c.flip) ▷ endObject id c.flip = ⊗𝟙.hom := by
    have := @ExactPairing.coevaluation_evaluation'' _ _ _ ((endObject id c.flip)ᘁ : C)
      (endObject id c.flip) (leftExactPairing (endObject id c.flip))
    rwa [leftExactPairing_coevaluation] at this
  calc
    _ = 𝟙 _ ⊗≫ endObject id c ◁ (endObject id c.flip ◁ leftCoevaluation (endObject id c.flip) ⊗≫
          leftEvaluation (endObject id c.flip) ▷ endObject id c.flip) ⊗≫
          (𝟙 (endObject id c ⊗ endObject id c.flip) ⊗≫
            endObject id c ◁ (α ≫ f) ▷ endObject id c.flip ⊗≫ ΦE) ⊗≫ (ρ_ F).inv := by
      monoidal
    _ = _ := by
      rw [hz, key]; dsimp [upLeg]; monoidal

end Local

variable [HasZeroMorphisms C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {h : 𝟭 C ⟶ 𝟭 C}

theorem ops_idDiagramOne (o : ℕ) :
    ops idDiagramOne o = [.cup (o + 2), .ring (o + 1) 2, .cap o] := rfl

/-- The identity diagram of a pair makes the pair one arc. -/
theorem cupM_capM_self (o : ℕ) (m : ℕ → ℕ) :
    cupM (o + 2) (capM o m) o = o + 1 ∧ cupM (o + 2) (capM o m) (o + 1) = o := by
  constructor
  · simp [cupM, capM, ins2, del2]
  · simp [cupM, capM, ins2, del2]
    split_ifs <;> omega

/-- The identity diagram of a pair keeps the arcs beside the pair. -/
theorem cupM_capM_beside {o x : ℕ} {m : ℕ → ℕ} (h₀ : x ≠ o) (h₁ : x ≠ o + 1) (h₂ : m x ≠ o)
    (h₃ : m x ≠ o + 1) : cupM (o + 2) (capM o m) x = m x := by
  have e : capM o m (ins2 (o + 2) x) = ins2 o (m x) := by
    have : ins2 (o + 2) x ≠ o ∧ ins2 (o + 2) x ≠ o + 1 ∧ del2 o (ins2 (o + 2) x) = x := by
      unfold ins2 del2; split_ifs <;> omega
    simp [capM, this.1, this.2.1, this.2.2]
  rw [cupM, e]
  generalize m x = a at *
  unfold ins2 del2; split_ifs <;> omega

/-- The identity diagram of a pair keeps a pairing in which the pair is one arc. -/
theorem cupM_capM_of_eq {n o x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (ho : o + 1 < n)
    (h₀ : m o = o + 1) (hx : x < n) : cupM (o + 2) (capM o m) x = m x := by
  have h₁ : m (o + 1) = o := by rw [← h₀, hm.inv o (by omega)]
  by_cases hxo : x = o
  · rw [hxo, h₀, (cupM_capM_self o m).1]
  by_cases hxo' : x = o + 1
  · rw [hxo', h₁, (cupM_capM_self o m).2]
  have := hm.inv x hx
  refine cupM_capM_beside hxo hxo' ?_ ?_ <;> intro e <;> rw [e] at this <;> omega

/-- Below the identity diagrams of pairs each pair is one arc, and arcs beside them stay. -/
theorem mate_run_idDiagram : ∀ (g : ℕ) {s : St C}, Pairing s.n s.m → 2 * g ≤ s.n →
    (∀ i < g, (run j α h (ops (idDiagram g) 0) s).m (2 * i) = 2 * i + 1 ∧
      (run j α h (ops (idDiagram g) 0) s).m (2 * i + 1) = 2 * i) ∧
    ∀ x < s.n, 2 * g ≤ x → 2 * g ≤ s.m x →
      (run j α h (ops (idDiagram g) 0) s).m x = s.m x
  | 0, _, _, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ => rfl⟩
  | g + 1, s, hp, hg => by
    let t := run j α h (ops idDiagramOne (0 + 2 * g)) s
    have hrun : run j α h (ops (idDiagram (g + 1)) 0) s =
        run j α h (ops (idDiagram g) 0) t := append_run j α h _ _ s
    have htn : t.n = s.n := show s.n + 2 - 2 = s.n by omega
    have ht : Pairing t.n t.m :=
      (hp.capM (i := 0 + 2 * g) (by omega)).cupM (i := 0 + 2 * g + 2) (by omega)
    obtain ⟨ih₁, ih₂⟩ := mate_run_idDiagram g ht (by omega)
    rw [hrun]
    refine ⟨fun i hi => ?_, fun x hx hx₁ hx₂ => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · exact ih₁ i hi'
      obtain ⟨e₁, e₂⟩ := cupM_capM_self (0 + 2 * i) s.m
      rw [Nat.zero_add] at e₁ e₂
      have e₁' : t.m (2 * i) = 2 * i + 1 := by simpa [t, ops_idDiagramOne, run, step] using e₁
      have e₂' : t.m (2 * i + 1) = 2 * i := by simpa [t, ops_idDiagramOne, run, step] using e₂
      exact ⟨(ih₂ _ (by omega) le_rfl (by omega)).trans e₁',
        (ih₂ _ (by omega) (by omega) (by omega)).trans e₂'⟩
    · have e : t.m x = s.m x := by
        show cupM (0 + 2 * g + 2) (capM (0 + 2 * g) s.m) x = s.m x
        exact cupM_capM_beside (by omega) (by omega) (by omega) (by omega)
      exact (ih₂ x (by omega) (by omega) (by omega)).trans e

/-- A good state in the colour of an arc between neighbours is the leg on its ends. -/
theorem Good.val_eq_pairLeg (hj : IsRightDualCoend F j) {s : St C} (hs : Good s)
    {l r : List (TangleEnd C)}
    {c : TangleEnd C} (hn : l.length + 1 < s.n) (hm : s.m l.length = l.length + 1)
    (hL : Fit s.n s.m (l ++ c :: c.flip :: r)) {H : Val C} (hH : IsLift j l r true s.val H) :
    s.val (l ++ c :: c.flip :: r) =
      pullW [⟨l, .coupon (pairLeg j c), r⟩] H (l ++ c :: c.flip :: r) := by
  obtain ⟨X, _ | _⟩ := c
  swap
  · rw [pairLeg_up]
    exact (hH X).symm
  have hins : ∀ (a b : TangleEnd C) (z : ℕ), z ≠ l.length → z ≠ l.length + 1 →
      (l ++ a :: b :: r)[z]? = (l ++ r)[del2 l.length z]? := fun a b z hz hz' => by
    conv_lhs => rw [← insert2_append, ← ins2_del2' hz hz']
    rw [getElem?_insert2 (by simp)]
  let M := l ++ (X, false) :: ((Xᘁ : C), false) :: r
  have hfx : FitExcept s.n s.m l.length M := by
    refine ⟨by have := hL.1; simpa [M] using this, fun y hy h₀ h₁ => ?_⟩
    rw [hm] at h₁
    have hmy : s.m y ≠ l.length ∧ s.m y ≠ l.length + 1 := by
      have := hs.pairing.inv y hy
      have := hs.pairing.inv l.length (by omega)
      constructor <;> intro e <;> simp_all
    have e := hL.2 y hy
    rw [hins _ _ _ hmy.1 hmy.2, hins _ _ _ h₀ h₁] at e ⊢
    exact e
  have e := hs.dinat _ _ (turns_reverse X) l.length (by omega) M hfx (by simp [M])
    (by rw [hm]; simp [M, TangleEnd.flip])
  have e₁ := arrV_append (a := (X, false)) (b := ((Xᘁ : C), true)) (𝟙 (Xᘁ : C)) s.val l
    (((Xᘁ : C), false) :: r)
  have e₂ := arrV_append (a := ((Xᘁ : C), false)) (b := (X, true)) (doubleDualBackIso X).hom
    s.val (l ++ [(X, false)]) r
  rw [hm] at e
  rw [show (l ++ [(X, false)]).length = l.length + 1 by simp] at e₂
  have e' : pullW [arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) (l ++ [(X, false)]) r
      (doubleDualBackIso X).hom] s.val M =
      pullW [arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) l (((Xᘁ : C), false) :: r)
        (𝟙 (Xᘁ : C))] s.val M :=
    (eq_of_line_eq (by simp [M]) e₂).symm.trans (e.symm.trans e₁)
  -- the family on the turned line
  have e₃ : pullW [arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) l (((Xᘁ : C), false) :: r)
        (𝟙 (Xᘁ : C))] s.val M =
      pullW [arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) (l ++ [(X, false)]) r
          (doubleDualBackIso X).hom, ⟨l, .coupon (pairLeg j (X, false)), r⟩] H M := by
    have p : IsPath M [arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) l (((Xᘁ : C), false) :: r)
        (𝟙 (Xᘁ : C))] (l ++ (pairLine true (Xᘁ : C) (Xᘁ : C) ++ r)) :=
      ⟨rfl, rfl⟩
    rw [pullW_congr p (hH (Xᘁ : C)).symm, pullW_run]
    have t := pullW_eq_of_evalEq (same_leg hj _ _ (turns_reverse X).capL) l r (L := M)
      (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
      (by simp [M, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        arrowS, TangleEnd.flip])
      (by simp [M, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        arrowS, TangleEnd.flip]) H
    rw [pairLeg_up] at t
    simpa [Slice.whisker, arrowS, legS, TangleEnd.flip] using t
  have q : IsPath (l ++ (X, false) :: (X, true) :: r)
      [arrowS (a := (X, true)) (b := ((Xᘁ : C), false)) (l ++ [(X, false)]) r
        (doubleDualBackIso X).inv] M := by
    simp [M, IsPath, Slice.src, Slice.tgt, arrowS, Generator.src, Generator.tgt]
  have hinv : ∀ K : Val C, K (l ++ (X, false) :: (X, true) :: r) =
      pullW ([arrowS (a := (X, true)) (b := ((Xᘁ : C), false)) (l ++ [(X, false)]) r
          (doubleDualBackIso X).inv] ++
        [arrowS (a := ((Xᘁ : C), false)) (b := (X, true)) (l ++ [(X, false)]) r
          (doubleDualBackIso X).hom]) K (l ++ (X, false) :: (X, true) :: r) := fun K =>
    eq_of_line_eq (L' := (l ++ [(X, false)]) ++ (X, true) :: r) (by simp)
      (pullW_arrow_id (a := (X, true)) (b := ((Xᘁ : C), false)) _ _
        (doubleDualBackIso X).inv_hom_id _ _ K).symm
  change s.val (l ++ (X, false) :: (X, true) :: r) =
    pullW [⟨l, .coupon (pairLeg j (X, false)), r⟩] H (l ++ (X, false) :: (X, true) :: r)
  refine (hinv s.val).trans (Eq.trans ?_ (hinv _).symm)
  rw [pullW_append, pullW_append]
  refine pullW_congr q ((e'.trans e₃).trans ?_)
  rw [pullW_run]
  rfl

variable (hj : IsRightDualCoend F j) (habs : IsAbsorbing j α) {φ : F ⟶ 𝟙_ C}
  (hφ : α ≫ φ = 𝟙 _)
  (hh : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X =
    j X ≫ φ ≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))

include hj habs hφ hh in
/-- The identity diagram of a pair does not change a good state in which the pair is one arc. -/
theorem eqv_run_idDiagramOne {s : St C} (hs : Good s) {o : ℕ} (ho : o + 1 < s.n)
    (hm : s.m o = o + 1) : Eqv (run j α h (ops idDiagramOne o) s) s := by
  rw [ops_idDiagramOne]
  show Eqv (step j α h (.cup (o + 2)) (step j α h (.ring (o + 1) 2) (step j α h (.cap o) s))) s
  refine ⟨by show s.n + 2 - 2 = s.n; omega,
    fun x hx => cupM_capM_of_eq hs.pairing ho hm (by change x < s.n + 2 - 2 at hx; omega),
    fun L hL => ?_⟩
  have hLs : Fit s.n s.m L := by
    refine ⟨by simpa [step] using hL.1, fun x hx => ?_⟩
    rw [← cupM_capM_of_eq hs.pairing ho hm hx]
    exact hL.2 x (by simp [step]; omega)
  have hlen := hLs.1
  obtain ⟨l, r', e, hl⟩ := exists_split (L := L) (p := o) (a := L[o]'(by omega)) (by simp)
  generalize L[o]'(by omega) = c at e
  subst e
  subst hl
  obtain ⟨r, rfl⟩ : ∃ r, r' = c.flip :: r := by
    have e := hLs.2 l.length (by omega)
    rw [hm] at e
    cases r' with
    | nil => simp at hlen; omega
    | cons y r =>
      simp at e
      exact ⟨r, by rw [e]⟩
  -- the family at the top factors through the legs
  obtain ⟨H, hH⟩ := Good.exists_isLift hj hs ho hm (N := l ++ r) (by simp at hlen ⊢; omega)
    fun y hy h₀ h₁ d => by
      have hins : ∀ z, z ≠ l.length → z ≠ l.length + 1 →
          (insert2 (l ++ r) l.length d d.flip)[z]? = (l ++ c :: c.flip :: r)[z]? := by
        intro z hz hz'
        rw [← insert2_append l r c c.flip, ← ins2_del2' hz hz', getElem?_insert2 (by simp),
          getElem?_insert2 (by simp)]
      have hmy : s.m y ≠ l.length ∧ s.m y ≠ l.length + 1 := by
        have := hs.pairing.inv y hy
        have := hs.pairing.inv l.length (by omega)
        constructor <;> intro e <;> simp_all
      rw [hins _ hmy.1 hmy.2, hins _ h₀ h₁]
      exact hLs.2 y hy
  rw [List.take_left, List.drop_left] at hH
  rw [hs.val_eq_pairLeg hj ho hm hLs hH]
  set E := endObject id c with hE₀
  set B := endObject id c.flip with hB₀
  obtain ⟨ΦB, hB⟩ := exists_cable hj B (Bᘁ : C) (𝟙 _)
  obtain ⟨ΦE, hE⟩ := exists_cable hj E B (backHom c)
  set f : F ⟶ F :=
    φ ≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C) with hf₀
  have hα : α ≫ f = η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C) := by
    rw [hf₀, reassoc_of% hφ]
  -- the family to be closed
  have hlift : IsLift j (l ++ [c, c.flip]) r true
      (step j α h (.ring (l.length + 1) 2) (step j α h (.cap l.length) s)).val
      (pullW ((liftW ΦB f ΦE).map (Slice.whisker · l r)) H) := by
    intro U
    rw [pullW_run]
    have e := pullW_eq_of_evalEq (same_lift hj hh hB hE U) l r
      (L := l ++ [c, c.flip] ++ (pairLine true U U ++ r)) (t := l ++ (F, true) :: r)
      (t' := l ++ (F, true) :: r)
      (by simp [liftW, tailW, legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, arrowS, TangleEnd.flip])
      (by simp [legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, TangleEnd.flip]) H
    refine Eq.trans ?_ (e.trans ?_)
    · simp [legS, Slice.whisker]
    · show _ = pre (ringS h _ (l.length + 1) 2) _ _
      rw [show l ++ [c, c.flip] ++ (pairLine true U U ++ r) =
        (l ++ [c]) ++ ([c.flip, (U, true)] ++ ((U, false) :: r)) by simp,
        show l.length + 1 = (l ++ [c]).length by simp,
        show (2 : ℕ) = [c.flip, ((U, true) : TangleEnd C)].length by rfl, ringS_append]
      simp only [List.map_cons, List.map_nil, pullW_cons, pullW_nil, Slice.whisker, natS,
        List.append_nil, List.nil_append, List.cons_append]
      refine pre_congr _ ?_
      simp only [Slice.tgt, Generator.tgt, List.cons_append, List.nil_append]
      show _ = pre (capS _ l.length) s.val _
      rw [show (l ++ [c]) ++ c.flip :: (U, true) :: (U, false) :: r =
        l ++ c :: c.flip :: (U, true) :: (U, false) :: r by simp, capS_at]
      refine pre_congr _ ?_
      simp only [Slice.tgt, Generator.tgt, List.nil_append]
      simpa [legS] using hH U
  -- absorbing
  let l₂ := l ++ [c]
  let r₂ := ((B, true) : TangleEnd C) :: r
  let G : Val C := pullW ((tailW f ΦE).map (Slice.whisker · l r)) H
  let K : Val C := fun M =>
    pullW [legS j l₂ r₂ true (endAt M l₂.length).1] G M
  let K₂ : Val C := fun M => pullW (mergeW l₂ r₂ B (endAt M (l₂.length + 1)).1) K M
  have hK : IsLift j l₂ r₂ true K G := fun U => by
    simp [K, endAt, List.getD_eq_getElem?_getD]
  have hK₂ : IsLift j (l₂ ++ [(B, true)]) ((B, false) :: r₂) true K₂
      (pullW [⟨l₂, .coupon (absorbBox ΦB), r₂⟩] G) := fun U => by
    have e := pullW_eq_of_evalEq (same_absorb hB U) l₂ r₂
      (L := l₂ ++ [(B, true)] ++ (pairLine true U U ++ (B, false) :: r₂))
      (t := l₂ ++ (F, true) :: r₂) (t' := l₂ ++ (F, true) :: r₂)
      (by simp [B, legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt])
      (by simp [B, mergeW, legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt]) G
    rw [pullW_run]
    refine Eq.trans ?_ (e.trans ?_)
    · simp [B, legS, Slice.whisker]
    · have hU : endAt (l₂ ++ [(B, true)] ++ (pairLine true U U ++ (B, false) :: r₂))
          (l₂.length + 1) = ((U, true) : TangleEnd C) := endAt_of_getElem? (by simp)
      show _ = pullW (mergeW l₂ r₂ B (endAt _ (l₂.length + 1)).1) K _
      rw [hU]
      refine Eq.trans ?_ (pullW_congr (t := l₂ ++ (pairLine true (B ⊗ U) (B ⊗ U) ++ r₂))
        (by simp [mergeW, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (hK (B ⊗ U)))
      rw [pullW_run]
      simp [B, G, mergeW, legS, Slice.whisker]
  have habs' := habs B l₂ r₂ K K₂ G hK fun U => by
    simp [K₂, endAt, List.getD_eq_getElem?_getD]
  rw [show l₂.length + 1 = (l₂ ++ [((B, true) : TangleEnd C)]).length by simp,
    show l₂ ++ (B, true) :: (B, false) :: r₂ =
      (l₂ ++ [(B, true)]) ++ ((B, false) :: r₂) by simp,
    closeV_eq hj hK₂, pullW_run] at habs'
  have habs₂ : pullW ([⟨l₂ ++ [(B, true)], .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv),
        (B, false) :: r₂⟩, ⟨l₂, .coupon (absorbBox ΦB), r₂⟩] ++
        (tailW f ΦE).map (Slice.whisker · l r)) H (l₂ ++ [(B, true)] ++ (B, false) :: r₂) =
      pullW ([⟨l₂, .cap (B, true), r₂⟩, pointS l₂ r₂ α] ++
        (tailW f ΦE).map (Slice.whisker · l r)) H (l₂ ++ [(B, true)] ++ (B, false) :: r₂) := by
    rw [pullW_append, pullW_append]
    refine habs'.trans ?_
    rw [show [(⟨l₂, .cap (B, true), r₂⟩ : Sl C), pointS l₂ r₂ α] =
      [⟨l₂, .cap (B, true), r₂⟩] ++ [pointS l₂ r₂ α] from rfl, pullW_append]
    exact pullW_congr (t := l₂ ++ r₂) (by simp [IsPath, Slice.src, Slice.tgt, Generator.src,
      Generator.tgt, TangleEnd.flip]) (closeV_eq hj hK)
  -- the value
  have hc : (step j α h (.ring (l.length + 1) 2) (step j α h (.cap l.length) s)).m
      (l.length + 2) = l.length + 2 + 1 := by
    simp [step, capM, del2, ins2, hm]
  rw [val_cup_of_eq hc, show l.length + 2 = (l ++ [c, c.flip]).length by simp,
    show l ++ c :: c.flip :: r = (l ++ [c, c.flip]) ++ r by simp, closeV_eq hj hlift, pullW_run]
  let P : List (Sl C) :=
    [pointS [c, c.flip] [] α,
      arrowS [c] [(F, true)] (a := c.flip) (b := (B, true)) (𝟙 B),
      ⟨[c, (B, true), (F, true)], .cup (B, false), []⟩]
  let P' : List (Sl C) :=
    [arrowS [c] [] (a := c.flip) (b := (B, true)) (𝟙 B),
      ⟨[c, (B, true)], .cup (B, false), []⟩,
      pointS [c, (B, true)] [(B, false), (B, true)] α]
  let A : List (Sl C) := [⟨[c], .coupon (absorbBox ΦB), [(B, true)]⟩] ++ tailW f ΦE
  calc
    _ = pullW (P.map (Slice.whisker · l r)) (pullW (A.map (Slice.whisker · l r)) H)
        ((l ++ [c, c.flip]) ++ r) := by
      rw [pullW_run, ← List.map_append]
      simp [P, A, B, liftW, pointS, Slice.whisker]
    _ = pullW (P'.map (Slice.whisker · l r)) (pullW (A.map (Slice.whisker · l r)) H)
        ((l ++ [c, c.flip]) ++ r) :=
      pullW_eq_of_evalEq same_point_turn l r
        (t := l ++ [c, (B, true), (F, true), (B, false), (B, true)] ++ r)
        (t' := l ++ [c, (B, true), (F, true), (B, false), (B, true)] ++ r)
        (by simp [B, pointS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt, arrowS, TangleEnd.flip])
        (by simp [B, pointS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt, arrowS, TangleEnd.flip]) _
    _ = pullW (([arrowS [c] [] (a := c.flip) (b := (B, true)) (𝟙 B),
          ⟨[c, (B, true)], .cup (B, false), []⟩,
          ⟨[c], .cap (B, true), [(B, true)]⟩, pointS [c] [(B, true)] α] ++ tailW f ΦE).map
            (Slice.whisker · l r)) H ((l ++ [c, c.flip]) ++ r) := by
      rw [pullW_run, ← List.map_append,
        show P' ++ A = [arrowS [c] [] (a := c.flip) (b := (B, true)) (𝟙 B),
          ⟨[c, (B, true)], .cup (B, false), []⟩] ++
          ([pointS [c, (B, true)] [(B, false), (B, true)] α,
            ⟨[c], .coupon (absorbBox ΦB), [(B, true)]⟩] ++ tailW f ΦE) from rfl,
        show [arrowS [c] [] (a := c.flip) (b := (B, true)) (𝟙 B),
          (⟨[c, (B, true)], .cup (B, false), []⟩ : Sl C),
          ⟨[c], .cap (B, true), [(B, true)]⟩, pointS [c] [(B, true)] α] ++ tailW f ΦE =
          [arrowS [c] [] (a := c.flip) (b := (B, true)) (𝟙 B),
          ⟨[c, (B, true)], .cup (B, false), []⟩] ++
            ([⟨[c], .cap (B, true), [(B, true)]⟩, pointS [c] [(B, true)] α] ++ tailW f ΦE) from rfl,
        List.map_append, List.map_append (f := fun x => Slice.whisker x l r) (l₁ := [_, _]),
        pullW_append, pullW_append (K := H) (List.map _ [_, _])]
      refine pullW_congr (t := l₂ ++ [(B, true)] ++ (B, false) :: r₂) ?_ ?_
      · simp [B, l₂, r₂, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt, arrowS, TangleEnd.flip]
      · simpa [l₂, r₂, pointS, Slice.whisker] using habs₂
    _ = pullW [⟨l, .coupon (pairLeg j c), r⟩] H ((l ++ [c, c.flip]) ++ r) := by
      have e := pullW_eq_of_evalEq (same_final hj hE hα) l r
        (L := (l ++ [c, c.flip]) ++ r) (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
        (by simp [tailW, pointS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt, arrowS, TangleEnd.flip])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) H
      simpa [B, Slice.whisker] using e

include hj habs hφ hh in
/-- The identity diagrams of pairs do not change a good state in which the pairs are arcs. -/
theorem eqv_run_idDiagram : ∀ (g : ℕ) {s : St C}, Good s → 2 * g ≤ s.n →
    (∀ i < g, s.m (2 * i) = 2 * i + 1) → Eqv (run j α h (ops (idDiagram g) 0) s) s
  | 0, s, _, _, _ => Eqv.refl s
  | g + 1, s, hs, hg, hm => by
    have hok : OkW (ops idDiagramOne (0 + 2 * g)) s.n := by
      have := (ops_ok idDiagramOne (0 + 2 * g) (s.n - (2 * g + 2))).1
      rwa [show 0 + 2 * g + 2 + (s.n - (2 * g + 2)) = s.n by omega] at this
    have hokg : OkW (ops (idDiagram g) 0) (run j α h (ops idDiagramOne (0 + 2 * g)) s).n := by
      have := (ops_ok (idDiagram g) 0 (s.n - 2 * g)).1
      rw [show 0 + 2 * g + (s.n - 2 * g) = s.n by omega] at this
      rwa [show (run j α h (ops idDiagramOne (0 + 2 * g)) s).n = s.n from
        show s.n + 2 - 2 = s.n by omega]
    have e := eqv_run_idDiagramOne hj habs hφ hh hs (o := 0 + 2 * g) (by omega)
      (by rw [Nat.zero_add]; exact hm g (Nat.lt_succ_self g))
    show Eqv (run j α h (ops (idDiagram g) 0 ++ ops idDiagramOne (0 + 2 * g)) s) s
    rw [append_run]
    exact (e.run hj (hs.run hj hok) hokg).trans
      (eqv_run_idDiagram g hs (by omega) fun i hi => hm i (Nat.lt_succ_of_lt hi))

end Kirby.KL
