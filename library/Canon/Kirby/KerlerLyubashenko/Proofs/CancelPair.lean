/-
A closed strand through one dotted unknot is erased.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.MarkedStrand
import Canon.Lyubashenko.Proofs.Contraction.ReversalLines

/-!
# Cancelling pairs

The closure of a marked strand whose return runs through a dotted unknot acts as the diagram
without the strand.  The strand erased is a bundle of no strands, standing for a strand coloured by
the unit; the dotted unknot turns the closing of the arc into the colour of the unit.

## Main results

* `Kirby.KL.sim_cancelPair`: the cancelling pair on words of pieces.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

attribute [local instance 1100] RightRigidCategory.rightDual

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- No strand, standing for a strand in the colour of the unit. -/
def unitBundle : Bundle C where
  col := 𝟙_ C
  ends := []
  ends' := []
  merge := (ρ_ (𝟙_ C)).inv
  merge' := η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (λ_ ((𝟙_ C)ᘁ : C)).hom ≫ (ρ_ ((𝟙_ C)ᘁ : C)).inv
  length_eq := rfl

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The unit has dimension one. -/
theorem coevaluation_leftEvaluation_unit :
    η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ leftEvaluation (𝟙_ C) = 𝟙 _ := by
  rw [leftEvaluation, twist_tensorUnit]
  have z := evaluation_coevaluation (𝟙_ C) ((𝟙_ C)ᘁ : C)
  rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, braiding_tensorUnit_left]
  generalize η_ (𝟙_ C) (𝟙_ C)ᘁ = e at z ⊢
  generalize ε_ (𝟙_ C) (𝟙_ C)ᘁ = e' at z ⊢
  generalize ((𝟙_ C)ᘁ : C) = W at e e' z ⊢
  calc
    _ = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ (α_ (𝟙_ C) W (𝟙_ C)).hom ≫ 𝟙_ C ◁ e') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [z]; monoidal

/-- The bundle of no strands turns nested minima and maxima into single ones. -/
theorem unitBundle_turns : (unitBundle : Bundle C).Turns := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨[], [(𝟙_ C, true), (𝟙_ C, false)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫
        Slice.eval id boxMap ⟨[], .coupon (unitBundle (C := C)).merge, []⟩ ≫
        𝟙 (endsObject id [(𝟙_ C, true)]) ≫
        Slice.eval id boxMap ⟨[(𝟙_ C, true)], .coupon (unitBundle (C := C)).merge', []⟩ ≫
        𝟙 (endsObject id [(𝟙_ C, true), (𝟙_ C, false)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (𝟙_ C, true), []⟩ ≫
        𝟙 (endsObject id [(𝟙_ C, true), (𝟙_ C, false)])
    simp only [unitBundle, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [show cupMap (id : C → C) (𝟙_ C, true) = η_ (𝟙_ C) (𝟙_ C)ᘁ from rfl]
    dsimp [endObject, TangleEnd.flip]
    generalize η_ (𝟙_ C) (𝟙_ C)ᘁ = e
    monoidal
  · refine ⟨[], [], ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    change 𝟙 (endsObject id []) ≫
        Slice.eval id boxMap ⟨[], .coupon (unitBundle (C := C)).merge, []⟩ ≫
        𝟙 (endsObject id [(𝟙_ C, true)]) ≫
        Slice.eval id boxMap ⟨[(𝟙_ C, true)], .coupon (unitBundle (C := C)).merge', []⟩ ≫
        𝟙 (endsObject id [(𝟙_ C, true), (𝟙_ C, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (𝟙_ C, true), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [])
    simp only [unitBundle, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    simp only [show capMap (id : C → C) (𝟙_ C, true) = leftEvaluation (𝟙_ C) from rfl]
    dsimp [endObject, TangleEnd.flip]
    have z := coevaluation_leftEvaluation_unit (C := C)
    generalize η_ (𝟙_ C) (𝟙_ C)ᘁ = e at z ⊢
    generalize leftEvaluation (𝟙_ C) = e' at z ⊢
    calc
      _ = 𝟙 _ ⊗≫ (e ≫ e') ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [z]; monoidal

variable {h : 𝟭 C ⟶ 𝟭 C} {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- An endomorphism of the identity that turns at evaluations is self-dual. -/
theorem app_rightDual (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
    h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) (X : C) : h.app (Xᘁ : C) = (h.app X)ᘁ := by
  refine whiskerRight_comp_evaluation_injective (X := X) (Y := (Xᘁ : C)) (Z := (Xᘁ : C))
    (g := h.app (Xᘁ : C)) (h := (h.app X)ᘁ) ?_
  rw [hturn, rightAdjointMate_comp_evaluation]

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The coupon of a natural endomorphism on one downward strand. -/
theorem app_downLine (e : ∀ X : C, h.app (Xᘁ : C) = (h.app X)ᘁ) (X : C) :
    h.app (lineObj [(X, false)]) = ((h.app X)ᘁ) ▷ 𝟙_ C := by
  have n : h.app ((Xᘁ : C) ⊗ 𝟙_ C) = h.app (Xᘁ : C) ▷ 𝟙_ C := by
    rw [← cancel_mono (ρ_ (Xᘁ : C)).hom, rightUnitor_naturality]
    exact (h.naturality (ρ_ (Xᘁ : C)).hom).symm
  rw [e] at n
  exact n

variable [HasZeroMorphisms C]

omit [HasZeroMorphisms C] in
/-- A leg behind a dotted unknot is the leg, then the value of the dotted unknot. -/
theorem same_ring_leg (hj : IsRightDualCoend F j) (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
    h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) {w : F ⟶ F}
    (hw : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X = j X ≫ w) (X : C) :
    Same [(natS h [(X, false)]).whisker [(X, true)] [], legS j [] [] true X]
      [legS j [] [] true X, arrowS [] [] (a := (F, true)) (b := (F, true)) w] := by
  have hd : (natS h [(X, false)]).whisker [(X, true)] [] = downS [(X, true)] [] (h.app X) := by
    simp only [natS, Slice.whisker, downS, arrowS, arrow, List.append_nil]
    rw [app_downLine (app_rightDual hturn) X]
    rfl
  rw [hd]
  let D : endsObject id [(X, true), (X, false)] ⟶ endsObject id [(X, true), (X, false)] :=
    Slice.eval id boxMap (downS [(X, true)] [] (h.app X))
  let L : endsObject id [(X, true), (X, false)] ⟶ endsObject id [(F, true)] :=
    Slice.eval id boxMap (legS j [] [] true X)
  let A : endsObject id [(F, true)] ⟶ endsObject id [(F, true)] :=
    Slice.eval id boxMap (arrowS [] [] (a := (F, true)) (b := (F, true)) w)
  have p : IsPath [(X, true), (X, false)] [downS [(X, true)] [] (h.app X), legS j [] [] true X]
      [(F, true)] := ⟨rfl, rfl, rfl⟩
  refine ⟨_, _, p, ⟨rfl, rfl, rfl⟩, ?_⟩
  have e := evalPath_downW_comp_pairIso true (h.app X)
  change (𝟙 (endsObject id [(X, true), (X, false)]) ≫ D ≫
      𝟙 (endsObject id [(X, true), (X, false)])) ≫ (pairIso true X X).hom = _ at e
  simp only [Category.id_comp, Category.comp_id] at e
  change 𝟙 (endsObject id [(X, true), (X, false)]) ≫ D ≫
      𝟙 (endsObject id [(X, true), (X, false)]) ≫ L ≫ 𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [(X, true), (X, false)]) ≫ L ≫ 𝟙 (endsObject id [(F, true)]) ≫ A ≫
      𝟙 (endsObject id [(F, true)])
  have eg : L =
      (pairIso true X X).hom ≫ j X ≫ (ρ_ F).inv := by
    simp only [L, legS, legBox, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    monoidal
  have ea : A = w ▷ 𝟙_ C := by
    simp only [A, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    monoidal
  simp only [Category.id_comp, Category.comp_id]
  rw [eg, ea]
  refine ((Category.assoc D (pairIso true X X).hom _).symm.trans
    (congrArg (· ≫ j X ≫ (ρ_ F).inv) e)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((pairIso true X X).hom ≫ ·) ?_
  have d : ((h.app X)ᘁ) ▷ X ≫ j X = j X ≫ w := (hj.dinatural (h.app X)).trans (hw X)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρ_ F).inv) d).trans
    ((Category.assoc _ _ _).trans ((congrArg (j X ≫ ·) (rightUnitor_inv_naturality w)).trans
      (Category.assoc _ _ _).symm)))

omit [HasZeroMorphisms C] in
/-- An element, then an endomorphism, is the composed element. -/
theorem same_point_arrow {a : 𝟙_ C ⟶ F} {w : F ⟶ F} :
    Same [pointS [] [] a, arrowS [] [] (a := (F, true)) (b := (F, true)) w]
      [pointS [] [] (a ≫ w)] := by
  refine ⟨[], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap (pointS [] [] a) ≫
      𝟙 (endsObject id [(F, true)]) ≫
      Slice.eval id boxMap (arrowS [] [] (a := (F, true)) (b := (F, true)) w) ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id []) ≫ Slice.eval id boxMap (pointS [] [] (a ≫ w)) ≫
      𝟙 (endsObject id [(F, true)])
  simp only [pointS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
    Generator.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject]
  monoidal

omit [HasZeroMorphisms C] in
/-- A minimum in the colour of the unit, then the leg, is an element of the coend. -/
theorem same_cup_leg :
    Same [⟨[], .cup (𝟙_ C, true), []⟩, legS j [] [] true (𝟙_ C)]
      [pointS [] [] (η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))] := by
  refine ⟨[], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (𝟙_ C, true), []⟩ ≫
      𝟙 (endsObject id [(𝟙_ C, true), (𝟙_ C, false)]) ≫
      Slice.eval id boxMap (legS j [] [] true (𝟙_ C)) ≫ 𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id []) ≫
      Slice.eval id boxMap
        (pointS [] [] (η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))) ≫
      𝟙 (endsObject id [(F, true)])
  simp only [pointS, legS, legBox, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt,
    List.nil_append, List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  simp only [show cupMap (id : C → C) (𝟙_ C, true) = η_ (𝟙_ C) (𝟙_ C)ᘁ from rfl,
    show (pairIso true (𝟙_ C) (𝟙_ C)).hom = 𝟙_ C ◁ (ρ_ ((𝟙_ C)ᘁ : C)).hom ≫
      (twist (𝟙_ C)).hom ▷ ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom from rfl,
    twist_tensorUnit, Iso.refl_hom, id_whiskerRight]
  dsimp [endObject, TangleEnd.flip]
  generalize η_ (𝟙_ C) (𝟙_ C)ᘁ = e
  generalize (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom = b
  monoidal

/-- The closing of an arc behind a dotted unknot is the arc in the colour of the unit. -/
theorem closeV_ring (hj : IsRightDualCoend F j) (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
      h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) {φ : F ⟶ 𝟙_ C} (hφ : α ≫ φ = 𝟙 _)
    (hloop : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X =
      j X ≫ φ ≫ η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))
    {A Z : List (TangleEnd C)} {K H : Val C} (hH : IsLift j A Z true K H) :
    closeV j α A.length true (fun L => pre (ringS h L (A.length + 1) 1) K L) (A ++ Z) =
      pullW [⟨A, .cup (𝟙_ C, true), Z⟩] K (A ++ Z) := by
  set u : 𝟙_ C ⟶ F := η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C) with hu
  set w : F ⟶ F := φ ≫ u
  have hlift : IsLift j A Z true (fun L => pre (ringS h L (A.length + 1) 1) K L)
      (pullW [arrowS A Z (a := (F, true)) (b := (F, true)) w] H) := by
    intro X
    have ek : ringS h (A ++ ([(X, true), (X, false)] ++ Z)) (A.length + 1) 1 =
        ((natS h [(X, false)]).whisker [(X, true)] []).whisker A Z := by
      have := ringS_append h (A ++ [(X, true)]) [(X, false)] Z
      simpa [natS, Slice.whisker, List.append_assoc] using this
    show _ = pre (ringS h _ _ _) K _
    rw [ek]
    refine Eq.trans ?_ (pre_congr _ (K' := K) rfl)
    refine Eq.trans ?_ (pre_congr _ (K := pullW [legS j A Z true X] H) ?_)
    · have := pullW_eq_of_evalEq (same_ring_leg hj hturn (w := w) hloop X) A Z
        (L := A ++ ([(X, true), (X, false)] ++ Z)) (t := A ++ (F, true) :: Z)
        (t' := A ++ (F, true) :: Z)
        (by simp [natS, legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt])
        (by simp [arrowS, legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt]) H
      simpa [legS, arrowS, Slice.whisker] using this.symm
    · refine eq_of_line_eq (L' := A ++ (pairLine true X X ++ Z))
        (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]) (hH X)
  rw [closeV_eq hj hlift]
  have e₁ := pullW_eq_of_evalEq (same_point_arrow (a := α) (w := w)) A Z (L := A ++ Z)
    (t := A ++ (F, true) :: Z) (t' := A ++ (F, true) :: Z)
    (by simp [pointS, arrowS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
      Generator.tgt])
    (by simp [pointS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) H
  have e₂ := pullW_eq_of_evalEq (same_cup_leg (j := j)) A Z (L := A ++ Z)
    (t := A ++ (F, true) :: Z) (t' := A ++ (F, true) :: Z)
    (by simp [legS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
      TangleEnd.flip])
    (by simp [pointS, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) H
  rw [show α ≫ w = u by rw [← Category.assoc, hφ, Category.id_comp]] at e₁
  simp only [pointS, arrowS, legS, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append] at e₁ e₂ ⊢
  refine (e₁.trans (e₂.symm.trans ?_))
  refine pre_congr _ ?_
  exact eq_of_line_eq (L' := A ++ (pairLine true (𝟙_ C) (𝟙_ C) ++ Z))
    (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip]) (hH (𝟙_ C))

/-- **A cancelling pair.** -/
theorem sim_cancelPair (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p)
    {φ : F ⟶ 𝟙_ C} (hφ : α ≫ φ = 𝟙 _)
    (hloop : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X =
      j X ≫ φ ≫ η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))
    {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) (o r : ℕ) :
    Sim j α h (o + l' + r) (ops T.ringedClosure o) (ops (T.realize 0) o) := by
  have hop : ops T.ringedClosure o = [Op.cup (o + l)] ++
      ((ops (T.realize 1) o ++ ops (KirbyDiagram.ring 1) (o + (l' + 1 + 0) + 0)) ++
        [Op.cap (o + l')]) := by
    simp [KirbyDiagram.MarkedStrand.ringedClosure, ops]
  obtain ⟨hok₁, hw₁⟩ := ops_ok T.ringedClosure o r
  obtain ⟨hok₀, hw₀⟩ := ops_ok (T.realize 0) o r
  rw [show o + (l' + 0 + 0) + r = o + l' + r by omega] at hok₀ hw₀
  have hex := sim_exchange (h := h) hj hα (T.realize 1) (KirbyDiagram.ring 1) o 0 r
    (n := o + (l' + 1 + 0) + 0 + 1 + r) rfl
  have hw : (Op.cap (o + l')).width (o + l' + r) = o + (l' + 1 + 0) + 0 + 1 + r := by
    simp only [Op.width]; omega
  -- the dotted unknot is brought to the bottom
  have hsim : Sim j α h (o + l' + r) (ops T.ringedClosure o)
      ([Op.cup (o + l)] ++ ((ops (KirbyDiagram.ring 1) (o + (l + 1 + 0) + 0) ++
        ops (T.realize 1) o) ++ [Op.cap (o + l')])) := by
    rw [hop]
    refine Sim.append hj (Sim.append hj (Sim.refl ⟨show o + l' ≤ o + l' + r by omega, trivial⟩)
      (by rw [widthW, widthW, hw]; exact hex)) (Sim.refl ?_)
    have := hok₁
    rw [hop, okW_append] at this
    exact this.1
  refine hsim.trans ⟨hsim.ok', hok₀, ?_, fun s hs hn => ?_⟩
  · rw [← hsim.width, hw₁, hw₀]
    omega
  -- the strand with no strand in its place
  have hc : o + l' ≤ s.n := by omega
  have hcap : Good (step j α h (.cap (o + l')) s) := hs.step hj hc
  have T₀ : Trans (unitBundle : Bundle C) (o + l') 0 s (step j α h (.cap (o + l')) s) := by
    refine ⟨?_, ?_, ?_, fun d hd => absurd hd (Nat.not_lt_zero d), fun x hx hx' => ?_,
      fun A M Z hA hM hf => ?_⟩
    · show s.n + 2 = s.n + 2 + 0; omega
    · show o + l' + 0 + 2 ≤ s.n + 2; omega
    · show capM (o + l') s.m (o + l') = o + l' + 0 + 1
      simp [capM]
    · obtain ⟨h₀, h₁⟩ := hx'
      change x < s.n + 2 at hx
      show s.m _ = spreadPos 0 (o + l') 0 (capM (o + l') s.m x)
      have e : spreadPos (unitBundle : Bundle C).ends.length (o + l') 0 x = del2 (o + l') x := by
        show spreadPos 0 _ _ _ = _
        unfold spreadPos del2
        split_ifs <;> omega
      rw [e, capM, if_neg h₀, if_neg (by omega)]
      unfold spreadPos ins2
      split_ifs <;> omega
    · obtain rfl : M = [] := List.length_eq_zero_iff.1 hM
      rw [← hA]
      have hv : (step j α h (.cap A.length) s).val (A ++ (𝟙_ C, true) :: (𝟙_ C, false) :: Z) =
          pullW [⟨A, .cap (𝟙_ C, true), Z⟩] s.val (A ++ (𝟙_ C, true) :: (𝟙_ C, false) :: Z) := by
        show pre (capS _ A.length) s.val _ = _
        rw [capS_append]
        rfl
      have e := pullW_same unitBundle_turns.caps (s := []) (t := [])
        (by simp [unitBundle, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
          TangleEnd.flip]) rfl A Z s.val
      simp only [List.map_append, List.map_cons, List.map_nil, Slice.whisker, unitBundle,
        capsWord, List.append_nil, List.nil_append, pullW_append, pullW_nil] at e
      refine e.symm.trans (pullW_congr
        (t := A ++ (𝟙_ C, true) :: (𝟙_ C, false) :: Z) ?_ hv.symm)
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have T₁ := T₀.realize (α := α) (h := h) hj unitBundle_turns (Nat.zero_le 2) T o hs hcap
  set S₀ := run j α h (ops (T.realize 0) o) s with hS₀
  set S₁ := run j α h (ops (T.realize 1) o) (step j α h (.cap (o + l')) s) with hS₁
  change Trans (unitBundle : Bundle C) (o + l) 0 S₀ S₁ at T₁
  have hg : Good S₁ := hcap.run hj (ops_ok_of_eq _ (r := r + 1) (show s.n + 2 = _ by omega)).1
  have h₁ := T₁.mate_one
  have hb := T₁.bound
  have hwd := T₁.width
  change S₀.n + 2 = S₁.n + 0 at hwd
  simp only [ops, List.singleton_append, append_run, run, Nat.add_zero]
  rw [← Nat.add_assoc o l 1]
  change S₁.m (o + l) = o + l + 1 at h₁
  refine ⟨show S₁.n - 2 = S₀.n by omega, fun x hx => ?_, fun L hL => ?_⟩
  · change x < S₁.n - 2 at hx
    show cupM (o + l) S₁.m x = S₀.m x
    have hbs : Beside (o + l) 0 (ins2 (o + l) x) := ⟨(ins2_ne' _ _).1, (ins2_ne' _ _).2⟩
    have hlt := ins2_lt hb hx
    obtain ⟨h₂, h₃⟩ := T₁.beside_mate hg hlt hbs
    have hm := T₁.mate _ hlt hbs
    have e : ∀ y, y ≠ o + l → y ≠ o + l + 0 + 1 →
        spreadPos (unitBundle : Bundle C).ends.length (o + l) 0 y = del2 (o + l) y := fun y a b =>
            by
      show spreadPos 0 _ _ _ = _
      unfold spreadPos del2
      split_ifs <;> omega
    rw [e _ hbs.1 hbs.2, e _ h₂ h₃, del2_ins2'] at hm
    rw [hm, cupM, if_neg h₂, if_neg h₃]
  · change Fit (S₁.n - 2) (cupM (o + l) S₁.m) L at hL
    have hlen := hL.1
    obtain ⟨A, Z, rfl, hA⟩ : ∃ A Z, L = A ++ Z ∧ A.length = o + l :=
      ⟨L.take (o + l), L.drop (o + l), by simp, by simp; omega⟩
    rw [← hA] at hL h₁ hb ⊢
    obtain ⟨H, hH⟩ := hg.exists_lift_close hj (by omega) h₁ hL
    show (if S₁.m A.length = A.length + 1 then
        closeV j α A.length true (fun L => pre (ringS h L (A.length + 1) 1) S₁.val L)
      else _ : Val C) (A ++ Z) = _
    rw [if_pos h₁, closeV_ring hj hturn hφ hloop hH]
    have hf : Fit S₁.n S₁.m ((unitBundle : Bundle C).merged A [] Z) := by
      have := Fit.insert2_close hg.pairing (by omega) h₁ hL ((𝟙_ C, true) : TangleEnd C)
      simpa [unitBundle, Bundle.merged, TangleEnd.flip, insert2_append] using this
    have v := T₁.val A [] Z hA rfl hf
    have e := pullW_same unitBundle_turns.cups (s := []) (t := [(𝟙_ C, true), (𝟙_ C, false)])
      (by simp [unitBundle, cupsWord, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip,
        unitBundle]) A Z S₁.val
    simp only [List.map_cons, List.map_nil, Slice.whisker, unitBundle,
      Bundle.spread, Bundle.deco, cupsWord, List.append_nil, List.nil_append] at e v ⊢
    exact e.symm.trans v.symm

end Kirby.KL

end
