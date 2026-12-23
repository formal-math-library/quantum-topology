/-
The arcs into which a zigzag is straightened.
-/
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.FoldDiffeo
import Canon.Lemmas.ConformalNet.Dual.StandardArc
import Canon.Lemmas.ConformalNet.Dual.ZigzagMaps
import Canon.ConformalNet.Fusion

/-!
# The pieces of a zigzag on the circle of its coevaluation

Along fold coordinates the gluing arcs of a vacuum circle are standard forms in which the pieces
of a zigzag that sit on the other circles are carried, through the reflections, onto the circle of
the coevaluation, where with the piece that is there already they make one arc.

## Main definitions

* `ConformalNet.FoldCoordinate.arc`: a zigzag as an arc.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_foldForms`: the standard forms and the four pieces.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The arc of a straightened zigzag. -/
def foldArc : Interval := ⟨-(5 / 3), 5 / 3, by norm_num⟩

/-- The arc of a straightened zigzag is shorter than the circle. -/
theorem foldArc_length : foldArc.hi - foldArc.lo < 4 := by norm_num [foldArc]

namespace FoldCoordinate

variable (F : FoldCoordinate)

/-- A zigzag as an arc. -/
def arc : Interval.Emb BiInterval.standard.stretch.oriented foldArc :=
  Interval.Emb.ofFun F.straighten F.contDiff_straighten (fun t _ => (F.deriv_straighten_pos t).ne')
    fun t ht => F.straighten_mem ⟨(show (-1 : ℝ) ≤ _ from le_rfl).trans ht.1,
      ht.2.trans (show _ ≤ (3 : ℝ) by
        norm_num [BiInterval.standard, BiInterval.stretch, BiInterval.oriented])⟩

/-- A zigzag keeps its direction. -/
theorem isPreserving_arc : F.arc.IsPreserving :=
  fun _ _ h => strictMono_of_deriv_pos F.deriv_straighten_pos h

/-- The value on the other side of the turn. -/
theorem turnInv_eq_neg_turn_neg (w : ℝ) : F.turnInv w = -F.turn (-w) := (neg_neg _).symm

/-- The reflection of a fold coordinate one turn on. -/
theorem neg_turn_add_one (t : ℝ) :
    -F.turn (t + 1) = F.toFun (2 - (F.invFun (t + 1) + -2) + 2) + 0 + 4 * ((-1 : ℤ) : ℝ) := by
  rw [FoldCoordinate.turn, neg_neg,
    show 2 - (F.invFun (t + 1) + -2) + 2 = 2 - F.invFun (t + 1) + 4 by ring,
    F.diffeo.map_add_four]
  push_cast
  ring

end FoldCoordinate

namespace Net.CircleRep

open BiInterval

variable {A : Net} {C : CircleRep A}

/-- **The standard forms of the gluing arcs and the four pieces of a zigzag.** -/
theorem IsVacuum.exists_foldForms (hC : C.IsVacuum) (hA : A.IsConformal) (F : FoldCoordinate)
    (hlp : BiInterval.standard.leftPart.oriented.hi -
      BiInterval.standard.leftPart.oriented.lo < 4)
    (hrp : BiInterval.standard.rightPart.oriented.hi -
      BiInterval.standard.rightPart.oriented.lo < 4)
    (hmb : BiInterval.standard.leftPart.mirrorBlack.oriented.hi -
      BiInterval.standard.leftPart.mirrorBlack.oriented.lo < 4)
    (hmw : BiInterval.standard.rightPart.mirrorWhite.oriented.hi -
      BiInterval.standard.rightPart.mirrorWhite.oriented.lo < 4)
    (hB : gluingBlack.hi - gluingBlack.lo < 4)
    (hB' : gluingBlack.reverse.hi - gluingBlack.reverse.lo < 4)
    (hW : gluingWhite.hi - gluingWhite.lo < 4)
    (hW' : gluingWhite.reverse.hi - gluingWhite.reverse.lo < 4) :
    ∃ (S₁ : StandardForm (A.alg gluingInterval).alg) (U₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
      (S₃ : StandardForm (A.alg gluingInterval.reverse).alg) (U₃ : S₃.space ≃ₗᵢ[ℂ] C.space)
      (S₄ : StandardForm (A.alg gluingInterval).alg) (U₄ : S₄.space ≃ₗᵢ[ℂ] C.space),
      (∀ x v, U₁ ((S₁.right x).unop v) = C.act gluingBlack hB (A.map toGluingBlack x) (U₁ v)) ∧
      (∀ y v, U₃ (S₃.rep y v) =
        C.act gluingWhite.reverse hW' (A.map toGluingWhite.reverse y) (U₃ v)) ∧
      (∀ y v, U₄ (S₄.rep y v) = C.act gluingWhite hW (A.map toGluingWhite y) (U₄ v)) ∧
      (∀ x : (A.alg BiInterval.standard.leftPart.oriented).Elements, ∃ n m,
        (∀ v, U₁ (S₁.rep n v) = C.act BiInterval.standard.leftPart.oriented hlp x (U₁ v)) ∧
        (∀ v, U₃ ((S₃.right m).unop v) =
          C.act gluingWhite hW (A.map toGluingWhite n) (U₃ v)) ∧
        C.act gluingBlack.reverse hB' (A.map toGluingBlack.reverse m) =
          C.act foldArc foldArc_length
            (A.map F.arc (A.map (readOriented BiInterval.standard.zigzagFirst) x))) ∧
      (∀ u : (A.alg BiInterval.standard.rightPart.mirrorWhite.oriented).Elements, ∃ m,
        (∀ v, U₃ ((S₃.right m).unop v) =
          C.act BiInterval.standard.rightPart.mirrorWhite.oriented hmw u (U₃ v)) ∧
        C.act gluingBlack.reverse hB' (A.map toGluingBlack.reverse m) =
          C.act foldArc foldArc_length
            (A.map F.arc (A.map (readOriented BiInterval.standard.zigzagSecond) u))) ∧
      (∀ u : (A.alg BiInterval.standard.leftPart.mirrorBlack.oriented).Elements,
        C.act BiInterval.standard.leftPart.mirrorBlack.oriented hmb u =
          C.act foldArc foldArc_length
            (A.map F.arc (A.map (readOriented BiInterval.standard.zigzagThird) u))) ∧
      ∀ y : (A.alg BiInterval.standard.rightPart.oriented).Elements, ∃ m,
        (∀ v, U₄ ((S₄.right m).unop v) =
          C.act BiInterval.standard.rightPart.oriented hrp y (U₄ v)) ∧
        C.act gluingBlack hB (A.map toGluingBlack m) =
          C.act foldArc foldArc_length
            (A.map F.arc (A.map (readOriented BiInterval.standard.zigzagFourth) y)) := by
  have hmono := F.diffeo_turn.strictMono.monotone
  have hmono' := F.diffeo_turnInv.strictMono.monotone
  have t₁ : F.turn (1 / 3) = -(1 / 3) := by
    rw [F.turn_eq_sub (by norm_num) (by norm_num)]; norm_num
  have t₂ := F.turn_five_thirds
  have t₀ := F.turn_neg_seven_thirds
  have i₁ : F.turnInv (-(1 / 3)) = 1 / 3 := by rw [← t₁, F.turnInv_turn]
  have i₂ : F.turnInv (7 / 3) = 5 / 3 := by rw [← t₂, F.turnInv_turn]
  have i₀ : F.turnInv (-(5 / 3)) = -(7 / 3) := by rw [← t₀, F.turnInv_turn]
  have hneg : ∀ w, F.turnInv w = -F.turn (-w) := fun w => (neg_neg _).symm
  have inv₁ : F.invFun (1 / 3) = 1 := by
    have h := F.toFun_one_add 0 (by norm_num)
    rw [add_zero, add_zero] at h
    rw [← h, F.left_inv]
  have inv₂ : F.invFun (5 / 3) = 3 := by rw [← F.toFun_three, F.left_inv]
  let J₀ : Interval := ⟨-(7 / 3), 1 / 3, by norm_num⟩
  let J₁ : Interval := ⟨-(1 / 3), 7 / 3, by norm_num⟩
  have hJ₀ : J₀.hi - J₀.lo < 4 := by norm_num [J₀]
  have hJ₁ : J₁.hi - J₁.lo < 4 := by norm_num [J₁]
  -- the three standard modules
  obtain ⟨S₁, U₁, hU₁l, hU₁r⟩ := hC.exists_standardForm_along hA F.diffeo
    (F.diffeo_inv.reflect 2 1) (g := gluingInterval)
    (by show 2 - F.invFun (1 - -2 / 3) = -1
        rw [show (1 : ℝ) - -2 / 3 = 5 / 3 by norm_num, inv₂]; norm_num)
    (by show 2 - F.invFun (1 - 2 / 3) = 1
        rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, inv₁]; norm_num)
  obtain ⟨S₃, U₃, hU₃l, hU₃r⟩ := hC.exists_standardForm_along hA (F.diffeo.translate 2 0)
    (F.diffeo_inv.translate 1 (-2)) (g := gluingInterval.reverse)
    (by show F.invFun (-(2 / 3) + 1) + -2 = -1
        rw [show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num, inv₁]; norm_num)
    (by show F.invFun (-(-2 / 3) + 1) + -2 = 1
        rw [show -(-2 / 3 : ℝ) + 1 = 5 / 3 by norm_num, inv₂]; norm_num)
  obtain ⟨S₄, U₄, hU₄l, hU₄r⟩ := hC.exists_standardForm_along hA (F.diffeo.reflect 0 2)
    (F.diffeo_inv.reflect 2 1) (g := gluingInterval)
    (by show 2 - F.invFun (1 - -2 / 3) = -1
        rw [show (1 : ℝ) - -2 / 3 = 5 / 3 by norm_num, inv₂]; norm_num)
    (by show 2 - F.invFun (1 - 2 / 3) = 1
        rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, inv₁]; norm_num)
  let f₄ : Interval.Emb gluingInterval.reverse J₀ :=
    Interval.Emb.ofFun (fun t => -F.turn (t + 1))
      (F.diffeo_turn.contDiff.comp (contDiff_id.add contDiff_const)).neg
      (fun t _ => by
        rw [deriv.fun_neg, deriv_comp_add_const]
        exact neg_ne_zero.2 (F.diffeo_turn.deriv_pos _).ne')
      fun t ht => by
        obtain ⟨h₁, h₂⟩ : -(2 / 3) ≤ t ∧ t ≤ -(-2 / 3) := ht
        have a := hmono (show 1 / 3 ≤ t + 1 by linarith)
        have b := hmono (show t + 1 ≤ 5 / 3 by linarith)
        rw [t₁] at a
        rw [t₂] at b
        constructor <;> norm_num [J₀] <;> linarith
  refine ⟨S₁, U₁, S₃, U₃, S₄, U₄, fun x v => hU₁r hB toGluingBlack 0 (fun t => ?_) x v,
    fun y v => hU₃l hW' toGluingWhite.reverse 0 (fun t => ?_) y v,
    fun y v => hU₄l hW toGluingWhite 0 (fun t => ?_) y v, fun x => ?_, fun u => ?_, fun u => ?_,
    fun y => ?_⟩
  · show 1 - (t : ℝ) = F.toFun (2 - (2 - F.invFun (1 - t))) + 4 * ((0 : ℤ) : ℝ)
    rw [sub_sub_cancel, F.right_inv]; simp
  · show -(-(t : ℝ) + -1) = F.toFun (F.invFun ((t : ℝ) + 1) + -2 + 2) + 0 + 4 * ((0 : ℤ) : ℝ)
    rw [show F.invFun ((t : ℝ) + 1) + -2 + 2 = F.invFun ((t : ℝ) + 1) by ring, F.right_inv]
    simp; ring
  · show (t : ℝ) + -1 = 0 - F.toFun (2 - (2 - F.invFun (1 - t))) + 4 * ((0 : ℤ) : ℝ)
    rw [sub_sub_cancel, F.right_inv]
    simp; ring
  · -- through the vacuum circle and the one of the evaluation
    let f₁ : Interval.Emb BiInterval.standard.leftPart.oriented gluingInterval :=
      Interval.Emb.ofFun (fun t => F.turn t + 1)
        (F.diffeo_turn.contDiff.add contDiff_const)
        (fun t _ => by rw [deriv_add_const]; exact (F.diffeo_turn.deriv_pos t).ne')
        fun t ht => by
          have a := hmono (show -(7 / 3) ≤ t from
            le_trans (by norm_num) (show (-1 : ℝ) ≤ t from ht.1))
          have b := hmono (show t ≤ 1 / 3 from ht.2)
          rw [t₀] at a
          rw [t₁] at b
          constructor <;> norm_num [gluingInterval] <;> linarith
    let f₂ : Interval.Emb gluingInterval J₀ :=
      Interval.Emb.ofFun (fun t => F.turnInv (t - 1))
        (F.diffeo_turnInv.contDiff.comp (contDiff_id.sub contDiff_const))
        (fun t _ => by rw [deriv_comp_sub_const]; exact (F.diffeo_turnInv.deriv_pos _).ne')
        fun t ht => by
          obtain ⟨h₁, h₂⟩ : (-2 / 3 : ℝ) ≤ t ∧ t ≤ 2 / 3 := ht
          refine ⟨i₀.symm.trans_le (hmono' (by linarith)), ?_⟩
          exact (hmono' (by linarith)).trans_eq i₁
    let f₃ : Interval.Emb BiInterval.standard.leftPart.oriented gluingInterval.reverse :=
      Interval.Emb.ofFun (fun t => -F.turn (F.turn t) - 1)
        ((F.diffeo_turn.contDiff.comp F.diffeo_turn.contDiff).neg.sub contDiff_const)
        (fun t _ => by
          rw [deriv_sub_const, deriv.fun_neg]
          exact neg_ne_zero.2 ((F.diffeo_turn.comp F.diffeo_turn).deriv_pos t).ne')
        fun t ht => by
          have a := hmono (show -(7 / 3) ≤ t from
            le_trans (by norm_num) (show (-1 : ℝ) ≤ t from ht.1))
          have b := hmono (show t ≤ 1 / 3 from ht.2)
          rw [t₀] at a
          rw [t₁] at b
          have a' := hmono (show -(7 / 3) ≤ F.turn t by linarith)
          have b' := hmono (show F.turn t ≤ 1 / 3 by linarith)
          rw [t₀] at a'
          rw [t₁] at b'
          constructor <;> norm_num [gluingInterval, Interval.reverse] <;> linarith
    refine ⟨A.map f₁ x, A.map f₃ x, fun v => ?_, fun v => ?_, ?_⟩
    · refine (hU₁l hJ₀ f₂ 0 (fun t => ?_) _ v).trans (
      congrArg (fun T : C.space →L[ℂ] C.space => T (U₁ v)) ?_)
      · show F.turnInv ((t : ℝ) - 1) = F.toFun (2 - F.invFun (1 - t)) + 4 * ((0 : ℤ) : ℝ)
        rw [FoldCoordinate.turnInv, neg_sub]; simp
      rw [← A.map_comp]
      refine C.act_incl hlp hJ₀ _ (fun t => ?_) x
      show F.turnInv (F.turn t + 1 - 1) = t
      rw [add_sub_cancel_right, F.turnInv_turn]
    · refine (hU₃r hJ₀ f₄ (-1) (fun t => F.neg_turn_add_one t) _ v).trans
        (congrArg (fun T : C.space →L[ℂ] C.space => T (U₃ v)) ?_)
      rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq hW hJ₀ _ _ (fun t => ?_) x
      show -F.turn (-F.turn (F.turn t) - 1 + 1) = F.turn t + 1 + -1
      rw [sub_add_cancel, ← F.turnInv_eq_neg_turn_neg, F.turnInv_turn]
      ring
    · rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq foldArc_length hB' _ _ (fun t => ?_) x
      show -(1 - -(-F.turn (F.turn t) - 1)) = F.straighten (1 * (1 * (t : ℝ)))
      rw [one_mul, one_mul, F.straighten_of_le
        (le_trans (show (t : ℝ) ≤ 1 / 3 from t.2.2) (by norm_num))]
      ring
  · -- a fold of the evaluation
    let f₅ : Interval.Emb BiInterval.standard.rightPart.mirrorWhite.oriented
        gluingInterval.reverse := Interval.Emb.ofFun (fun t => -F.turn t - 1)
      (F.diffeo_turn.contDiff.neg.sub contDiff_const)
      (fun t _ => by
        rw [deriv_sub_const, deriv.fun_neg]
        exact neg_ne_zero.2 (F.diffeo_turn.deriv_pos t).ne')
      fun t ht => by
        obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ t ∧ t ≤ - -(1 / 3) := ht
        rw [F.turn_eq_sub (by linarith) (by linarith)]
        constructor <;> norm_num [gluingInterval, Interval.reverse] <;> linarith
    refine ⟨A.map f₅ u, fun v => ?_, ?_⟩
    · refine (hU₃r hJ₀ f₄ (-1) (fun t => F.neg_turn_add_one t) _ v).trans
        (congrArg (fun T : C.space →L[ℂ] C.space => T (U₃ v)) ?_)
      rw [← A.map_comp]
      refine C.act_incl hmw hJ₀ _ (fun t => ?_) u
      show -F.turn (-F.turn t - 1 + 1) = t
      rw [sub_add_cancel, ← F.turnInv_eq_neg_turn_neg, F.turnInv_turn]
    · rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq foldArc_length hB' _ _ (fun t => ?_) u
      show -(1 - -(-F.turn t - 1)) = F.straighten (1 * (1 * (t : ℝ) + 2 / 3))
      obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (t : ℝ) ∧ (t : ℝ) ≤ - -(1 / 3) := t.2
      rw [one_mul, one_mul, F.straighten_mid (by linarith) (by linarith), add_sub_cancel_right]
      ring
  · -- the fold that is there already
    rw [← A.map_comp]
    refine (C.act_incl hmb foldArc_length _ (fun t => ?_) u).symm
    show F.straighten (1 * (1 * (t : ℝ) + 4 / 3)) = t
    obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 3 := t.2
    rw [one_mul, one_mul, F.straighten_third (by linarith) (by linarith)]
    ring
  · -- the black end
    let f₇ : Interval.Emb BiInterval.standard.rightPart.oriented gluingInterval :=
      Interval.Emb.ofFun (fun t => 1 - F.turnInv t)
        (contDiff_const.sub F.diffeo_turnInv.contDiff)
        (fun t _ => by
          rw [deriv_const_sub]
          exact neg_ne_zero.2 (F.diffeo_turnInv.deriv_pos t).ne')
        fun t ht => by
          have a := hmono' (show -(1 / 3) ≤ t from ht.1)
          have b := hmono' (show t ≤ 7 / 3 from
            le_trans (show t ≤ 1 from ht.2) (by norm_num))
          rw [i₁] at a
          rw [i₂] at b
          constructor <;> norm_num [gluingInterval] <;> linarith
    let f₈ : Interval.Emb gluingInterval J₁ :=
      Interval.Emb.ofFun (fun t => F.turn (1 - t))
        (F.diffeo_turn.contDiff.comp (contDiff_const.sub contDiff_id))
        (fun t _ => by
          rw [deriv_comp_const_sub]
          exact neg_ne_zero.2 (F.diffeo_turn.deriv_pos _).ne')
        fun t ht => by
          obtain ⟨h₁, h₂⟩ : (-2 / 3 : ℝ) ≤ t ∧ t ≤ 2 / 3 := ht
          refine ⟨t₁.symm.trans_le (hmono (by linarith)), ?_⟩
          exact (hmono (by linarith)).trans_eq t₂
    refine ⟨A.map f₇ y, fun v => ?_, ?_⟩
    · refine (hU₄r hJ₁ f₈ 0 (fun t => ?_) _ v).trans (
      congrArg (fun T : C.space →L[ℂ] C.space => T (U₄ v)) ?_)
      · show F.turn (1 - t) =
          0 - F.toFun (2 - (2 - (2 - F.invFun (1 - t)))) + 4 * ((0 : ℤ) : ℝ)
        rw [sub_sub_cancel, FoldCoordinate.turn]
        simp
      rw [← A.map_comp]
      refine C.act_incl hrp hJ₁ _ (fun t => ?_) y
      show F.turn (1 - (1 - F.turnInv t)) = t
      rw [sub_sub_cancel, F.turn_turnInv]
    · rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq foldArc_length hB _ _ (fun t => ?_) y
      show 1 - (1 - F.turnInv t) = F.straighten (1 * (1 * (t : ℝ) + 2))
      have h₁ : -(1 / 3) ≤ (t : ℝ) := t.2.1
      rw [one_mul, one_mul, F.straighten_of_ge (by linarith), sub_sub_cancel,
        add_sub_cancel_right]

end Net.CircleRep

end ConformalNet
