/-
Motions that undo turns of the circles of the slots.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CircleFamily
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.ShiftCut

/-!
# Undoing what an isotopy does on the circles of the slots

A continuous family of injective maps of the circle from the identity has a lift that increases on
each line.  Shifts of the angle by periodic amounts, given on the circles of the slots and faded out
in collars about them, are motions of the boundary of a cone keeping every slot, and the identity
when the amounts vanish.

## Main results

* `Canon.CraneYetter.exists_circleLift`: the lift;
* `Canon.CraneYetter.exists_slotMotion`: the motion undoing given shifts.
-/

open Set Function Metric
open unitInterval
open scoped Real

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- **The lift of a family of maps of the circle from the identity**, in turns. -/
theorem exists_circleLift (h : ℝ → Circle → Circle)
    (hc : Continuous fun p : ℝ × Circle => h p.1 p.2) (hi : ∀ t, Injective (h t))
    (h0 : ∀ u, h 0 u = u) :
    ∃ L : ℝ → ℝ → ℝ, (Continuous fun p : ℝ × ℝ => L p.1 p.2) ∧
      (∀ t x, Circle.exp (2 * π * L t x) = h t (Circle.exp (2 * π * x))) ∧
      (∀ x, L 0 x = x) ∧ (∀ t x, L t (x + 1) = L t x + 1) ∧ ∀ t, StrictMono (L t) := by
  obtain ⟨M, hM, hMexp⟩ := ShadowRow.exists_turns (X := ℝ × ℝ)
    (f := fun p => h p.1 (Circle.exp (2 * π * p.2))) (by fun_prop)
  have hzero : ∀ x, M (0, x) - x = M (0, 0) := fun x => by
    have := ShadowRow.sub_eq_sub_of_exp_turns_eq (f := fun x => M (0, x)) (g := id) (by fun_prop)
      continuous_id (fun x => by rw [hMexp, h0]; rfl) x 0
    simpa using this
  have hk : Circle.exp (2 * π * M (0, 0)) = 1 := by
    rw [hMexp, h0]; simp
  set L : ℝ → ℝ → ℝ := fun t x => M (t, x) - M (0, 0)
  have hexp : ∀ t x, Circle.exp (2 * π * L t x) = h t (Circle.exp (2 * π * x)) := fun t x => by
    rw [show 2 * π * L t x = 2 * π * M (t, x) + -(2 * π * M (0, 0)) by simp only [L]; ring,
      Circle.exp_add, Circle.exp_neg, hk, inv_one, mul_one, hMexp]
  have hL : Continuous fun p : ℝ × ℝ => L p.1 p.2 := hM.sub continuous_const
  have hone : ∀ t x, L t (x + 1) = L t x + 1 := fun t x => by
    have := ShadowRow.sub_eq_sub_of_exp_turns_eq (f := fun p : ℝ × ℝ => L p.1 (p.2 + 1))
      (g := fun p : ℝ × ℝ => L p.1 p.2) (by fun_prop) hL
      (fun p => by rw [hexp, hexp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
      (t, x) (0, 0)
    simp only [L, zero_add] at this ⊢
    linarith [hzero 1]
  refine ⟨L, hL, hexp, fun x => by simp only [L]; linarith [hzero x], hone, fun t => ?_⟩
  obtain ⟨-, h2⟩ := ShadowRow.strictMono_mul_turns (hi t) (l := L t)
    (hL.comp (continuous_const.prodMk continuous_id)) (hexp t) (d := 1)
    (fun x => by rw [hone]; simp)
  simpa using h2

/-- The share of a collar about the circle of radius `4`. -/
def collarShare (r : ℝ) : ℝ := unitClamp (2 - |r - 4|)

theorem collarShare_four : collarShare 4 = 1 := unitClamp_of_one_le (by norm_num)

theorem collarShare_eq_zero {r : ℝ} (h : 2 ≤ |r - 4|) : collarShare r = 0 :=
  unitClamp_of_nonpos (by linarith)

/-- An amount periodic in turns is a continuous function of the point of the circle. -/
theorem exists_turnAmount {a : I → ℝ → ℝ} (hc : Continuous fun q : I × ℝ => a q.1 q.2)
    (hper : ∀ t, Periodic (a t) 1) :
    ∃ A : I × Circle → ℝ, Continuous A ∧ ∀ t x, A (t, Circle.exp (2 * π * x)) = a t x := by
  set A : I × Circle → ℝ := fun q => a q.1 (Complex.arg (q.2 : ℂ) / (2 * π))
  have hA : ∀ t x, A (t, Circle.exp (2 * π * x)) = a t x := fun t x => by
    obtain ⟨k, hk⟩ := ShadowRow.exists_int_of_exp_turns_eq
      (x := Complex.arg (Circle.exp (2 * π * x) : ℂ) / (2 * π)) (y := x) (by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
    have h := (hper t).int_mul k x
    rw [mul_one, ← hk] at h
    exact h
  refine ⟨A, ?_, hA⟩
  set q : I × ℝ → I × Circle := Prod.map id fun x => Circle.exp (2 * π * x)
  have hq : Topology.IsQuotientMap q := by
    refine IsOpenMap.isQuotientMap ?_ (by fun_prop) ?_
    · exact IsOpenMap.id.prodMap (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap)
    · rintro ⟨t, u⟩
      obtain ⟨x, hx⟩ := ShadowRow.exists_exp_turns u
      exact ⟨(t, x), Prod.ext rfl hx⟩
  rw [hq.continuous_iff]
  exact hc.congr fun p => (hA p.1 p.2).symm

/-- **A shift along the circle about a point**, faded out in a collar. -/
theorem exists_collarShift (c : ℂ) {a : I → ℝ → ℝ}
    (hc : Continuous fun q : I × ℝ => a q.1 q.2) (hper : ∀ t, Periodic (a t) 1)
    (hmono : ∀ t, StrictMono fun x => x + a t x) :
    ∃ Q : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => Q q.1 q.2) ∧
      (∀ t, a t = 0 → Q t = 1) ∧ (∀ t w, ‖Q t w - c‖ = ‖w - c‖) ∧
      (∀ t w, 6 ≤ ‖w - c‖ → Q t w = w) ∧
      ∀ t x, Q t (c + 4 * (Circle.exp (2 * π * x) : ℂ)) =
        c + 4 * (Circle.exp (2 * π * (x + a t x)) : ℂ) := by
  obtain ⟨A, hAc, hA⟩ := exists_turnAmount hc hper
  set G : I → ℝ → ℝ := fun t φ => -(2 * π * a t (1 / 4 - φ / (2 * π)))
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hGper : ∀ t, Periodic (G t) (2 * π) := fun t φ => by
    simp only [G]
    rw [add_div, div_self hπ.ne', ← sub_sub, (hper t).sub_eq]
  have hGc : ∀ t, Continuous (G t) := fun t => by
    have h : Continuous (a t) := hc.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hGm : ∀ t r, StrictMono fun φ => φ + collarShare r * G t φ := fun t r φ φ' hφ => by
    have hx : 1 / 4 - φ' / (2 * π) < 1 / 4 - φ / (2 * π) := by
      linarith [div_lt_div_of_pos_right hφ hπ]
    have h1 := hmono t hx
    obtain ⟨s0, s1⟩ := unitClamp_mem (2 - |r - 4|)
    have e : ∀ ψ : ℝ, ψ + collarShare r * G t ψ = π / 2 - 2 * π *
        ((1 - collarShare r) * (1 / 4 - ψ / (2 * π)) + collarShare r *
          (1 / 4 - ψ / (2 * π) + a t (1 / 4 - ψ / (2 * π)))) := fun ψ => by
      simp only [G]
      field_simp
      ring
    show φ + collarShare r * G t φ < φ' + collarShare r * G t φ'
    rw [e, e]
    refine sub_lt_sub_left (mul_lt_mul_of_pos_left ?_ hπ) _
    rcases s0.eq_or_lt with h0 | h0
    · simp only [collarShare, ← h0]
      linarith
    · refine add_lt_add_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h1 h0)
      exact mul_le_mul_of_nonneg_left hx.le (by simp only [collarShare]; linarith)
  have hχ : Continuous collarShare := by unfold collarShare; fun_prop
  choose S hS using fun t => exists_homeomorph_angleShift (hGper t) (hGm t) (hGc t) hχ
  have hsmall : ∀ t w, 2 ≤ |‖w‖ - 4| → S t w = w := fun t w h => by
    rw [hS, angleShift, collarShare_eq_zero h]
    simp
  have hform : ∀ t w, w ≠ 0 → S t w = w * Complex.exp
      ((2 * π * (collarShare ‖w‖ * A (t, (Complex.arg w : Real.Angle).toCircle)) : ℝ) *
        Complex.I) := fun t w hw => by
    have hu : (Complex.arg w : Real.Angle).toCircle =
        Circle.exp (2 * π * (1 / 4 - topAngle w / (2 * π))) := by
      rw [← Real.Angle.toCircle_coe]
      congr 1
      rw [show 2 * π * (1 / 4 - topAngle w / (2 * π)) = π / 2 + Complex.arg (w * -Complex.I) by
          rw [topAngle]; field_simp; ring, Real.Angle.coe_add,
        Complex.arg_mul_coe_angle hw (neg_ne_zero.2 Complex.I_ne_zero), Complex.arg_neg_I]
      rw [add_left_comm, ← Real.Angle.coe_add, add_neg_cancel, Real.Angle.coe_zero, add_zero]
    rw [hu, hA, hS, angleShift]
    congr 3
    simp only [G]
    ring_nf
  have hSc : Continuous fun q : I × ℂ => S q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨t, w⟩ := q
    rcases eq_or_ne w 0 with rfl | hw
    · refine continuousAt_snd.congr ?_
      filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
        (show (t, (0 : ℂ)).2 ∈ ball (0 : ℂ) 2 from mem_ball_self two_pos)] with q hq
      refine (hsmall q.1 q.2 ?_).symm
      have := mem_ball_zero_iff.1 hq
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have ha : ContinuousAt (((↑) ∘ Complex.arg : ℂ → Real.Angle) ∘
          (Prod.snd : I × ℂ → ℂ)) (t, w) :=
        ContinuousAt.comp (f := (Prod.snd : I × ℂ → ℂ)) (x := (t, w))
          (Complex.continuousAt_arg_coe_angle hw) continuousAt_snd
      have hu : ContinuousAt (fun q : I × ℂ => (Complex.arg q.2 : Real.Angle).toCircle) (t, w) :=
        (show Continuous Real.Angle.toCircle from
          Circle.exp.continuous.quotient_liftOn' _).continuousAt.comp ha
      have h1 : ContinuousAt
          (fun q : I × ℂ => A (q.1, (Complex.arg q.2 : Real.Angle).toCircle)) (t, w) :=
        hAc.continuousAt.comp (continuousAt_fst.prodMk hu)
      have h2 : ContinuousAt (fun q : I × ℂ => q.2 * Complex.exp
          ((2 * π * (collarShare ‖q.2‖ * A (q.1, (Complex.arg q.2 : Real.Angle).toCircle)) : ℝ) *
            Complex.I)) (t, w) := by fun_prop
      refine h2.congr ?_
      filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
        (show (t, w).2 ∈ ({0} : Set ℂ)ᶜ from hw)] with q hq
      exact (hform q.1 q.2 hq).symm
  let Q : I → ℂ ≃ₜ ℂ := fun t =>
    (Homeomorph.subRight c).trans ((S t).trans (Homeomorph.addLeft c))
  have hQ : ∀ t w, Q t w = c + S t (w - c) := fun _ _ => rfl
  refine ⟨Q, ?_, fun t ht => ?_, fun t w => ?_, fun t w hw => ?_, fun t x => ?_⟩
  · simp only [hQ]
    exact continuous_const.add
      (hSc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  · refine Homeomorph.ext fun w => ?_
    rw [hQ, hS, angleShift]
    simp [G, ht]
  · rw [hQ, add_sub_cancel_left, hS, norm_angleShift]
  · rw [hQ, hsmall t _ (by rw [abs_of_nonneg (by linarith)]; linarith), add_sub_cancel]
  · have e : ∀ y : ℝ, 4 * (Circle.exp (2 * π * y) : ℂ) = Complex.I *
        (((4 : ℝ) : ℂ) * Complex.exp ((-(π / 2 - 2 * π * y) : ℝ) * Complex.I)) := fun y => by
      rw [show ((-(π / 2 - 2 * π * y) : ℝ) : ℂ) * Complex.I =
          ((2 * π * y : ℝ) : ℂ) * Complex.I + -((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Circle.coe_exp]
      push_cast
      rw [show -((π : ℂ) / 2) * Complex.I = -((π : ℂ) / 2 * Complex.I) by ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hQ, add_sub_cancel_left, e, hS, angleShift_eq (hGper t) four_pos, collarShare_four, e]
    congr 5
    simp only [G]
    rw [show 1 / 4 - (π / 2 - 2 * π * x) / (2 * π) = x by field_simp; ring]
    push_cast
    ring

/-- The centres of the slots are far apart. -/
theorem norm_slotCentre_sub {m j : Fin 4} (h : m ≠ j) : 13 ≤ ‖slotCentre m - slotCentre j‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, ← slotTop_re, ← slotTop_re]
  fin_cases m <;> fin_cases j <;> simp [slotTop] at h ⊢ <;> norm_num

/-- A motion fixing what is far from one centre fixes the other discs. -/
theorem eq_self_of_collar {Q : ℂ ≃ₜ ℂ} {j m : Fin 4} (hj : j ≠ m)
    (hfix : ∀ w, 6 ≤ ‖w - slotCentre j‖ → Q w = w) {e : ℂ} (he : ‖e‖ ≤ 4) :
    Q (slotCentre m + e) = slotCentre m + e := by
  refine hfix _ ?_
  have h1 := norm_slotCentre_sub hj.symm
  have h2 := norm_sub_le (slotCentre m + e - slotCentre j) e
  rw [show slotCentre m + e - slotCentre j - e = slotCentre m - slotCentre j by ring] at h2
  linarith

/-- A motion of a collar moves a bounded distance. -/
theorem norm_le_of_collar {Q : ℂ ≃ₜ ℂ} {c : ℂ} (hn : ∀ w, ‖Q w - c‖ = ‖w - c‖)
    (hfix : ∀ w, 6 ≤ ‖w - c‖ → Q w = w) (w : ℂ) : ‖w‖ ≤ ‖Q w‖ + 12 := by
  rcases le_total 6 ‖w - c‖ with h | h
  · rw [hfix w h]; linarith
  · have h1 := norm_sub_norm_le w (Q w)
    have h2 := norm_sub_le (w - c) (Q w - c)
    rw [sub_sub_sub_cancel_right, hn] at h2
    linarith

/-- **The motion that undoes given shifts of the circles of the slots**, keeping every slot, and
the identity where the shifts vanish. -/
theorem exists_slotMotion {a : Fin 4 → I → ℝ → ℝ}
    (hc : ∀ m, Continuous fun q : I × ℝ => a m q.1 q.2) (hper : ∀ m t, Periodic (a m t) 1)
    (hmono : ∀ m t, StrictMono fun x => x + a m t x) :
    ∃ K : I → Shell ≃ₜ Shell, (Continuous fun q : I × Shell => K q.1 q.2) ∧
      (∀ t, (∀ m, a m t = 0) → K t = 1) ∧
      (∀ t m, KeepsSlot (shellExtend (K t)) m ∧ KeepsSlot (shellExtend (K t)⁻¹) m) ∧
      ∀ t m x, shellExtend (K t) (slotPoint m (Circle.exp (2 * π * (x + a m t x)) : ℂ), -1) =
        (slotPoint m (Circle.exp (2 * π * x) : ℂ), -1) := by
  choose Q hQc hQ1 hQn hQf hQa using fun m =>
    exists_collarShift (slotCentre m) (hc m) (hper m) (hmono m)
  set P : I → ℂ ≃ₜ ℂ := fun t => Q 0 t * (Q 1 t * (Q 2 t * Q 3 t))
  have hP : ∀ t m e, ‖e‖ ≤ 4 → P t (slotCentre m + e) = Q m t (slotCentre m + e) :=
    fun t m e he => by
    have hoff : ∀ j, j ≠ m → ∀ e, ‖e‖ ≤ 4 → Q j t (slotCentre m + e) = slotCentre m + e :=
      fun j hj e he => eq_self_of_collar hj (hQf j t) he
    obtain ⟨e', he', hq⟩ : ∃ e', ‖e'‖ ≤ 4 ∧ Q m t (slotCentre m + e) = slotCentre m + e' :=
      ⟨Q m t (slotCentre m + e) - slotCentre m, by rw [hQn]; simpa using he,
        (add_sub_cancel _ _).symm⟩
    obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by lia
    all_goals simp (disch := first | decide | assumption) only [P, Homeomorph.mul_apply, hoff, hq]
  have hcar : ∀ t, CarriesDiscs (planeLift (P t)) slotCentre slotCentre := fun t m e he => by
    constructor
    · refine ⟨Q m t (slotCentre m + e) - slotCentre m, by rw [hQn, add_sub_cancel_left], ?_⟩
      rw [planeLift_planeShell, hP t m e he, add_sub_cancel]
    · have hn : ‖(Q m t).symm (slotCentre m + e) - slotCentre m‖ = ‖e‖ := by
        rw [← hQn m t, (Q m t).apply_symm_apply, add_sub_cancel_left]
      refine ⟨(Q m t).symm (slotCentre m + e) - slotCentre m, hn, ?_⟩
      rw [planeLift_planeShell, hP t m _ (hn.trans_le he), add_sub_cancel,
        (Q m t).apply_symm_apply]
  have hPc : Continuous fun q : I × ℂ => P q.1 q.2 :=
    continuous_family_mul (F := Q 0) (G := fun t => Q 1 t * (Q 2 t * Q 3 t)) (hQc 0)
      (continuous_family_mul (F := Q 1) (G := fun t => Q 2 t * Q 3 t) (hQc 1)
        (continuous_family_mul (F := Q 2) (G := Q 3) (hQc 2) (hQc 3)))
  have hPb : ∀ t w, ‖w‖ ≤ ‖P t w‖ + 48 := fun t w => by
    simp only [P, Homeomorph.mul_apply]
    have b : ∀ j w, ‖w‖ ≤ ‖Q j t w‖ + 12 := fun j w => norm_le_of_collar (hQn j t) (hQf j t) w
    linarith [b 3 w, b 2 (Q 3 t w), b 1 (Q 2 t (Q 3 t w)), b 0 (Q 1 t (Q 2 t (Q 3 t w)))]
  have keeps : ∀ (F : Shell ≃ₜ Shell), CarriesDiscs F slotCentre slotCentre →
      ∀ m, KeepsSlot (shellExtend F) m := fun F hF m e he => by
    obtain ⟨e', hn, h⟩ := CarriesDiscs.slot (k := id) hF m he
    exact ⟨e', hn.trans_le he, fun he' => hn.trans he', h⟩
  refine ⟨fun t => (planeLift (P t))⁻¹,
    continuous_family_inv (F := fun t => planeLift (P t)) (continuous_planeLift hPc hPb),
    fun t ht => ?_, fun t m => ⟨keeps _ (hcar t).inv m, ?_⟩, fun t m x => ?_⟩
  · show (planeLift (P t))⁻¹ = 1
    simp only [P, hQ1 _ t (ht _), mul_one, planeLift_one, inv_one]
  · rw [inv_inv]
    exact keeps _ (hcar t) m
  · have hn : ∀ y : ℝ, ‖(Circle.exp y : ℂ)‖ ≤ 1 := fun y => (Circle.norm_coe _).le
    have h4 : ‖4 * (Circle.exp (2 * π * x) : ℂ)‖ ≤ 4 := by
      rw [norm_mul, Circle.norm_coe]
      norm_num
    refine ((shellExtend_of_mem _ (slotPoint_mem m (hn _)).2).trans
      (congrArg Subtype.val ((planeLift (P t)).symm_apply_eq.2 (Subtype.ext ?_)))).trans
        (planeShell_slot m (hn (2 * π * x)))
    refine (planeShell_slot m (hn (2 * π * (x + a m t x)))).symm.trans ?_
    rw [planeLift_planeShell, hP t m _ h4, hQa]

end Canon.CraneYetter

end
