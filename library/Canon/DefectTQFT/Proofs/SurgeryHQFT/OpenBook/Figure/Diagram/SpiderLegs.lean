/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderSqueeze
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Place
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegPath

/-!
# The legs of a squeezed spider

A spider reads the model with reordered vertices, straightened and squeezed.  Outside the middle
a reordered leg is its share times the middle of a face, so squeezed it stays on that ray, and
its share grows.  The middle parts of the legs and the coupon lie in a ball around the centre,
where the squeeze scales, and there the height of the model is only scaled.  A straightening near
the identity changes the legs only outside the squeeze, so the vertical coordinate of a squeezed
straightened leg is strictly monotone outside the middle.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.legShare`: the share of a leg outside the middle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.squeezedShare`: the share after the squeeze.

## Main results

* `Cell.squeezeTo_slot_leg`, `Cell.deriv_squeezedShare_pos`: the outer part of a squeezed leg.
* `Cell.squeezeTo_straighten_leg_inner`, `Cell.height_squeezeTo_leg_inner`: the middle part.
* `Cell.squeezeTo_straighten_square`: the coupon.
* `Cell.straighten_leg_near_end`: a straightened leg next to its face.
* `Cell.deriv_squeezeTo_straighten_leg_pos`: the vertical coordinate outside the middle.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex leg height isUpper)
open MoveBall (squeezeTo rateTo radiusSq squeezeInnerSq squeezeOuterSq baryRate solid)

variable (σ : Equiv.Perm (Fin 4)) (j : Fin 4)

/-! ### The reordered model -/

theorem slot_smul (c : ℝ) (w : ℝ × ℝ × ℝ) : slot σ (c • w) = c • slot σ w :=
  DualModel.bary_injective (funext fun a => by simp [bary_slot, MoveBall.bary_smul])

/-- Reordering takes the middle of a face to that of a face. -/
theorem slot_leg_one : slot σ (leg j 1) = leg (σ.symm j) 1 :=
  DualModel.bary_injective (funext fun a => by
    rw [bary_slot, ← one_smul ℝ (leg j 1), ← one_smul ℝ (leg (σ.symm j) 1)]
    simp only [MoveBall.bary_smul_leg_one, Equiv.eq_symm_apply])

theorem radiusSq_eq_baryRate (w : ℝ × ℝ × ℝ) :
    radiusSq w = 2 * ∑ a, baryRate a w ^ 2 + 2 * (baryRate 0 w + baryRate 2 w) ^ 2 := by
  simp [radiusSq, Fin.sum_univ_four, baryRate, bary]
  ring

theorem radiusSq_slot (w : ℝ × ℝ × ℝ) : radiusSq (slot σ w) =
    2 * ∑ a, baryRate a w ^ 2 + 2 * (baryRate (σ 0) w + baryRate (σ 2) w) ^ 2 := by
  rw [radiusSq_eq_baryRate, ← Equiv.sum_comp σ fun a => baryRate a w ^ 2]
  simp [baryRate, bary_slot]

/-- Reordering at most doubles the square of the distance from the centre. -/
theorem radiusSq_slot_le (w : ℝ × ℝ × ℝ) : radiusSq (slot σ w) ≤ 2 * radiusSq w := by
  rw [radiusSq_slot, radiusSq_eq_baryRate w, ← Equiv.sum_comp σ fun a => baryRate a w ^ 2,
    Fin.sum_univ_four]
  have hsum : baryRate (σ 0) w + baryRate (σ 2) w = -(baryRate (σ 1) w + baryRate (σ 3) w) := by
    have h := (Equiv.sum_comp σ (bary w)).trans (DualModel.sum_bary w)
    simp only [baryRate, Fin.sum_univ_four] at h ⊢
    linarith
  have hsq : (baryRate (σ 0) w + baryRate (σ 2) w) ^ 2 =
      (baryRate (σ 1) w + baryRate (σ 3) w) ^ 2 := by rw [hsum, neg_sq]
  nlinarith [sq_nonneg (baryRate (σ 1) w - baryRate (σ 3) w),
    sq_nonneg (baryRate (σ 0) w - baryRate (σ 2) w),
    sq_nonneg (baryRate 0 w + baryRate 2 w)]

/-! ### The share of a leg -/

/-- The share of a leg at `t` outside the middle. -/
def legShare (t : ℝ) : ℝ :=
  3 / 20 + 17 / 20 * t

theorem legShare_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : legShare t ∈ Icc (0 : ℝ) 1 := by
  constructor <;> simp only [legShare] <;> linarith [ht.1, ht.2]

theorem hasDerivAt_legShare (t : ℝ) : HasDerivAt legShare (17 / 20) t :=
  (((hasDerivAt_id t).const_mul (17 / 20 : ℝ)).const_add (3 / 20 : ℝ)).congr_deriv (mul_one _)

/-- **Outside the middle a leg runs straight from the centre.** -/
theorem leg_eq_legShare_smul {t : ℝ} (ht : 12 / 17 ≤ t) :
    leg j t = legShare t • leg j 1 := by
  have h : ∀ u : ℝ, 12 / 17 ≤ u → leg j u = (1 / 20 + 17 / 60 * u) •
      (if isUpper j then (DualModel.side j, 0, 1) else (0, DualModel.side j, -1) : ℝ × ℝ × ℝ) := by
    intro u hu
    have hd := DualModel.abs_height (j := j) (show 0 ≤ u by linarith)
    rw [leg, DualModel.radius_eq_abs (by rw [hd]; linarith), hd]
    cases hup : isUpper j <;> simp only [DualModel.turn, height, hup, outward]
    · rw [DualModel.angle_eq_zero (by simp; linarith)]
      simp; ring
    · rw [DualModel.angle_eq_quarter (by simp; linarith)]
      simp; ring
  rw [h t ht, h 1 (by norm_num), smul_smul]
  congr 1
  simp only [legShare]
  ring

/-- **A reordered leg outside the middle** runs straight to the middle of a face. -/
theorem slot_leg {t : ℝ} (ht : 12 / 17 ≤ t) :
    slot σ (leg j t) = legShare t • leg (σ.symm j) 1 := by
  rw [leg_eq_legShare_smul j ht, slot_smul, slot_leg_one]

theorem slot_leg_eq_leg {t : ℝ} (ht : 12 / 17 ≤ t) : slot σ (leg j t) = leg (σ.symm j) t := by
  rw [slot_leg σ j ht, leg_eq_legShare_smul _ ht]

theorem radiusSq_smul_leg_one (c : ℝ) : radiusSq (c • leg j 1) = c ^ 2 * (2 / 9) := by
  rw [← MoveBall.radiusSq_leg_one j]
  simp [radiusSq]
  ring

/-- The share of a leg after the squeeze by the factor `l`. -/
def squeezedShare (l t : ℝ) : ℝ :=
  rateTo l 1 (legShare t ^ 2 * (2 / 9)) * legShare t

/-- **A squeezed reordered leg outside the middle** stays on its ray. -/
theorem squeezeTo_slot_leg (l : ℝ) {t : ℝ} (ht : 12 / 17 ≤ t) :
    squeezeTo l 1 (slot σ (leg j t)) = squeezedShare l t • leg (σ.symm j) 1 := by
  rw [squeezeTo, slot_leg σ j ht, radiusSq_smul_leg_one, smul_smul]
  rfl

theorem differentiableAt_squeezedShare (l t : ℝ) :
    DifferentiableAt ℝ (squeezedShare l) t := by
  have h : ContDiff ℝ ∞ (squeezedShare l) := by
    unfold squeezedShare rateTo legShare
    exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub
      (MoveBall.contDiff_squeezeRate.comp (by fun_prop)))))).mul (by fun_prop)
  exact h.differentiable (by simp) t

/-- **The share after the squeeze grows.** -/
theorem deriv_squeezedShare_pos {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 < legShare t) : 0 < deriv (squeezedShare l) t := by
  have hg : ContDiff ℝ ∞ (rateTo l 1) := by
    unfold rateTo
    exact contDiff_const.sub (contDiff_const.mul
      (contDiff_const.mul (contDiff_const.sub
        (MoveBall.contDiff_squeezeRate.comp (contDiff_const.mul contDiff_id)))))
  have h := ((hg.differentiable (by simp) (legShare t ^ 2 * (2 / 9))).hasDerivAt.comp t
    (((hasDerivAt_legShare t).fun_pow 2).mul_const (2 / 9 : ℝ))).mul (hasDerivAt_legShare t)
  rw [show squeezedShare l = (rateTo l 1 ∘ fun x => legShare x ^ 2 * (2 / 9)) * legShare from rfl,
    h.deriv]
  have hd : 0 ≤ deriv (rateTo l 1) (legShare t ^ 2 * (2 / 9)) :=
    (MoveBall.monotone_rateTo hl.2 zero_le_one).deriv_nonneg
  have hr := hl.1.trans_le (MoveBall.rateTo_mem hl ⟨zero_le_one, le_rfl⟩
    (legShare t ^ 2 * (2 / 9))).1
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos hr (by norm_num))
  exact mul_nonneg (mul_nonneg hd (by positivity)) ht.le

/-- At the share `19 / 20` a leg has left the squeeze. -/
theorem squeezedShare_eq_legShare (l : ℝ) {t : ℝ} (ht : 19 / 20 ≤ legShare t) :
    squeezedShare l t = legShare t := by
  have h : squeezeOuterSq ≤ radiusSq (legShare t • leg 0 1) := by
    rw [radiusSq_smul_leg_one]
    have := pow_le_pow_left₀ (by norm_num) ht 2
    norm_num [squeezeOuterSq, MoveBall.outerRadiusSq] at this ⊢
    linarith
  have e := MoveBall.squeezeTo_eq_self l 1 h
  rw [squeezeTo, radiusSq_smul_leg_one, smul_smul] at e
  refine smul_left_injective ℝ (fun h0 => ?_) e
  have h' := MoveBall.radiusSq_leg_one 0
  norm_num [h0, radiusSq] at h'

/-! ### The middle -/

/-- **The middle part of a reordered leg** is where the squeeze scales. -/
theorem radiusSq_slot_leg_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    radiusSq (slot σ (leg j t)) ≤ squeezeInnerSq := by
  set z := height j t with hz
  have hz3 : |z| ≤ 3 / 10 := by rw [hz, DualModel.abs_height ht.1]; linarith [ht.2]
  have hs := DualModel.abs_side j
  have hi : (9 / 50 : ℝ) ≤ squeezeInnerSq := by
    norm_num [squeezeInnerSq, MoveBall.innerRadiusSq]
  rcases le_or_gt |z| (1 / 5) with h | h
  · refine (radiusSq_slot_le σ _).trans ?_
    have e : radiusSq (leg j t) = DualModel.radius z ^ 2 + z ^ 2 := by
      have hside : DualModel.side j ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      simp only [radiusSq, leg, DualModel.turn, ← hz]
      linear_combination (DualModel.radius z ^ 2) * hside +
        (DualModel.side j * DualModel.radius z) ^ 2 *
          Real.sin_sq_add_cos_sq (DualModel.angle z)
    rw [e, DualModel.radius_eq_tenth h]
    nlinarith [abs_le.1 h]
  · obtain ⟨r, hr, hcases⟩ : ∃ r : ℝ, |r| ≤ |z| ∧
        (leg j t = (0, r, z) ∨ leg j t = (r, 0, z)) := by
      refine ⟨DualModel.side j * DualModel.radius z, ?_, ?_⟩
      · rw [abs_mul, hs, one_mul, abs_of_pos (DualModel.radius_pos z)]
        exact (DualModel.tenth_le_radius z).2.trans (max_le (by linarith) le_rfl)
      · rcases lt_abs.1 h with h' | h'
        · refine Or.inr ?_
          rw [leg, ← hz, DualModel.turn, DualModel.angle_eq_quarter h'.le]
          simp
        · refine Or.inl ?_
          rw [leg, ← hz, DualModel.turn, DualModel.angle_eq_zero (by linarith)]
          simp
    have hrz : r ^ 2 ≤ z ^ 2 := sq_le_sq.2 hr
    have hz2 : z ^ 2 ≤ 9 / 100 := by nlinarith [abs_le.1 hz3]
    have hne : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    rw [radiusSq_slot]
    refine le_trans ?_ hi
    generalize σ 0 = a at hne ⊢
    generalize σ 2 = b at hne ⊢
    rcases hcases with e | e <;> rw [e] <;> fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hne
      | (simp [Fin.sum_univ_four, baryRate, bary]; nlinarith)

/-- The coupon, reordered. -/
theorem radiusSq_slot_square_le {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    radiusSq (slot σ (DualModel.square q)) ≤ squeezeInnerSq := by
  refine le_trans ?_ (show (29 / 160 : ℝ) ≤ squeezeInnerSq by
    norm_num [squeezeInnerSq, MoveBall.innerRadiusSq])
  set x := 3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2) with hxdef
  set z := (q.2 - 1 / 2) / 10 with hzdef
  have hx : x ^ 2 ≤ 9 / 200 := by
    rw [hxdef, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    nlinarith [hq.1.1, hq.1.2]
  have hz : z ^ 2 ≤ 1 / 400 := by
    rw [hzdef]
    nlinarith [hq.2.1, hq.2.2]
  have hne : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  rw [radiusSq_slot, show DualModel.square q = (x, x, z) from rfl]
  generalize σ 0 = a at hne ⊢
  generalize σ 2 = b at hne ⊢
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hne
    | (simp [Fin.sum_univ_four, baryRate, bary]; nlinarith)

/-- A squeeze at full proportion scales the middle part of a leg. -/
theorem squeezeTo_slot_leg_inner (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    squeezeTo l 1 (slot σ (leg j t)) = l • slot σ (leg j t) := by
  rw [MoveBall.squeezeTo_of_inner l 1 (radiusSq_slot_leg_le σ j ht)]
  ring_nf

/-! ### After a straightening -/

variable {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ}

/-- The middle part of a leg keeps its distance from the faces. -/
theorem le_bary_leg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) (i : Fin 4) :
    1 / 400 ≤ bary (leg j t) i := by
  rcases eq_or_ne i j with rfl | hij
  · rcases lt_or_ge t (4 / 5) with h | h
    · by_contra! hlt
      exact h.not_ge
        (MoveBall.four_fifths_le_of_bary_leg_le ⟨ht.1, by linarith⟩ hlt.le)
    · rw [leg_eq_legShare_smul i (by linarith), MoveBall.bary_smul_leg_one, if_pos rfl]
      simp only [legShare]
      linarith [ht.2]
  · linarith [DualModel.tenth_le_bary_leg hij (t := t) ⟨ht.1, by linarith [ht.2]⟩]

/-- A straightening fixes the middle part of a reordered leg, and the squeeze scales it. -/
theorem squeezeTo_straighten_leg_inner (hid : ∀ w, (∀ i, ε ≤ bary w i) → S w = w)
    (hε : ε ≤ 1 / 400) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    squeezeTo l 1 (S (slot σ (leg j t))) = l • slot σ (leg j t) := by
  rw [hid _ fun i => ?_, squeezeTo_slot_leg_inner σ j l ht]
  rw [bary_slot]
  exact hε.trans (le_bary_leg j ht _)

/-- A straightening fixes the reordered coupon. -/
theorem straighten_square (hid : ∀ w, (∀ i, ε ≤ bary w i) → S w = w) (hε : ε ≤ 1 / 400)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    S (slot σ (DualModel.square q)) = slot σ (DualModel.square q) := by
  refine hid _ fun i => ?_
  rw [bary_slot]
  linarith [DualModel.tenth_le_bary_square (σ i) hq]

/-- **The squeeze scales the reordered coupon.** -/
theorem squeezeTo_straighten_square (hid : ∀ w, (∀ i, ε ≤ bary w i) → S w = w) (hε : ε ≤ 1 / 400)
    (l : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squeezeTo l 1 (S (slot σ (DualModel.square q))) = l • slot σ (DualModel.square q) := by
  rw [straighten_square σ hid hε hq,
    MoveBall.squeezeTo_of_inner l 1 (radiusSq_slot_square_le σ hq)]
  ring_nf

/-- **In the middle the height of the model is only scaled**, so it is strictly monotone. -/
theorem height_squeezeTo_leg_inner (hid : ∀ w, (∀ i, ε ≤ bary w i) → S w = w)
    (hε : ε ≤ 1 / 400) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    (slot σ.symm (squeezeTo l 1 (S (slot σ (leg j t))))).2.2 = l * height j t := by
  have hs : slot σ.symm (slot σ (leg j t)) = leg j t :=
    DualModel.bary_injective (funext fun a => by simp [bary_slot])
  rw [squeezeTo_straighten_leg_inner σ j hid hε l ht, slot_smul, hs]
  rfl

/-- **Next to its face a straightened leg** is near the middle of the face and out of the
squeeze. -/
theorem straighten_leg_near_end (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ ε) (hε : ε ≤ 1 / 400)
    {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) 1) (hs : 1 - 4 * ε ≤ legShare t) :
    ‖S (slot σ (leg j t)) - leg (σ.symm j) 1‖ ≤ 3 * ε ∧
      squeezeOuterSq < radiusSq (S (slot σ (leg j t))) := by
  set i := σ.symm j
  set c := legShare t
  have hc := legShare_mem (t := t) ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rw [slot_leg σ j ht.1]
  have h := hnear _ (MoveBall.smul_leg_one_mem i hc)
  set v := S (c • leg i 1)
  obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.1 h
  obtain ⟨h₂, h₃⟩ := norm_prod_le_iff.1 h₂
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Real.norm_eq_abs, abs_le] at h₁ h₂ h₃
  rw [MoveBall.leg_one_eq] at h₁ h₂ h₃ ⊢
  clear_value i
  refine ⟨?_, ?_⟩
  · simp only [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp [vertex] at h₁ h₂ h₃ ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc.2]
  · have key : ∀ a : ℝ, 129 / 400 ≤ a → 129 / 400 * (129 / 400) ≤ a * a := fun a ha =>
      mul_self_le_mul_self (by norm_num) ha
    simp only [squeezeOuterSq, MoveBall.outerRadiusSq, radiusSq]
    fin_cases i <;> simp [vertex] at h₁ h₂ h₃ <;>
      nlinarith [key |v.1|, key |v.2.1|, key |v.2.2|, sq_abs v.1, sq_abs v.2.1, sq_abs v.2.2,
        le_abs_self v.1, neg_abs_le v.1, le_abs_self v.2.1, neg_abs_le v.2.1,
        le_abs_self v.2.2, neg_abs_le v.2.2]

/-- **Outside the middle the vertical coordinate of a squeezed straightened leg** is strictly
monotone, towards the side of its face. -/
theorem deriv_squeezeTo_straighten_leg_pos (hS : ContDiff ℝ ∞ S)
    (hid : ∀ w, (∀ i, ε ≤ bary w i) → S w = w) (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ ε)
    (hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => (S (leg i x)).2.2) t ≠ 0)
    (hε : ε ≤ 1 / 400) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioc (12 / 17 : ℝ) 1) :
    0 < outward (isUpper (σ.symm j)) *
      deriv (fun x => (squeezeTo l 1 (S (slot σ (leg j x)))).2.2) t := by
  set i := σ.symm j
  set o := outward (isUpper i)
  have ho : o * o = 1 := by simp [o]; cases isUpper i <;> simp [outward]
  have hz : (leg i 1).2.2 = o / 3 := by rw [DualModel.leg_snd_snd, height]; ring
  have hev : ∀ᶠ x in 𝓝 t, (12 / 17 : ℝ) ≤ x :=
    eventually_of_mem (Ioi_mem_nhds ht.1) fun x hx => le_of_lt hx
  rcases lt_or_ge (legShare t) (1 - 4 * ε) with hc | hc
  · have hw : ∀ᶠ x in 𝓝 t, legShare x < 1 - 4 * ε :=
      (hasDerivAt_legShare t).continuousAt.eventually (gt_mem_nhds hc)
    have e : (fun x => (squeezeTo l 1 (S (slot σ (leg j x)))).2.2) =ᶠ[𝓝 t]
        fun x => squeezedShare l x * (o / 3) := by
      filter_upwards [hev, hw] with x hx hx'
      rw [hid _ fun a => ?_, squeezeTo_slot_leg σ j l hx, Prod.smul_snd, Prod.smul_snd, hz]
      · rfl
      · have h0 : 0 ≤ legShare x := by simp only [legShare]; linarith
        rw [slot_leg σ j hx, MoveBall.bary_smul_leg_one]
        split <;> linarith
    rw [e.deriv_eq, deriv_mul_const (differentiableAt_squeezedShare l t), ← mul_assoc,
      mul_comm o, mul_assoc, ← mul_div_assoc, ho]
    exact mul_pos (deriv_squeezedShare_pos hl (by simp only [legShare]; linarith [ht.1]))
      (by norm_num)
  · obtain ⟨-, hout⟩ := straighten_leg_near_end σ j hnear hε ⟨ht.1.le, ht.2⟩ hc
    have hcont : Continuous fun x => radiusSq (S (slot σ (leg j x))) :=
      MoveBall.contDiff_radiusSq.continuous.comp (hS.continuous.comp
        ((contDiff_slot σ).continuous.comp (DualModel.contDiff_leg j).continuous))
    have e : (fun x => (squeezeTo l 1 (S (slot σ (leg j x)))).2.2) =ᶠ[𝓝 t]
        fun x => (S (leg i x)).2.2 := by
      filter_upwards [hev, hcont.continuousAt.eventually (lt_mem_nhds hout)] with x hx hx'
      rw [MoveBall.squeezeTo_eq_self l 1 hx'.le, slot_leg_eq_leg σ j hx]
    rw [e.deriv_eq]
    -- the sign is that of the place `4 / 5`, where nothing has moved
    set f := fun x => (S (leg i x)).2.2
    have hf : ContDiff ℝ ∞ f :=
      contDiff_snd.comp (contDiff_snd.comp (hS.comp (DualModel.contDiff_leg i)))
    have hd : Continuous fun x => o * deriv f x :=
      continuous_const.mul (hf.continuous_deriv (by simp))
    have h₀ : 0 < o * deriv f (4 / 5) := by
      have e₀ : f =ᶠ[𝓝 (4 / 5 : ℝ)] fun x => height i x := by
        filter_upwards [Ioo_mem_nhds (show (12 / 17 : ℝ) < 4 / 5 by norm_num)
          (show (4 / 5 : ℝ) < 15 / 17 by norm_num)] with x hx
        show (S (leg i x)).2.2 = _
        rw [hid _ fun a => hε.trans (le_bary_leg i ⟨by linarith [hx.1], hx.2.le⟩ a)]
        rfl
      rw [e₀.deriv_eq, DualModel.deriv_height, ← mul_assoc, ho]
      norm_num
    by_contra! hle
    obtain ⟨x, hx, hx'⟩ := intermediate_value_uIcc hd.continuousOn
      (show (0 : ℝ) ∈ uIcc (o * deriv f (4 / 5)) (o * deriv f t) from
        Icc_subset_uIcc' ⟨hle, h₀.le⟩)
    refine hder i x ⟨?_, ?_⟩ ((mul_eq_zero.1 hx').resolve_left fun h => by simp [h] at ho)
    · exact le_trans (le_min (by norm_num) (by linarith [ht.1])) hx.1
    · exact hx.2.trans (max_le (by norm_num) ht.2)

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
