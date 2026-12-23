/-
Motions of space along the lines of one direction.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Finger
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Shifts along lines

A bounded shift along the lines of one direction that changes along them more slowly than the
identity is a motion of space. So is the squeeze of a long interval of a coordinate onto a
neighbourhood of a short one that stays fixed.

## Main definitions

* `Canon.CraneYetter.squeezeBy`: how far a coordinate is squeezed.

## Main results

* `Canon.CraneYetter.exists_homeomorph_add_smul`, `exists_homeomorph_family`: the motion of a
  shift, also by stages.
-/

open Set Function

noncomputable section

namespace Canon.CraneYetter

theorem abs_unitClamp_sub_le (s t : ℝ) : |unitClamp s - unitClamp t| ≤ |s - t| := by
  refine (abs_max_sub_max_le_max 0 (min 1 s) 0 (min 1 t)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max 1 s 1 t).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem unitClamp_of_one_le {t : ℝ} (h : 1 ≤ t) : unitClamp t = 1 := by simp [unitClamp, h]

theorem unitClamp_of_nonpos {t : ℝ} (h : t ≤ 0) : unitClamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem abs_unitClamp_le (t : ℝ) : |unitClamp t| ≤ 1 :=
  abs_le.2 ⟨by linarith [(unitClamp_mem t).1], (unitClamp_mem t).2⟩

/-- A shift of the line that changes more slowly than the identity is bijective. -/
theorem bijective_id_add {f : ℝ → ℝ} {L C : ℝ} (hL : L < 1)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (hC : ∀ a, |f a| ≤ C) :
    Bijective fun a => a + f a := by
  refine ⟨fun a b e => ?_, fun v => ?_⟩
  · have h := hf a b
    rw [show f a - f b = -(a - b) by linarith, abs_neg] at h
    have h0 : |a - b| ≤ 0 := by nlinarith [abs_nonneg (a - b)]
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  · have hc : Continuous f := (LipschitzWith.of_dist_le' (f := f) (K := L) hf).continuous
    have hb := fun a => abs_le.1 (hC a)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (show v - C ≤ v + C by linarith)
      (continuous_id.add hc).continuousOn (show v ∈ Icc _ _ from
        ⟨by simp; linarith [(hb (v - C)).2], by simp; linarith [(hb (v + C)).1]⟩)
    exact ⟨a, ha⟩

/-- **The motion of a shift along the lines of a direction.** -/
theorem exists_homeomorph_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} {v : V} (hc : Continuous f) {L C : ℝ}
    (hL : L < 1) (hf : ∀ p a b, |f (p + a • v) - f (p + b • v)| ≤ L * |a - b|)
    (hC : ∀ p, |f p| ≤ C) : ∃ H : V ≃ₜ V, ∀ p, H p = p + f p • v := by
  have hline := fun p => bijective_id_add (f := fun a => f (p + a • v)) hL (hf p) fun a => hC _
  have hb : Bijective fun p => p + f p • v := by
    refine ⟨fun p q e => ?_, fun w => ?_⟩
    · dsimp only at e
      have hq : q = p + (f p - f q) • v := by
        calc q = p + f p • v - f q • v := eq_sub_of_add_eq e.symm
          _ = _ := by module
      have h := (hline p).1 (a₁ := 0) (a₂ := f p - f q) (by
        show 0 + f (p + (0 : ℝ) • v) = f p - f q + f (p + (f p - f q) • v)
        rw [← hq, zero_smul, add_zero]; ring)
      rw [hq, ← h, zero_smul, add_zero]
    · obtain ⟨a, ha⟩ := (hline w).2 0
      dsimp only at ha
      refine ⟨w + a • v, ?_⟩
      show w + a • v + f (w + a • v) • v = w
      rw [add_assoc, ← add_smul, ha, zero_smul, add_zero]
  have hcont : Continuous fun p => p + f p • v := continuous_id.add (hc.smul continuous_const)
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen hcont fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hcont.continuousOn hb.1.injOn, fun _ => rfl⟩

/-- **The motion of a shift, by stages.** -/
theorem exists_homeomorph_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} {v : V} (hc : Continuous f) {L C : ℝ}
    (hL : L < 1) (hf : ∀ p a b, |f (p + a • v) - f (p + b • v)| ≤ L * |a - b|)
    (hC : ∀ p, |f p| ≤ C) : ∃ H : ℝ → V ≃ₜ V, (Continuous fun q : ℝ × V => H q.1 q.2) ∧
      (Continuous fun q : ℝ × V => (H q.1).symm q.2) ∧
      ∀ t p, H t p = p + (unitClamp t * f p) • v := by
  have hb : ∀ (t x : ℝ), |unitClamp t * x| ≤ |x| := fun t x => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le t)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_add_smul (f := fun q : ℝ × V => unitClamp q.1 * f q.2)
    (v := ((0 : ℝ), v)) ((continuous_unitClamp.comp continuous_fst).mul (hc.comp continuous_snd))
    hL (fun q a b => by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      rw [← mul_sub]
      exact (hb _ _).trans (hf q.2 a b))
    fun q => (hb _ _).trans (hC q.2)
  have h1 : ∀ q, (Φ q).1 = q.1 := fun q => by simp [hΦ]
  have h2 : ∀ q, (Φ.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← Φ.apply_symm_apply q, h1]
  let H : ℝ → V ≃ₜ V := fun t =>
    { toFun := fun p => (Φ (t, p)).2
      invFun := fun p => (Φ.symm (t, p)).2
      left_inv := fun p => by
        have e : (t, (Φ (t, p)).2) = Φ (t, p) := Prod.ext (h1 (t, p)).symm rfl
        simp only [e, Homeomorph.symm_apply_apply]
      right_inv := fun p => by
        have e : (t, (Φ.symm (t, p)).2) = Φ.symm (t, p) := Prod.ext (h2 (t, p)).symm rfl
        simp only [e, Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (Φ.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (Φ.symm.continuous.comp (by fun_prop)) }
  refine ⟨H, continuous_snd.comp Φ.continuous, continuous_snd.comp Φ.symm.continuous,
    fun t p => ?_⟩
  show (Φ (t, p)).2 = _
  simp [hΦ]

/-- How far a coordinate is squeezed: not at all between `-a` and `a`, and by `c` from `b` on. -/
def squeezeBy (a b c u : ℝ) : ℝ :=
  c * (unitClamp ((-u - a) / (b - a)) - unitClamp ((u - a) / (b - a)))

theorem squeezeBy_of_abs_le {a b : ℝ} (hab : a < b) (c : ℝ) {u : ℝ} (hu : |u| ≤ a) :
    squeezeBy a b c u = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rw [squeezeBy, unitClamp_of_nonpos, unitClamp_of_nonpos, sub_self, mul_zero] <;>
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem abs_squeezeBy_le {a b c : ℝ} (hc : 0 ≤ c) (u : ℝ) : |squeezeBy a b c u| ≤ c := by
  rw [squeezeBy, abs_mul, abs_of_nonneg hc]
  refine mul_le_of_le_one_right hc (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(unitClamp_mem ((-u - a) / (b - a))).1, (unitClamp_mem ((-u - a) / (b - a))).2,
      (unitClamp_mem ((u - a) / (b - a))).1, (unitClamp_mem ((u - a) / (b - a))).2]

theorem abs_squeezeBy_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (u v : ℝ) :
    |squeezeBy a b c u - squeezeBy a b c v| ≤ c / (b - a) * |u - v| := by
  wlog h : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this v u (le_of_not_ge h)
  have hw : 0 < b - a := by linarith
  have split : ∀ t, unitClamp ((t - a) / (b - a)) = unitClamp ((max t 0 - a) / (b - a)) := by
    intro t
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, unitClamp_of_nonpos, unitClamp_of_nonpos] <;>
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    · rw [max_eq_left ht]
  have key : ∀ s t, |unitClamp ((s - a) / (b - a)) - unitClamp ((t - a) / (b - a))| ≤
      |max s 0 - max t 0| / (b - a) := fun s t => by
    rw [split s, split t]
    refine (abs_unitClamp_sub_le _ _).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hw]
    ring_nf
  have h1 := key (-u) (-v)
  have h2 := key u v
  have e1 : |max (-u) 0 - max (-v) 0| = max (-u) 0 - max (-v) 0 :=
    abs_of_nonneg (sub_nonneg.2 (max_le_max (neg_le_neg h) le_rfl))
  have e2 : |max u 0 - max v 0| = max v 0 - max u 0 := by
    rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 (max_le_max h le_rfl))
  have e : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]; ring
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]; ring
  simp only [squeezeBy]
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 h), sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [e1] at h1
  rw [e2] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← add_div]
  congr 1
  linarith [e u, e v]

theorem squeezeBy_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (c : ℝ) {u : ℝ} (hu : b ≤ u) :
    squeezeBy a b c u = -c := by
  rw [squeezeBy, unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    unitClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  ring

theorem squeezeBy_neg (a b c u : ℝ) : squeezeBy a b c (-u) = -squeezeBy a b c u := by
  simp only [squeezeBy, neg_neg]; ring

end Canon.CraneYetter

end
