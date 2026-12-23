import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Links
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal


noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

open Raw

namespace Model

variable {n : ℕ}

lemma r_pos (hn : 0 < n) : 0 < modelRadius n := by
  unfold modelRadius; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma r_mul (hn : 0 < n) : modelRadius n * n = 1 / 2 := by
  unfold modelRadius; have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma r_le (hn : 0 < n) : modelRadius n ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := r_mul hn; have := r_pos hn; nlinarith

lemma dlt_eq : dlt n = modelRadius n / 2 := rfl

def cR (n : ℕ) (j : Fin n) : ℝ := (2 * ((j : ℕ) : ℝ) - n) / n

lemma mc_eq (j : Fin n) : modelCentre n j = (cR n j : ℂ) := rfl

lemma cR_eq (j : Fin n) : cR n j = -1 + 4 * ((j : ℕ) : ℝ) * modelRadius n := by
  have hn : 0 < n := j.pos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cR modelRadius; field_simp; ring

lemma cR_lo (j : Fin n) (hj : (j : ℕ) ≠ 0) : -1 + 4 * modelRadius n ≤ cR n j := by
  have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have := r_pos j.pos; rw [cR_eq]; nlinarith

lemma cR_hi (j : Fin n) : cR n j ≤ 1 - 4 * modelRadius n := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have := r_pos j.pos; have := r_mul j.pos; rw [cR_eq]; nlinarith

lemma cR_abs (j : Fin n) (hj : (j : ℕ) ≠ 0) : |cR n j| ≤ 1 - 4 * modelRadius n :=
  abs_le.mpr ⟨by linarith [cR_lo j hj], cR_hi j⟩

lemma cR_mono (j k : Fin n) (h : (j : ℕ) < k) : cR n j + 4 * modelRadius n ≤ cR n k := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
  have := r_pos j.pos; rw [cR_eq, cR_eq]; nlinarith

lemma cR_sep (j k : Fin n) (h : j ≠ k) : 4 * modelRadius n ≤ |cR n j - cR n k| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · have := cR_mono j k h'; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := cR_mono k j h'; exact le_trans (by linarith) (le_abs_self _)

lemma norm_mc_sub (j k : Fin n) :
    ‖modelCentre n j - modelCentre n k‖ = |cR n j - cR n k| := by
  rw [mc_eq, mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma norm_mc (j : Fin n) : ‖modelCentre n j‖ = |cR n j| := by
  rw [mc_eq, Complex.norm_real, Real.norm_eq_abs]

def rad (n : ℕ) (j : Fin n) (s : ℝ) : ℝ :=
  if (j : ℕ) = 0 then 1 - s * dlt n else modelRadius n + s * dlt n

lemma rad_pos (j : Fin n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < rad n j s := by
  have := r_pos j.pos; have := r_le j.pos
  unfold rad; rw [dlt_eq]; split_ifs <;> nlinarith [hs.1, hs.2]

lemma norm_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Pol n j θ s - ctr n j‖ = rad n j s := by
  have hp := rad_pos j s hs
  unfold Pol ctr rad at *
  split_ifs at * with h
  · rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_pos hp]
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      Circle.norm_coe, mul_one, abs_of_pos hp]

lemma polSolve (j : Fin n) (s : ℝ) (z : ℂ) (h : ‖z - ctr n j‖ = rad n j s) :
    ∃ θ, z = Pol n j θ s := by
  have key := Complex.norm_mul_exp_arg_mul_I (z - ctr n j)
  set φ := Complex.arg (z - ctr n j)
  rw [h] at key
  unfold Pol ctr rad at *
  split_ifs at * with hj
  · refine ⟨2 * φ / π - s, ?_⟩
    rw [show π / 2 * (2 * φ / π - s + s) = φ by field_simp; ring, Circle.coe_exp, key, sub_zero]
  · refine ⟨s - 2 * φ / π, ?_⟩
    rw [show π / 2 * (s - 2 * φ / π - s) = -φ by field_simp; ring, Circle.exp_neg,
      Circle.coe_inv_eq_conj, Complex.conj_conj, Circle.coe_exp, key]
    ring

lemma dlt_pos (hn : 0 < n) : 0 < dlt n := by rw [dlt_eq]; linarith [r_pos hn]

lemma ctr_zero (j : Fin n) (hj : (j : ℕ) = 0) : ctr n j = 0 := if_pos hj
lemma ctr_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) : ctr n j = modelCentre n j := if_neg hj
lemma rad_zero (j : Fin n) (hj : (j : ℕ) = 0) (s : ℝ) : rad n j s = 1 - s * dlt n := if_pos hj
lemma rad_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) (s : ℝ) :
    rad n j s = modelRadius n + s * dlt n := if_neg hj

lemma far (j k : Fin n) (_hj : (j : ℕ) ≠ 0) (_hk : (k : ℕ) ≠ 0) (hjk : j ≠ k) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : 4 * modelRadius n - b ≤ ‖z - modelCentre n k‖ := by
  have h1 := norm_sub_le (z - modelCentre n k) (z - modelCentre n j)
  rw [show z - modelCentre n k - (z - modelCentre n j) = modelCentre n j - modelCentre n k by
    ring, norm_mc_sub] at h1
  have := cR_sep j k hjk; linarith

lemma near_norm (j : Fin n) (hj : (j : ℕ) ≠ 0) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : ‖z‖ ≤ 1 - 4 * modelRadius n + b := by
  have h1 := norm_sub_norm_le z (modelCentre n j)
  rw [norm_mc] at h1; have := cR_abs j hj; linarith

lemma outer_far (k : Fin n) (hk : (k : ℕ) ≠ 0) (z : ℂ) :
    ‖z‖ - (1 - 4 * modelRadius n) ≤ ‖z - modelCentre n k‖ := by
  have h1 := norm_sub_norm_le z (modelCentre n k)
  rw [norm_mc] at h1; have := cR_abs k hk; linarith

theorem cover1 (hn : 0 < n) (z : ℂ) : z ∈ modelSurface n ↔ z ∈ halfCore n 1 ∨
    z ∈ halfCore n (-1) ∨ ∃ (j : Fin n) (θ s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ z = Pol n j θ s := by
  have hr := r_pos hn; have hr2 := r_le hn; have hd := dlt_pos hn; have hdr := @dlt_eq n
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hA : 1 - dlt n ≤ ‖z‖
    · right; right
      obtain ⟨θ, hθ⟩ := polSolve (n := n) ⟨0, hn⟩ ((1 - ‖z‖) / dlt n) z (by
        rw [ctr_zero _ rfl, rad_zero _ rfl, sub_zero]; field_simp; ring)
      refine ⟨⟨0, hn⟩, θ, _, ⟨?_, ?_⟩, hθ⟩
      · apply div_nonneg <;> linarith
      · rw [div_le_one hd]; linarith
    by_cases hB : ∃ j : Fin n, (j : ℕ) ≠ 0 ∧ ‖z - modelCentre n j‖ ≤ modelRadius n + dlt n
    · obtain ⟨j, hj, hjz⟩ := hB
      right; right
      obtain ⟨θ, hθ⟩ := polSolve j ((‖z - modelCentre n j‖ - modelRadius n) / dlt n) z (by
        rw [ctr_ne _ hj, rad_ne _ hj]; field_simp; ring)
      refine ⟨j, θ, _, ⟨?_, ?_⟩, hθ⟩
      · apply div_nonneg _ hd.le; linarith [h2 j hj]
      · rw [div_le_one hd]; linarith
    push Not at hA hB
    by_cases him : 0 ≤ z.im
    · left; exact ⟨by simpa using him, hA.le, fun j hj => (hB j hj).le⟩
    · right; left; exact ⟨by simp; linarith, hA.le, fun j hj => (hB j hj).le⟩
  · rintro (h | h | ⟨j, θ, s, hs, rfl⟩)
    · exact ⟨by linarith [h.2.1], fun j hj => le_trans (by linarith) (h.2.2 j hj)⟩
    · exact ⟨by linarith [h.2.1], fun j hj => le_trans (by linarith) (h.2.2 j hj)⟩
    have hN := norm_pol j θ s hs
    by_cases hj : (j : ℕ) = 0
    · rw [ctr_zero _ hj, rad_zero _ hj, sub_zero] at hN
      refine ⟨by nlinarith [hs.1], fun k hk => ?_⟩
      have := outer_far k hk (Pol n j θ s); nlinarith [hs.2]
    · rw [ctr_ne _ hj, rad_ne _ hj] at hN
      have hb : ‖Pol n j θ s - modelCentre n j‖ ≤ 2 * modelRadius n := by nlinarith [hs.2]
      refine ⟨by linarith [near_norm j hj _ _ hb], fun k hk => ?_⟩
      by_cases hjk : j = k
      · subst hjk; nlinarith [hs.1]
      · linarith [far j k hj hk hjk _ _ hb]

lemma exp_cancel (a b θ θ' s : ℝ) (ha : a = π / 2 * (θ + s)) (hb : b = π / 2 * (θ' + s))
    (h : Circle.exp a = Circle.exp b) : ∃ q : ℤ, θ' = θ + 4 * q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  refine ⟨-m, ?_⟩; subst ha hb; push_cast
  have := Real.pi_pos
  apply mul_left_cancel₀ this.ne'; linarith

theorem cover2 (hn : 0 < n) (j k : Fin n) (θ s θ' s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hP : Pol n j θ s = Pol n k θ' s') :
    j = k ∧ s = s' ∧ ∃ q : ℤ, θ' = θ + 4 * q := by
  have hr := r_pos hn; have hd := dlt_pos hn; have hdr := @dlt_eq n
  have hN := norm_pol j θ s hs; have hN' := norm_pol k θ' s' hs'
  rw [hP] at hN
  have hjk : j = k := by
    by_contra hne
    by_cases hj : (j : ℕ) = 0 <;> by_cases hk : (k : ℕ) = 0
    · exact hne (Fin.ext (hj.trans hk.symm))
    · rw [ctr_zero _ hj, rad_zero _ hj, sub_zero] at hN
      rw [ctr_ne _ hk, rad_ne _ hk] at hN'
      have := near_norm k hk _ (2 * modelRadius n) (by nlinarith [hs'.2])
      nlinarith [hs.2]
    · rw [ctr_zero _ hk, rad_zero _ hk, sub_zero] at hN'
      rw [ctr_ne _ hj, rad_ne _ hj] at hN
      have := near_norm j hj _ (2 * modelRadius n) (by nlinarith [hs.2])
      nlinarith [hs'.2]
    · rw [ctr_ne _ hj, rad_ne _ hj] at hN
      rw [ctr_ne _ hk, rad_ne _ hk] at hN'
      have := far j k hj hk hne _ (modelRadius n + dlt n) (by nlinarith [hs.2])
      nlinarith [hs'.2]
  subst hjk
  have hss : s = s' := by
    rw [hN'] at hN
    unfold rad at hN; split_ifs at hN
    · exact mul_right_cancel₀ hd.ne' (by linarith)
    · exact mul_right_cancel₀ hd.ne' (by linarith)
  subst hss
  refine ⟨rfl, rfl, ?_⟩
  have hp := rad_pos j s hs
  unfold Pol at hP; unfold rad at hp; split_ifs at hP hp with hj
  · have := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') hP
    exact exp_cancel _ _ θ θ' s rfl rfl (Circle.ext this)
  · have := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') (add_left_cancel hP)
    obtain ⟨q, hq⟩ := exp_cancel _ _ θ θ' (-s) (by ring) (by ring)
      (Circle.ext ((starRingEnd ℂ).injective this))
    exact ⟨q, hq⟩

theorem cover3 (hn : 0 < n) (j : Fin n) (θ s sg : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hP : Pol n j θ s ∈ halfCore n sg) : s = 1 := by
  have hd := dlt_pos hn
  have hN := norm_pol j θ s hs
  by_contra hne
  have hlt : s < 1 := lt_of_le_of_ne hs.2 hne
  by_cases hj : (j : ℕ) = 0
  · rw [ctr_zero _ hj, rad_zero _ hj, sub_zero] at hN
    have := hP.2.1; nlinarith
  · rw [ctr_ne _ hj, rad_ne _ hj] at hN
    have := hP.2.2 j hj; nlinarith

lemma sin_nn (w : ℝ) (h1 : 0 ≤ w) (h2 : w ≤ 2) : 0 ≤ Real.sin (π / 2 * w) := by
  have := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

lemma sin_neg_mid (w : ℝ) (h1 : 2 < w) (h2 : w < 4) : Real.sin (π / 2 * w) < 0 := by
  have := Real.pi_pos
  have e : Real.sin (π / 2 * w) = - Real.sin (π / 2 * w - π) := by rw [Real.sin_sub_pi]; ring
  rw [e, neg_lt_zero]; apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith

lemma trig_up (θ : ℝ) : 0 ≤ Real.sin (π / 2 * (θ + 1)) ↔
    ∃ v ∈ Icc (0 : ℝ) 2, ∃ q : ℤ, θ = 3 + 1 * v + 4 * q := by
  constructor
  · intro h
    have h1 := Int.floor_le ((θ - 3) / 4); have h2 := Int.lt_floor_add_one ((θ - 3) / 4)
    set q := ⌊(θ - 3) / 4⌋
    have hs : Real.sin (π / 2 * (θ + 1)) = Real.sin (π / 2 * (θ - 3 - 4 * q)) := by
      rw [show π / 2 * (θ + 1) = π / 2 * (θ - 3 - 4 * q) + ((q + 1 : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, Real.sin_add_int_mul_two_pi]
    by_cases hw : θ - 3 - 4 * q ≤ 2
    · exact ⟨θ - 3 - 4 * q, ⟨by linarith, hw⟩, q, by ring⟩
    · exfalso; have := sin_neg_mid (θ - 3 - 4 * q) (by linarith) (by linarith); linarith
  · rintro ⟨v, hv, q, rfl⟩
    rw [show π / 2 * (3 + 1 * v + 4 * q + 1) = π / 2 * v + ((q + 1 : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
    exact sin_nn v hv.1 hv.2

lemma trig_dn (θ : ℝ) : 0 ≤ -1 * Real.sin (π / 2 * (θ + 1)) ↔
    ∃ v ∈ Icc (0 : ℝ) 2, ∃ q : ℤ, θ = 3 + -1 * v + 4 * q := by
  constructor
  · intro h
    have h1 := Int.floor_le ((θ - 1) / 4); have h2 := Int.lt_floor_add_one ((θ - 1) / 4)
    set q := ⌊(θ - 1) / 4⌋
    have hs : Real.sin (π / 2 * (θ + 1)) = - Real.sin (π / 2 * (θ - 1 - 4 * q)) := by
      rw [show π / 2 * (θ + 1) = (π / 2 * (θ - 1 - 4 * q) + π) + (q : ℝ) * (2 * π) by
        ring, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    by_cases hw : θ - 1 - 4 * q ≤ 2
    · exact ⟨2 - (θ - 1 - 4 * q), ⟨by linarith, by linarith⟩, q, by ring⟩
    · exfalso; have := sin_neg_mid (θ - 1 - 4 * q) (by linarith) (by linarith); linarith
  · rintro ⟨v, hv, q, rfl⟩
    rw [show π / 2 * (3 + -1 * v + 4 * q + 1) = -(π / 2 * v) + ((q + 1 : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    linarith [sin_nn v hv.1 hv.2]

lemma im_pol1 (j : Fin n) (θ : ℝ) :
    (Pol n j θ 1).im = rad n j 1 * Real.sin (π / 2 * (θ + 1)) := by
  unfold Pol rad; split_ifs
  · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  · rw [Complex.add_im, mc_eq, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.conj_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show π / 2 * (θ + 1) = π / 2 * (θ - 1) + π by ring, Real.sin_add_pi]

lemma pol1_norms (hn : 0 < n) (j : Fin n) (θ : ℝ) : ‖Pol n j θ 1‖ ≤ 1 - dlt n ∧
    ∀ k : Fin n, (k : ℕ) ≠ 0 → modelRadius n + dlt n ≤ ‖Pol n j θ 1 - modelCentre n k‖ := by
  have hr := r_pos hn; have hdr := @dlt_eq n
  have hN := norm_pol j θ 1 ⟨zero_le_one, le_rfl⟩
  by_cases hj : (j : ℕ) = 0
  · rw [ctr_zero _ hj, rad_zero _ hj, sub_zero] at hN
    refine ⟨by linarith, fun k hk => ?_⟩
    have := outer_far k hk (Pol n j θ 1); linarith
  · rw [ctr_ne _ hj, rad_ne _ hj] at hN
    refine ⟨by linarith [near_norm j hj _ _ hN.le], fun k hk => ?_⟩
    by_cases hjk : j = k
    · subst hjk; linarith
    · linarith [far j k hj hk hjk _ _ hN.le]

lemma port1 (hn : 0 < n) (j : Fin n) (θ sg : ℝ) :
    Pol n j θ 1 ∈ halfCore n sg ↔ 0 ≤ sg * Real.sin (π / 2 * (θ + 1)) := by
  have hp := rad_pos j 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨h1, h2⟩ := pol1_norms hn j θ
  show (0 ≤ sg * (Pol n j θ 1).im ∧ _ ∧ _) ↔ _
  rw [im_pol1, show sg * (rad n j 1 * Real.sin (π / 2 * (θ + 1))) =
    rad n j 1 * (sg * Real.sin (π / 2 * (θ + 1))) by ring, mul_nonneg_iff_of_pos_left hp]
  exact ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩

def pout (n : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then -(1 - dlt n) else cR n j + (modelRadius n + dlt n)
def pin (n : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then 1 - dlt n else cR n j - (modelRadius n + dlt n)

lemma pol11 (j : Fin n) : Pol n j 1 1 = (pout n j : ℂ) := by
  unfold Pol pout; split_ifs
  · rw [show π / 2 * ((1 : ℝ) + 1) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
    push_cast; ring
  · rw [show π / 2 * ((1 : ℝ) - 1) = 0 by ring, Circle.exp_zero, mc_eq]
    push_cast; simp

lemma pol31 (j : Fin n) : Pol n j 3 1 = (pin n j : ℂ) := by
  unfold Pol pin; split_ifs
  · rw [show π / 2 * ((3 : ℝ) + 1) = 2 * π by ring, Circle.exp_two_pi]
    push_cast; ring
  · rw [show π / 2 * ((3 : ℝ) - 1) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I, mc_eq]
    push_cast; simp; ring

lemma fr_val (j : Fin n) :
    ((finRotate n j : Fin n) : ℕ) = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [coe_finRotate]
    congr 1
    simp [Fin.ext_iff]

lemma gap (j : Fin n) : pout n j ≤ pin n (finRotate n j) ∧ -(1 - dlt n) ≤ pout n j ∧
    pin n (finRotate n j) ≤ 1 - dlt n ∧ ∀ k : Fin n, (k : ℕ) ≠ 0 →
      ((k : ℕ) ≤ j → cR n k + (modelRadius n + dlt n) ≤ pout n j) ∧
      ((j : ℕ) < k → pin n (finRotate n j) ≤ cR n k - (modelRadius n + dlt n)) := by
  have hn := j.pos
  have hr := r_pos hn; have hdr := @dlt_eq n; have hr2 := r_le hn
  have hv := fr_val j
  have hk0 : ∀ k : Fin n, (k : ℕ) ≠ 0 → cR n k + (modelRadius n + dlt n) ≤ 1 - dlt n := by
    intro k hk; linarith [cR_hi k]
  have hk1 : ∀ k : Fin n, (k : ℕ) ≠ 0 → -(1 - dlt n) ≤ cR n k - (modelRadius n + dlt n) := by
    intro k hk; linarith [cR_lo k hk]
  set j' := finRotate n j
  by_cases hj : (j : ℕ) + 1 = n
  · rw [if_pos hj] at hv
    have pj' : pin n j' = 1 - dlt n := if_pos hv
    by_cases hj0 : (j : ℕ) = 0
    · have pj : pout n j = -(1 - dlt n) := if_pos hj0
      refine ⟨by linarith, by linarith, by linarith, fun k hk => ⟨fun h => by omega,
        fun h => by omega⟩⟩
    · have pj : pout n j = cR n j + (modelRadius n + dlt n) := if_neg hj0
      refine ⟨by linarith [hk0 j hj0], by linarith [hk1 j hj0], by linarith,
        fun k hk => ⟨fun h => ?_, fun h => by omega⟩⟩
      rcases h.lt_or_eq with h | h
      · linarith [cR_mono k j h]
      · rw [pj, Fin.ext h]
  · rw [if_neg hj] at hv
    have hj'0 : (j' : ℕ) ≠ 0 := by omega
    have pj' : pin n j' = cR n j' - (modelRadius n + dlt n) := if_neg hj'0
    have hjj' := cR_mono j j' (by omega)
    refine ⟨?_, ?_, by linarith [cR_hi j'], fun k hk => ⟨fun h => ?_, fun h => ?_⟩⟩
    · unfold pout; split_ifs with hj0
      · linarith [hk1 j' hj'0]
      · linarith
    · unfold pout; split_ifs with hj0
      · exact le_rfl
      · linarith [hk1 j hj0]
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      have pj : pout n j = cR n j + (modelRadius n + dlt n) := if_neg hj0
      rcases h.lt_or_eq with h | h
      · linarith [cR_mono k j h]
      · rw [pj, Fin.ext h]
    · rcases (show (j' : ℕ) ≤ k by omega).lt_or_eq with h' | h'
      · linarith [cR_mono j' k h']
      · rw [pj', Fin.ext h']

lemma mem_seg (a b x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hx : x = (1 - t) * a + t * b) :
    a ≤ x ∧ x ≤ b := by
  constructor <;> nlinarith [ht.1, ht.2]

lemma port3 (j : Fin n) (t sg : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * Pol n j 1 1 + (t : ℂ) * Pol n (finRotate n j) 3 1 ∈ halfCore n sg := by
  obtain ⟨g1, g2, g3, g4⟩ := gap j
  have hr := r_pos j.pos; have hdr := @dlt_eq n
  set x := (1 - t) * pout n j + t * pin n (finRotate n j)
  obtain ⟨hx1, hx2⟩ := mem_seg _ _ x t ht g1 rfl
  rw [pol11, pol31, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine ⟨by simp, ?_, fun k hk => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · rw [mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (k : ℕ) ≤ j
    · have := (g4 k hk).1 h; rw [abs_of_nonneg (by linarith)]; linarith
    · have := (g4 k hk).2 (by omega); rw [abs_of_nonpos (by linarith)]; linarith

lemma port2 (hn : 0 < n) (z : ℂ) (h1 : z ∈ halfCore n 1) (h2 : z ∈ halfCore n (-1)) :
    ∃ (j : Fin n), ∃ t ∈ Icc (0 : ℝ) 1,
      z = ((1 - t : ℝ) : ℂ) * Pol n j 1 1 + (t : ℂ) * Pol n (finRotate n j) 3 1 := by
  have hr := r_pos hn; have hdr := @dlt_eq n; have hrn := r_mul hn
  have him : z.im = 0 := by have := h1.1; have := h2.1; linarith
  set x := z.re
  have hz : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  have hxn : |x| ≤ 1 - dlt n := by
    have := h1.2.1; rwa [hz, Complex.norm_real, Real.norm_eq_abs] at this
  have hxk : ∀ k : Fin n, (k : ℕ) ≠ 0 → modelRadius n + dlt n ≤ |x - cR n k| := by
    intro k hk; have := h1.2.2 k hk
    rwa [hz, mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  obtain ⟨hxl, hxu⟩ := abs_le.mp hxn
  have hq0 : 0 ≤ (x + 1) / (4 * modelRadius n) := div_nonneg (by linarith) (by linarith)
  have hf1 := Nat.floor_le hq0
  have hf2 := Nat.lt_floor_add_one ((x + 1) / (4 * modelRadius n))
  set m := ⌊(x + 1) / (4 * modelRadius n)⌋₊
  rw [le_div_iff₀ (by linarith)] at hf1
  rw [div_lt_iff₀ (by linarith)] at hf2
  have hmn : m < n := by
    have : (m : ℝ) * (4 * modelRadius n) < n * (4 * modelRadius n) := by nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right this (by linarith)
  set j : Fin n := ⟨m, hmn⟩
  have hcj : cR n j = -1 + 4 * (m : ℝ) * modelRadius n := cR_eq j
  obtain ⟨g1, g2, g3, g4⟩ := gap j
  have hv := fr_val j
  set j' := finRotate n j
  have ha : pout n j ≤ x := by
    unfold pout; split_ifs with hj0
    · linarith
    · have := hxk j hj0
      rw [abs_of_nonneg (by linarith)] at this; linarith
  have hb : x ≤ pin n j' := by
    unfold pin; split_ifs with hj0
    · linarith
    · have hv' : (j' : ℕ) = m + 1 := by
        have hjm : (j : ℕ) = m := rfl
        rw [hjm] at hv; split_ifs at hv with h
        · exact absurd hv hj0
        · exact hv
      have hcj' : cR n j' = -1 + 4 * ((m : ℝ) + 1) * modelRadius n := by
        rw [cR_eq, hv']; push_cast; ring
      have := hxk j' hj0
      rw [abs_of_nonpos (by linarith)] at this; linarith
  refine ⟨j, ?_⟩
  by_cases hab : pout n j = pin n j'
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [pol11, hz, sub_zero]; push_cast; rw [one_mul, zero_mul, add_zero]
    congr 1; linarith
  · have hlt : 0 < pin n j' - pout n j := by
      rcases (le_trans ha hb).lt_or_eq with h | h
      · linarith
      · exact absurd h hab
    refine ⟨(x - pout n j) / (pin n j' - pout n j), ⟨div_nonneg (by linarith) hlt.le,
      (div_le_one hlt).mpr (by linarith)⟩, ?_⟩
    rw [pol11, pol31, hz, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; field_simp; ring

end Model

theorem portFacts : PortFacts := by
  intro n hn
  refine ⟨fun j θ sg hsg => ?_, Model.port2 hn, fun j t sg ht _ => Model.port3 j t sg ht⟩
  rw [Model.port1 hn]
  rcases hsg with rfl | rfl
  · rw [one_mul]; exact Model.trig_up θ
  · exact Model.trig_dn θ

theorem modelCover : ModelCover := fun n hn =>
  ⟨Model.cover1 hn, Model.cover2 hn, fun j θ s sg hs _ hP => Model.cover3 hn j θ s sg hs hP,
    fun z h1 h2 => by have := h1.1; have := h2.1; linarith⟩

end StandardSurfaceConstruction

end
