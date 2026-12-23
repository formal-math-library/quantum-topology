/-
Intersection numbers of thick curves with vertical discs, in the limit.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.OffGraph
import Canon.Lemmas.EmbeddedContact.ThickCurve.Discs
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyHolomorphic
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Intersection numbers in the limit

The integral of a thick curve over a vertical disc is an integer that does not change when the disc
moves, as long as its boundary is off the curve. In the limit it is the number of values in the
disc.

## Main results

* `EmbeddedContact.IsThickCurve.exists_forall_setIntegral_eq`: moving vertical discs.
* `EmbeddedContact.IsThickSequence.eventually_setIntegral_eq`: the number of values.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {y : ℂ → Fin N → ℂ}

/-- Integrals over vertical discs in the letters of `IsThickCurve`. -/
theorem setIntegral_vertical (T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x w : ℂ) {s : ℝ}
    (hs : 0 < s) : ∫ z in ball w s, T (x, z) ![(0, 1), (0, I)] =
      ∫ z in ball 0 1, T ((x, w) + (s • ContinuousLinearMap.inr ℝ ℂ ℂ) z)
        ![(s • ContinuousLinearMap.inr ℝ ℂ ℂ) 1, (s • ContinuousLinearMap.inr ℝ ℂ ℂ) I] := by
  have hL (z : ℂ) : (s • ContinuousLinearMap.inr ℝ ℂ ℂ) z = s • (0, z) := rfl
  have h1 : ∫ z in ball w s, T (x, z) ![(0, 1), (0, I)] =
      ∫ z in ball 0 s, T (x, w + z) ![(0, 1), (0, I)] := by
    rw [← (measurePreserving_add_left volume w).setIntegral_preimage_emb
      (measurableEmbedding_addLeft w), preimage_add_ball, sub_self]
  have h2 := setIntegral_ball_comp_smul (fun z => T (x, w + z) ![(0, 1), (0, I)]) hs 1
  rw [mul_one] at h2
  rw [h1, h2, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hp : (x, w) + s • ((0 : ℂ), z) = (x, w + s • z) := by simp
  simp only [hL, hp, ← twoForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Integrals over vertical discs** are integers that do not depend on the disc. -/
theorem IsThickCurve.exists_forall_setIntegral_eq {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ε : ℝ}
    {Z : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {D S : Set ℂ}
    (h : IsThickCurve J K ε (D ×ˢ ball 0 R) Z τ) (hS : IsPreconnected S) (hSD : S ⊆ D) {w : ℂ}
    {s : ℝ} (hs : 0 < s) (hR : ‖w‖ + s < R) (hZ : ∀ x ∈ S, ∀ z, ‖z - w‖ = s → (x, z) ∉ Z) :
    ∃ m : ℤ, ∀ x ∈ S, ∫ z in ball w s, τ (x, z) ![(0, 1), (0, I)] = m := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  set L : ℂ →L[ℝ] ℂ × ℂ := s • ContinuousLinearMap.inr ℝ ℂ ℂ with hL
  have hp (x z : ℂ) : (x, w) + L z = (x, w + s • z) := by
    rw [show L z = s • ((0 : ℂ), z) from rfl]
    simp
  have hn (z : ℂ) : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h1 (x : ℂ) (hx : x ∈ S) (z : ℂ) (hz : ‖z‖ ≤ 1) : (x, w) + L z ∈ D ×ˢ ball 0 R := by
    rw [hp]
    refine ⟨hSD hx, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
    rw [hn]
    nlinarith
  have h2 (x : ℂ) (hx : x ∈ S) (z : ℂ) (hz : ‖z‖ = 1) : (x, w) + L z ∉ Z := by
    rw [hp]
    refine hZ x hx _ ?_
    rw [add_sub_cancel_left, hn, hz, mul_one]
  obtain ⟨m, hm⟩ := h.exists_integral_eq (x₀, w) L (h1 x₀ hx₀) (h2 x₀ hx₀)
  refine ⟨m, fun x hx => ?_⟩
  rw [setIntegral_vertical τ x w hs, ← hm]
  exact h.integral_eq_integral hS (p := fun x => (x, w)) (L := fun _ => L) (by fun_prop)
    continuousOn_const h1 h2 hx hx₀

/-- A continuous function that counts the points of a disc. -/
theorem exists_count {w : ℂ} {s η : ℝ} (hη : 0 < η) : ∃ k : ℂ → ℝ, Continuous k ∧
    (∀ z, ‖z - w‖ ≤ s → k z = 1) ∧ ∀ z, s + η ≤ ‖z - w‖ → k z = 0 := by
  refine ⟨fun z => max 0 (min 1 ((s + η - ‖z - w‖) / η)), by fun_prop, fun z hz => ?_,
    fun z hz => ?_⟩
  · have h1 : 1 ≤ (s + η - ‖z - w‖) / η := by
      rw [one_le_div hη]
      linarith
    simp [h1]
  · exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le))

/-- **Intersection numbers** of thick curves with vertical discs. -/
theorem IsThickSequence.eventually_setIntegral_eq (h : IsThickSequence J K R N ε Z τ)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2))
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))))
    (hZ : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ Z n, ‖p.1‖ < 1 → ‖p.2‖ < R → ∃ i, ‖p.2 - y p.1 i‖ < δ)
    {x₀ w : ℂ} {s : ℝ} (hx₀ : ‖x₀‖ < 1) (hs : 0 < s) (hR : ‖w‖ + s < R)
    (hne : ∀ i, ‖y x₀ i - w‖ ≠ s) : ∀ᶠ n in atTop,
      ∫ z in ball w s, τ n (x₀, z) ![(0, 1), (0, I)] = Nat.card {i // ‖y x₀ i - w‖ < s} := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have h12 : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  -- the distance of the values to the circle
  obtain ⟨η, hη, hηi, hηR⟩ : ∃ η > 0, (∀ i, 4 * η < |‖y x₀ i - w‖ - s|) ∧ ‖w‖ + s + η < R := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ i, 4 * η < |‖y x₀ i - w‖ - s|) ∧ ‖w‖ + s + η < R := by
      refine nhdsWithin_le_nhds ((eventually_all.2 fun i => ?_).and ?_)
      · have h2 : Tendsto (fun η : ℝ => 4 * η) (𝓝 0) (𝓝 (4 * 0)) := tendsto_id.const_mul 4
        exact h2.eventually_lt_const (by simpa [sub_eq_zero] using hne i)
      · have h2 : Tendsto (fun η : ℝ => ‖w‖ + s + η) (𝓝 0) (𝓝 (‖w‖ + s + 0)) :=
          tendsto_id.const_add _
        exact h2.eventually_lt_const (by simpa using hR)
    obtain ⟨η, h2, h3⟩ := (eventually_mem_nhdsWithin.and h1).exists
    exact ⟨η, h2, h3⟩
  obtain ⟨k, hk, hk1, hk0⟩ := exists_count (w := w) (s := s) hη
  -- a disc where the number of values does not change
  obtain ⟨r, hr, hrD, hry⟩ := exists_forall_exists_norm_sub_lt isOpen_ball
    (fun f hf => (hy f hf).mono h12) (mem_ball_zero_iff.2 hx₀) hη
  have hcirc (x : ℂ) (hx : x ∈ closedBall x₀ r) (i : Fin N) : 3 * η < |‖y x i - w‖ - s| := by
    obtain ⟨j, hj⟩ := hry x hx i
    have h1 := abs_norm_sub_norm_le (y x i - w) (y x₀ j - w)
    rw [sub_sub_sub_cancel_right, abs_sub_comm] at h1
    linarith [hηi j, abs_sub_le ‖y x₀ j - w‖ ‖y x i - w‖ s]
  have hcount (x : ℂ) (hx : x ∈ closedBall x₀ r) :
      ∑ i, k (y x i) = Nat.card {i // ‖y x i - w‖ < s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hcirc x hx i
    split_ifs with h2
    · rw [hk1 _ h2.le, Nat.cast_one]
    · rw [not_lt] at h2
      rw [abs_of_nonneg (by linarith)] at h1
      rw [hk0 _ (by linarith), Nat.cast_zero]
  have hconst (x : ℂ) (hx : x ∈ closedBall x₀ r) :
      ∑ i, k (y x i) = Nat.card {i // ‖y x₀ i - w‖ < s} := by
    rw [← hcount x₀ (mem_closedBall_self hr.le)]
    refine (convex_closedBall x₀ r).isPreconnected.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
      (f := fun x => ∑ i, k (y x i)) ?_ (fun x hx => ⟨Nat.card {i // ‖y x i - w‖ < s}, ?_⟩)
      hx (mem_closedBall_self hr.le)
    · have h1 := (hy (fun z => (k z : ℂ)) (by fun_prop)).mono (hrD.trans h12)
      refine (continuous_re.comp_continuousOn h1).congr fun x _ => ?_
      simp
    · beta_reduce
      rw [hcount x hx, Int.cast_natCast]
  set m : ℕ := Nat.card {i // ‖y x₀ i - w‖ < s} with hm
  -- the test function
  set χ : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩ with hχ
  set f : ℂ × ℂ → ℝ := fun p => χ p.1 * k p.2 with hf
  have hfc : Continuous f := (χ.continuous.comp continuous_fst).mul (hk.comp continuous_snd)
  have hχr (x : ℂ) (hx : x ∉ ball x₀ r) : χ x = 0 := χ.zero_of_le_dist (not_lt.1 hx)
  have hfs : tsupport f ⊆ closedBall x₀ r ×ˢ closedBall w (s + η) := closure_minimal (fun p hp => by
    refine ⟨?_, ?_⟩
    · by_contra h1
      exact left_ne_zero_of_mul hp (χ.zero_of_le_dist (le_of_not_ge h1))
    · by_contra h1
      rw [mem_closedBall, not_le, dist_eq_norm] at h1
      exact right_ne_zero_of_mul hp (hk0 _ h1.le)) (isClosed_closedBall.prod isClosed_closedBall)
  have hfU : tsupport f ⊆ ball 0 2 ×ˢ ball 0 R := by
    refine hfs.trans (prod_mono (hrD.trans h12) fun z hz => ?_)
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_add_le (z - w) w
    rw [sub_add_cancel] at h1
    rw [mem_ball_zero_iff]
    linarith
  have hfS : HasCompactSupport f := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport f) hfs
  have hlim := hv f hfc hfS hfU
  have hlim2 : ∫ x in ball 0 2, ∑ i, f (x, y x i) = m * ∫ x, χ x := by
    have h1 (x : ℂ) : ∑ i, f (x, y x i) = m * χ x := by
      simp only [hf]
      rw [← Finset.mul_sum]
      by_cases hx : x ∈ ball x₀ r
      · rw [hconst x (ball_subset_closedBall hx), mul_comm]
      · rw [hχr x hx, zero_mul, mul_zero]
    simp only [h1]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, integral_const_mul]
    rw [hχr x fun h => hx (h12 (hrD (ball_subset_closedBall h))), mul_zero]
  have key : ∀ᶠ n in atTop, ∃ m' : ℤ, (∀ x ∈ ball x₀ r,
      ∫ z in ball w s, τ n (x, z) ![(0, 1), (0, I)] = m') ∧
      ∫ p, f p * τ n p ![(0, 1), (0, I)] = m' * ∫ x, χ x := by
    filter_upwards [hZ η hη] with n hn
    have hoff (x : ℂ) (hx : x ∈ closedBall x₀ r) (z : ℂ) (hz : ‖z‖ < R)
        (hzs : |‖z - w‖ - s| ≤ η) : (x, z) ∉ Z n := fun hxz => by
      obtain ⟨i, hi⟩ := hn (x, z) hxz (mem_ball_zero_iff.1 (hrD hx)) hz
      have h1 := abs_norm_sub_norm_le (z - w) (y x i - w)
      rw [sub_sub_sub_cancel_right, abs_sub_comm] at h1
      dsimp only at hi
      linarith [hcirc x hx i, abs_sub_le ‖y x i - w‖ ‖z - w‖ s]
    have hzR (z : ℂ) (hz : ‖z - w‖ < s + η) : ‖z‖ < R := by
      have h1 := norm_add_le (z - w) w
      rw [sub_add_cancel] at h1
      linarith
    obtain ⟨m', hm'⟩ := (hJ' n).2.exists_forall_setIntegral_eq (convex_ball x₀ r).isPreconnected
      (ball_subset_closedBall.trans (hrD.trans h12)) hs hR fun x hx z hz =>
        hoff x (ball_subset_closedBall hx) z (hzR z (by linarith)) (by simp [hz, hη.le])
    refine ⟨m', hm', ?_⟩
    have hi : Integrable fun p => f p * τ n p ![(0, 1), (0, I)] :=
      integrable_mul_of_hasCompactSupport hU hfc hfS hfU
        ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
          (hJ' n).2.contDiffOn.continuousOn)
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hf]
    by_cases hx : x ∈ ball x₀ r
    · rw [← hm' x hx, ← integral_indicator measurableSet_ball, mul_comm, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      beta_reduce
      rw [mul_assoc]
      congr 1
      by_cases hz : z ∈ ball w s
      · rw [indicator_of_mem hz, hk1 z (mem_ball_iff_norm.1 hz).le, one_mul]
      · rw [indicator_of_notMem hz]
        rw [mem_ball_iff_norm, not_lt] at hz
        rcases le_or_gt (s + η) ‖z - w‖ with h1 | h1
        · rw [hk0 z h1, zero_mul]
        · rw [(hJ' n).2.eq_zero (x, z) ⟨h12 (hrD (ball_subset_closedBall hx)),
            mem_ball_zero_iff.2 (hzR z h1)⟩ (hoff x (ball_subset_closedBall hx) z (hzR z h1)
              (abs_le.2 ⟨by linarith, by linarith⟩))]
          simp
    · simp [hχr x hx]
  have hχ0 : 0 < ∫ x, χ x := χ.integral_pos
  rw [hlim2] at hlim
  filter_upwards [key, hlim.eventually (ball_mem_nhds _ hχ0)] with n ⟨m', hn, hn'⟩ hn2
  rw [hn x₀ (mem_ball_self hr)]
  rw [hn', dist_eq_norm, ← sub_mul, norm_mul, Real.norm_of_nonneg hχ0.le, Real.norm_eq_abs] at hn2
  have h1 : |(m' : ℝ) - m| < 1 := by
    by_contra! h2
    nlinarith
  have h2 : |m' - (m : ℤ)| < 1 := by exact_mod_cast h1
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2), Int.cast_natCast]

end EmbeddedContact
