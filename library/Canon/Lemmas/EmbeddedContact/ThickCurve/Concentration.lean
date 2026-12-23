/-
Densities on the plane whose integrals over discs are integers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Concentration of densities with integral values

A nearly positive density on the plane has the integral one, and its integrals over many discs are
integers. If its first moment is near `c`, then most of its mass is near `c`: large discs whose
boundaries pass near `c` serve as half planes.

## Main results

* `EmbeddedContact.integral_norm_mul_le`: the first absolute moment.
* `EmbeddedContact.exists_forall_norm_sub_ne`: circles which avoid a set.
-/

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- **Integrals over discs are integers.**  A density on the plane is nearly positive and has the
integral one, its first moment is near `c`, and its integral over a large disc, the boundary of
which passes near `c`, is an integer.  Then the disc has little mass. -/
theorem setIntegral_halfPlane_le {m e : ℂ → ℝ} (he : ∀ z, 0 ≤ e z) (hme : ∀ z, 0 ≤ m z + e z)
    (hm : Integrable m) (hei : Integrable e) (h1 : ∫ z, m z = 1) {c u : ℂ} {A R s r : ℝ}
    (hu : ‖u‖ = 1) (hs : 0 < s) (hA0 : 0 ≤ A) (hA : ∀ z, A < ‖z - c‖ → m z = 0 ∧ e z = 0)
    (hr : R - 2 * s ≤ r) (hr' : r ≤ R - s) (hR : 2 * s ≤ R) (hAR : A ^ 2 ≤ 2 * R * s) {k : ℤ}
    (hk : ∫ z in ball (c + R * u) r, m z = k) (hc : ‖(∫ z, (m z : ℂ) * z) - c‖ ≤ s / 4)
    (hē : ∫ z, e z < 1) (hAē : A * ∫ z, e z ≤ s / 4) :
    ∫ z in {z | 3 * s ≤ (conj u * (z - c)).re}, (m z + e z) ≤ ∫ z, e z := by
  have huu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have hun : ‖conj u‖ = 1 := by rw [RCLike.norm_conj, hu]
  have hdist (z : ℂ) : ‖z - (c + R * u)‖ = ‖conj u * (z - c) - R‖ := by
    rw [← one_mul ‖z - _‖, ← hun, ← norm_mul]
    congr 1
    linear_combination (-(R : ℂ)) * huu
  set D := ball (c + R * u) r with hD
  have hin {z : ℂ} (hz : z ∈ D) : s < (conj u * (z - c)).re := by
    rw [hD, mem_ball, dist_eq_norm, hdist] at hz
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (conj u * (z - c) - R))).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    linarith
  have hout {z : ℂ} (hz : 3 * s ≤ (conj u * (z - c)).re) (hzA : ‖z - c‖ ≤ A) : z ∈ D := by
    rw [hD, mem_ball, dist_eq_norm, hdist]
    have h2 : ‖conj u * (z - c)‖ ^ 2 ≤ A ^ 2 := by
      rw [norm_mul, hun, one_mul]
      gcongr
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_) hr
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2 ⊢
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  have hg : Integrable fun z => m z + e z := hm.add hei
  have hDm : MeasurableSet D := measurableSet_ball
  have hsplit {f : ℂ → ℝ} (hf : Integrable f) : (∫ z in D, f z) + ∫ z in Dᶜ, f z = ∫ z, f z :=
    integral_add_compl hDm hf
  have hadd (S : Set ℂ) : ∫ z in S, (m z + e z) = (∫ z in S, m z) + ∫ z in S, e z :=
    integral_add hm.integrableOn hei.integrableOn
  have hpos (S : Set ℂ) : 0 ≤ ∫ z in S, (m z + e z) := integral_nonneg hme
  have hepos (S : Set ℂ) : 0 ≤ ∫ z in S, e z := integral_nonneg he
  have hm2 := hsplit hm
  have he2 := hsplit hei
  have hk0 : -1 < k := by
    have h2 := hpos D
    rw [hadd, hk] at h2
    have h3 := hepos Dᶜ
    exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk2 : k < 2 := by
    have h2 := hpos Dᶜ
    rw [hadd] at h2
    have h3 := hepos D
    exact_mod_cast (show (k : ℝ) < 2 by linarith)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have h2 : ∫ z in D, (m z + e z) ≤ ∫ z, e z := by
      rw [hadd, hk, ← he2]
      have := hepos Dᶜ
      simpa using this
    refine le_trans ?_ h2
    have hH : MeasurableSet {z : ℂ | 3 * s ≤ (conj u * (z - c)).re} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    rw [← integral_indicator hH, ← integral_indicator hDm]
    refine integral_mono (hg.indicator hH) (hg.indicator hDm) fun z => ?_
    by_cases hz : 3 * s ≤ (conj u * (z - c)).re
    · rcases le_or_gt ‖z - c‖ A with hzA | hzA
      · simp only [indicator_of_mem (show z ∈ {z : ℂ | 3 * s ≤ (conj u * (z - c)).re} from hz),
          indicator_of_mem (hout hz hzA), le_refl]
      · obtain ⟨h3, h4⟩ := hA z hzA
        simp [indicator, h3, h4]
    · simp only [indicator_of_notMem (show z ∉ {z : ℂ | 3 * s ≤ (conj u * (z - c)).re} from hz)]
      exact indicator_nonneg (fun z _ => hme z) z
  · exfalso
    have hx {z : ℂ} (hz : ‖z - c‖ ≤ A) : |(conj u * (z - c)).re| ≤ A :=
      (Complex.abs_re_le_norm _).trans (by rwa [norm_mul, hun, one_mul])
    have hmc : Integrable fun z => (m z : ℂ) := hm.ofReal
    have hG : Integrable fun z => (m z : ℂ) * (z - c) := by
      refine (hm.norm.const_mul A).mono' (hmc.aestronglyMeasurable.mul
        (by fun_prop)) (.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_real, mul_comm A]
      rcases le_or_gt ‖z - c‖ A with hzA | hzA
      · exact mul_le_mul_of_nonneg_left hzA (norm_nonneg _)
      · simp [(hA z hzA).1]
    have h2 : ∫ z, m z * (conj u * (z - c)).re ≤ s / 4 := by
      have h3 : ∫ z, (m z : ℂ) * z = (∫ z, (m z : ℂ) * (z - c)) + c := by
        have h4 : ∫ z, (m z : ℂ) * c = c := by
          rw [integral_mul_const, integral_complex_ofReal, h1, ofReal_one, one_mul]
        refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
          ((integral_add hG (hmc.mul_const c)).trans (congrArg _ h4))
        ring
      rw [h3, add_sub_cancel_right] at hc
      have h5 : ∫ z, m z * (conj u * (z - c)).re = (conj u * ∫ z, (m z : ℂ) * (z - c)).re := by
        rw [← integral_const_mul]
        refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm (hG.const_mul (conj u)))
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [Complex.reCLM_apply]
        rw [mul_left_comm, Complex.re_ofReal_mul]
      rw [h5]
      refine (Complex.re_le_norm _).trans ?_
      rwa [norm_mul, hun, one_mul]
    have h3 (z : ℂ) : D.indicator (fun z => s * (m z + e z)) z -
        Dᶜ.indicator (fun z => A * (m z + e z)) z - A * e z ≤ m z * (conj u * (z - c)).re := by
      rcases le_or_gt ‖z - c‖ A with hzA | hzA
      · have h4 := abs_le.1 (hx hzA)
        have h5 := he z
        have h6 := hme z
        by_cases hz : z ∈ D
        · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz)]
          nlinarith [hin hz]
        · rw [indicator_of_notMem hz, indicator_of_mem hz]
          nlinarith
      · obtain ⟨h4, h5⟩ := hA z hzA
        simp [indicator, h4, h5]
    have hi1 : Integrable (D.indicator fun z => s * (m z + e z)) := (hg.const_mul s).indicator hDm
    have hi2 : Integrable (Dᶜ.indicator fun z => A * (m z + e z)) :=
      (hg.const_mul A).indicator hDm.compl
    have hi3 : Integrable fun z => m z * (conj u * (z - c)).re := by
      refine (hG.const_mul (conj u)).re.congr (.of_forall fun z => ?_)
      simp only [RCLike.re_to_complex]
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have h4 := integral_mono ((hi1.sub hi2).sub (hei.const_mul A)) hi3 h3
    rw [integral_sub' (hi1.sub hi2) (hei.const_mul A), integral_sub' hi1 hi2,
      integral_indicator hDm, integral_indicator hDm.compl, integral_const_mul,
      integral_const_mul, integral_const_mul, hadd, hadd, hk] at h4
    have h5 : ∫ z in Dᶜ, m z = 0 := by
      rw [hk, h1] at hm2
      simpa using hm2
    have h6 := mul_nonneg hs.le (hepos D)
    have h7 := mul_le_mul_of_nonneg_left (show ∫ z in Dᶜ, e z ≤ ∫ z, e z by
      linarith [hepos D]) hA0
    rw [h5] at h4
    push_cast at h4
    linarith

/-- **Concentration.**  A density on the plane which is nearly positive has the integral one, its
first moment is near `c`, and its integrals over some large discs, the boundaries of which pass
near `c`, are integers.  Then most of the mass is near `c`. -/
theorem integral_norm_mul_le {m e : ℂ → ℝ} (he : ∀ z, 0 ≤ e z) (hme : ∀ z, 0 ≤ m z + e z)
    (hm : Integrable m) (hei : Integrable e) (h1 : ∫ z, m z = 1) {c : ℂ} {A R s : ℝ} (hs : 0 < s)
    (hA0 : 0 ≤ A) (hA : ∀ z, A < ‖z - c‖ → m z = 0 ∧ e z = 0) (hR : 2 * s ≤ R)
    (hAR : A ^ 2 ≤ 2 * R * s) (hD : ∀ u : ℂ, ‖u‖ = 1 → ∃ r, R - 2 * s ≤ r ∧ r ≤ R - s ∧
      ∃ k : ℤ, ∫ z in ball (c + R * u) r, m z = k) (hc : ‖(∫ z, (m z : ℂ) * z) - c‖ ≤ s / 4)
    (hē : ∫ z, e z < 1) (hAē : A * ∫ z, e z ≤ s / 4) :
    ∫ z, ‖z - c‖ * (m z + e z) ≤ 5 * s * (1 + ∫ z, e z) + 4 * A * ∫ z, e z := by
  have hg : Integrable fun z => m z + e z := hm.add hei
  let H (u : ℂ) : Set ℂ := {z | 3 * s ≤ (conj u * (z - c)).re}
  have hHm (u : ℂ) : MeasurableSet (H u) :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hH (u : ℂ) (hu : ‖u‖ = 1) : ∫ z in H u, (m z + e z) ≤ ∫ z, e z := by
    obtain ⟨r, hr, hr', k, hk⟩ := hD u hu
    exact setIntegral_halfPlane_le he hme hm hei h1 hu hs hA0 hA hr hr' hR hAR hk hc hē hAē
  have hi (u : ℂ) : Integrable ((H u).indicator fun z => m z + e z) := hg.indicator (hHm u)
  have h0 (u z : ℂ) : 0 ≤ (H u).indicator (fun z => m z + e z) z :=
    indicator_nonneg (fun z _ => hme z) z
  have h2 (z : ℂ) : ‖z - c‖ * (m z + e z) ≤ 5 * s * (m z + e z) +
      A * ((H 1).indicator (fun z => m z + e z) z + (H (-1)).indicator (fun z => m z + e z) z +
        ((H I).indicator (fun z => m z + e z) z + (H (-I)).indicator (fun z => m z + e z) z)) := by
    have h3 := add_nonneg (add_nonneg (h0 1 z) (h0 (-1) z)) (add_nonneg (h0 I z) (h0 (-I) z))
    rcases le_or_gt ‖z - c‖ (5 * s) with h4 | h4
    · exact (mul_le_mul_of_nonneg_right h4 (hme z)).trans
        (le_add_of_nonneg_right (mul_nonneg hA0 h3))
    rcases lt_or_ge A ‖z - c‖ with h5 | h5
    · obtain ⟨h6, h7⟩ := hA z h5
      simp [indicator, h6, h7]
    have h6 : m z + e z ≤ (H 1).indicator (fun z => m z + e z) z +
        (H (-1)).indicator (fun z => m z + e z) z +
        ((H I).indicator (fun z => m z + e z) z + (H (-I)).indicator (fun z => m z + e z) z) := by
      have h7 : (5 * s) ^ 2 < (z - c).re ^ 2 + (z - c).im ^ 2 := by
        have h8 : (5 * s) ^ 2 < ‖z - c‖ ^ 2 := by gcongr
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h8
      have h8 {u : ℂ} (hu : z ∈ H u) : (H u).indicator (fun z => m z + e z) z = m z + e z :=
        indicator_of_mem hu _
      by_cases hz1 : 3 * s ≤ (z - c).re
      · linarith [h8 (u := 1) (by simpa [H] using hz1), h0 (-1) z, h0 I z, h0 (-I) z]
      by_cases hz2 : 3 * s ≤ -(z - c).re
      · linarith [h8 (u := -1) (by simpa [H] using hz2), h0 1 z, h0 I z, h0 (-I) z]
      by_cases hz3 : 3 * s ≤ (z - c).im
      · linarith [h8 (u := I) (by simpa [H] using hz3), h0 1 z, h0 (-1) z, h0 (-I) z]
      by_cases hz4 : 3 * s ≤ -(z - c).im
      · linarith [h8 (u := -I) (by simpa [H] using hz4), h0 1 z, h0 (-1) z, h0 I z]
      exact absurd h7 (by nlinarith)
    exact (mul_le_mul h5 h6 (hme z) hA0).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (hme z)))
  have hi' : Integrable fun z => ‖z - c‖ * (m z + e z) := by
    refine (hg.const_mul A).mono' ((by fun_prop : AEStronglyMeasurable (fun z => ‖z - c‖)
      volume).mul hg.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hme z))]
    rcases lt_or_ge A ‖z - c‖ with h5 | h5
    · obtain ⟨h6, h7⟩ := hA z h5
      simp [h6, h7]
    · exact mul_le_mul_of_nonneg_right h5 (hme z)
  refine (integral_mono hi' ((hg.const_mul (5 * s)).add ((((hi 1).add (hi (-1))).add
    ((hi I).add (hi (-I)))).const_mul A)) h2).trans ?_
  have hs4 := ((hi 1).add (hi (-1))).add ((hi I).add (hi (-I)))
  rw [integral_add' (hg.const_mul (5 * s)) (hs4.const_mul A), integral_const_mul,
    integral_const_mul, integral_add' ((hi 1).add (hi (-1))) ((hi I).add (hi (-I))),
    integral_add' (hi 1) (hi (-1)), integral_add' (hi I) (hi (-I)), integral_indicator (hHm _),
    integral_indicator (hHm _), integral_indicator (hHm _), integral_indicator (hHm _),
    integral_add hm hei, h1, mul_comm 4 A, mul_assoc A]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA0) _
  linarith [hH 1 (by simp), hH (-1) (by simp), hH I (by simp), hH (-I) (by simp)]

/-- If each point of a set in a fibre has mass nearby, and there is not too much mass near the
fibre, then one of many concentric circles avoids the set. -/
theorem exists_forall_norm_sub_ne {h : ℂ × ℂ → ℝ} (h0 : ∀ p, 0 ≤ h p) (hi : Integrable h)
    {S : Set ℂ} {w : ℂ} (a : ℂ) {d m : ℝ} (r : ℝ) {n : ℕ}
    (hS : ∀ z ∈ S, m ≤ ∫ q in ball (w, z) d, h q)
    (hn : ∫ q in ball w d ×ˢ univ, h q < n * m) :
    ∃ k < n, ∀ z ∈ S, ‖z - a‖ ≠ r + 2 * d * k := by
  let A (k : ℕ) : Set (ℂ × ℂ) := {q | q.1 ∈ ball w d ∧ |‖q.2 - a‖ - (r + 2 * d * k)| < d}
  have hA (k : ℕ) : MeasurableSet (A k) := by
    refine (measurableSet_ball.preimage measurable_fst).inter ?_
    exact (isOpen_lt (f := fun q : ℂ × ℂ => |‖q.2 - a‖ - (r + 2 * d * k)|) (by fun_prop)
      continuous_const).measurableSet
  have hdis : Pairwise (Function.onFun Disjoint A) := fun j k hjk => by
    refine disjoint_left.2 fun q hq hq' => ?_
    have h1 : 0 < d := (abs_nonneg _).trans_lt hq.2
    have h2 := abs_lt.1 hq.2
    have h3 := abs_lt.1 hq'.2
    rcases lt_or_gt_of_ne hjk with h4 | h4
    · have h5 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h4
      nlinarith
    · have h5 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h4
      nlinarith
  have h1 : ∑ k ∈ Finset.range n, ∫ q in A k, h q < ∑ k ∈ Finset.range n, m := by
    rw [← integral_biUnion_finset _ (fun k _ => hA k) (fun j _ k _ hjk => hdis hjk)
      fun k _ => hi.integrableOn, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine lt_of_le_of_lt (setIntegral_mono_set hi.integrableOn (.of_forall h0)
      (.of_forall fun q hq => ?_)) hn
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hq
    exact ⟨hk.1, mem_univ _⟩
  obtain ⟨k, hk, hk'⟩ := Finset.exists_lt_of_sum_lt h1
  refine ⟨k, Finset.mem_range.1 hk, fun z hz hza => ?_⟩
  refine absurd ((hS z hz).trans (setIntegral_mono_set hi.integrableOn (.of_forall h0)
    (.of_forall fun q (hq : q ∈ ball (w, z) d) => (?_ : q ∈ A k)))) (not_le.2 hk')
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  refine ⟨hq.1, ?_⟩
  rw [← hza]
  refine (abs_norm_sub_norm_le _ _).trans_lt ?_
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
  exact hq.2

end EmbeddedContact
