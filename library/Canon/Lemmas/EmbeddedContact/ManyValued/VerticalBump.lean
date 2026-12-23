/-
Bump functions near points off the graph of a function with several values.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Separation.Connected

/-!
# Bump functions off a graph

A point `(x₀, z₀)` off the graph of a continuous function with several values lies on a segment
`{x₀} × [z₀, z₁]` that avoids the graph and leaves the unit disc. So a bump function near the point
is the derivative in the direction of the segment of a function that vanishes near the graph, up to
a part outside the unit disc.

## Main results

* `EmbeddedContact.exists_forall_exists_norm_sub_lt`: continuity of the values.
* `EmbeddedContact.exists_bump_eq_fderiv`: these bump functions.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

/-- The difference of a bump function and its translate is a derivative. -/
theorem exists_deriv_eq_sub {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T) : ∃ β q : ℝ → ℝ, ContDiff ℝ ∞ β ∧
    ContDiff ℝ ∞ q ∧ (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧ (∀ t, |t| ≤ η → β t = 1) ∧
      (∀ t, 2 * η ≤ |t| → β t = 0) ∧ (∀ t, HasDerivAt q (β t - β (t - T)) t) ∧
        (∀ t, t ≤ -(2 * η) → q t = 0) ∧ ∀ t, T + 2 * η ≤ t → q t = 0 := by
  set β : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, hη, by linarith⟩ with hβ
  have hβ0 (t : ℝ) (ht : 2 * η ≤ |t|) : β t = 0 := β.zero_of_le_dist (by simpa using ht)
  set B : ℝ → ℝ := fun t => ∫ s in (-(2 * η))..t, β s with hB
  have hBd (t : ℝ) : HasDerivAt B (β t) t :=
    (β.continuous.integral_hasStrictDerivAt _ t).hasDerivAt
  have hBs : ContDiff ℝ ∞ B := by
    rw [contDiff_infty_iff_deriv, funext fun t => (hBd t).deriv]
    exact ⟨fun t => (hBd t).differentiableAt, β.contDiff⟩
  have hB0 (t : ℝ) (ht : t ≤ -(2 * η)) : B t = 0 := by
    rw [hB]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hs
    exact hβ0 s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
  have hB1 (t : ℝ) (ht : 2 * η ≤ t) : B t = B (2 * η) := by
    rw [hB, ← sub_eq_zero]
    beta_reduce
    rw [intervalIntegral.integral_interval_sub_left (β.continuous.intervalIntegrable _ _)
      (β.continuous.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ht] at hs
    exact hβ0 s (hs.1.trans (le_abs_self s))
  refine ⟨β, fun t => B t - B (t - T), β.contDiff,
    hBs.sub (hBs.comp (contDiff_id.sub contDiff_const)), fun t => ⟨β.nonneg, β.le_one⟩,
    fun t ht => β.one_of_mem_closedBall (by simpa using ht), hβ0, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 := (hBd (t - T)).comp_sub_const t T
    exact (hBd t).sub h1
  · beta_reduce
    rw [hB0 t ht, hB0 (t - T) (by linarith), sub_zero]
  · beta_reduce
    rw [hB1 t (by linarith), hB1 (t - T) (by linarith), sub_self]

/-- A ray that avoids finitely many points. -/
theorem exists_ray_ne {N : ℕ} {c : Fin N → ℂ} {z₀ : ℂ} (h : ∀ i, c i ≠ z₀) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → c i ≠ z₀ + t * e := by
  have h1 : (sphere (0 : ℂ) 1).Infinite := by
    refine IsPreconnected.infinite_of_nontrivial (isPreconnected_sphere ?_ (0 : ℂ) 1)
      ⟨1, by simp, -1, by simp, ?_⟩
    · rw [Complex.rank_real_complex]
      norm_num
    · norm_num
  obtain ⟨e, he, hc⟩ := h1.exists_notMem_finite
    (Set.finite_range fun i => (c i - z₀) / ‖c i - z₀‖)
  rw [mem_sphere_zero_iff_norm] at he
  refine ⟨e, he, fun i t ht hi => hc ⟨i, ?_⟩⟩
  have h2 : c i - z₀ = t * e := by rw [hi, add_sub_cancel_left]
  have h3 : t ≠ 0 := by
    rintro rfl
    exact h i (by simpa using hi)
  beta_reduce
  rw [h2, norm_mul, he, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    mul_div_cancel_left₀ _ (by exact_mod_cast h3)]

/-- A segment that leaves a disc, with a neighbourhood that avoids given points. -/
theorem exists_segment {N : ℕ} {c : Fin N → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 1 < R) (hz₀ : ‖z₀‖ ≤ 1)
    (h : ∀ i, c i ≠ z₀) : ∃ (e : ℂ) (T η : ℝ), ‖e‖ = 1 ∧ 0 ≤ T ∧ 0 < η ∧
      (∀ i, ∀ t ∈ Icc 0 T, 6 * η ≤ ‖c i - (z₀ + t * e)‖) ∧
        (∀ t ∈ Icc 0 T, ‖z₀ + t * e‖ + 6 * η ≤ R) ∧ 1 + 6 * η ≤ ‖z₀ + T * e‖ := by
  obtain ⟨e, he, hc⟩ := exists_ray_ne h
  have h1 : ContinuousOn (fun t : ℝ => ‖z₀ + t * e‖) (Icc 0 (R + 1)) := by fun_prop
  obtain ⟨T, hT, hTR⟩ := intermediate_value_Icc (by linarith) h1
    (show (1 + R) / 2 ∈ Icc ‖z₀ + (0 : ℝ) * e‖ ‖z₀ + ((R + 1 : ℝ) : ℂ) * e‖ by
      constructor
      · simp
        linarith
      · have h2 : ‖((R + 1 : ℝ) : ℂ) * e‖ = R + 1 := by
          rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h3 := norm_sub_le (z₀ + ((R + 1 : ℝ) : ℂ) * e) z₀
        rw [add_sub_cancel_left, h2] at h3
        linarith)
  have h2 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖z₀ + t * e‖ ≤ (1 + R) / 2 := by
    have h3 : z₀ + t * e ∈ segment ℝ z₀ (z₀ + T * e) := by
      rw [segment_eq_image']
      refine ⟨t / T, ⟨div_nonneg ht.1 hT.1, div_le_one_of_le₀ ht.2 hT.1⟩, ?_⟩
      beta_reduce
      rw [add_sub_cancel_left, real_smul, ← mul_assoc, ← ofReal_mul, div_mul_cancel_of_imp]
      rintro rfl
      exact le_antisymm ht.2 ht.1
    have h4 := (convex_closedBall (0 : ℂ) ((1 + R) / 2)).segment_subset
      (mem_closedBall_zero_iff.2 (by linarith)) (mem_closedBall_zero_iff.2 hTR.le) h3
    exact mem_closedBall_zero_iff.1 h4
  have hcc : Continuous c := continuous_of_discreteTopology
  obtain ⟨d, hd, hdc⟩ := (isCompact_Icc.prod (isCompact_univ (X := Fin N))).exists_forall_le'
    (f := fun p : ℝ × Fin N => ‖c p.2 - (z₀ + p.1 * e)‖) (s := Icc 0 T ×ˢ univ) (a := 0)
    (by fun_prop) (fun p hp => norm_pos_iff.2 (sub_ne_zero.2 (hc p.2 p.1 hp.1.1)))
  refine ⟨e, T, min (d / 6) ((R - 1) / 12), he, hT.1, lt_min (by positivity) (by linarith),
    fun i t ht => ?_, fun t ht => ?_, ?_⟩
  · have h3 := hdc (t, i) ⟨ht, trivial⟩
    have h4 := min_le_left (d / 6) ((R - 1) / 12)
    dsimp only at h3
    linarith
  · have h4 := min_le_right (d / 6) ((R - 1) / 12)
    linarith [h2 t ht]
  · have h4 := min_le_right (d / 6) ((R - 1) / 12)
    dsimp only at hTR
    rw [hTR]
    linarith

/-- The values near a point are near the values at the point. -/
theorem exists_forall_exists_norm_sub_lt {N : ℕ} {y : ℂ → Fin N → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) D) {x₀ : ℂ}
    (hx₀ : x₀ ∈ D) {η : ℝ} (hη : 0 < η) :
    ∃ r, 0 < r ∧ closedBall x₀ r ⊆ D ∧ ∀ x ∈ closedBall x₀ r, ∀ i, ∃ j, ‖y x i - y x₀ j‖ < η := by
  have h1 := (hy (fun z => (infDist z (range (y x₀)) : ℂ)) (by fun_prop)).continuousAt
    (hD.mem_nhds hx₀)
  have h2 : ∑ i, (infDist (y x₀ i) (range (y x₀)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [infDist_zero_of_mem (mem_range_self i), ofReal_zero]
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (hD.mem_nhds hx₀) (h1.preimage_mem_nhds (ball_mem_nhds _ hη)))
  refine ⟨r, hr, fun x hx => (hrD hx).1, fun x hx i => ?_⟩
  have h3 := (hrD hx).2
  rw [mem_preimage, h2, mem_ball_zero_iff, ← ofReal_sum, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => infDist_nonneg)] at h3
  have h4 : infDist (y x i) (range (y x₀)) < η :=
    (Finset.single_le_sum (f := fun i => infDist (y x i) (range (y x₀)))
      (fun i _ => infDist_nonneg) (Finset.mem_univ i)).trans_lt h3
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (infDist_lt_iff ⟨y x₀ i, mem_range_self i⟩).1 h4
  exact ⟨j, by rwa [← dist_eq_norm]⟩

/-- A point off the graph has a bump function that is a derivative in a vertical direction, up to a
part with `1 < ‖p.2‖`, of a function that vanishes near the graph. -/
theorem exists_bump_eq_fderiv {N : ℕ} {y : ℂ → Fin N → ℂ} {R : ℝ} (hR : 1 < R)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2)) {x₀ z₀ : ℂ}
    (hx₀ : x₀ ∈ ball (0 : ℂ) 2) (hz₀ : ‖z₀‖ ≤ 1) (h : ∀ i, y x₀ i ≠ z₀) :
    ∃ (g f : ℂ × ℂ → ℝ) (e : ℂ) (s : ℝ), 0 < s ∧ ContDiff ℝ ∞ g ∧ Continuous f ∧
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) ∧ (∀ p ∈ ball (x₀, z₀) s, f p = 1) ∧
        (∀ p, ‖p.2‖ ≤ 1 → fderiv ℝ g p (0, e) = f p) ∧ ∃ S : Set (ℂ × ℂ), IsCompact S ∧
          S ⊆ ball 0 2 ×ˢ ball 0 R ∧ tsupport g ⊆ S ∧ tsupport f ⊆ S ∧ ∀ x i, (x, y x i) ∉ S := by
  obtain ⟨e, T, η, he, hT, hη, hc, hTR, hT1⟩ := exists_segment hR hz₀ h
  obtain ⟨r, hr, hrD, hry⟩ := exists_forall_exists_norm_sub_lt isOpen_ball hy hx₀ hη
  obtain ⟨β, q, hβ, hq, hβ0, hβ1, hβ2, hqd, hq1, hq2⟩ := exists_deriv_eq_sub hη hT
  set χ : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩ with hχ
  set u : ℂ → ℝ := fun z => (conj e * (z - z₀)).re with hu
  set v : ℂ → ℝ := fun z => (conj e * (z - z₀)).im with hv
  have huv : ContDiff ℝ ∞ fun z : ℂ => conj e * (z - z₀) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hus : ContDiff ℝ ∞ u := reCLM.contDiff.comp huv
  have hvs : ContDiff ℝ ∞ v := imCLM.contDiff.comp huv
  have hee : e * conj e = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, he]
    norm_num
  have hz (z : ℂ) (t : ℝ) : ‖z - (z₀ + t * e)‖ ≤ |u z - t| + |v z| := by
    have h1 : z - (z₀ + t * e) = e * (conj e * (z - z₀) - t) := by
      linear_combination (-(z - z₀)) * hee
    rw [h1, norm_mul, he, one_mul]
    refine (norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp [hu, hv]
  set S : Set (ℂ × ℂ) := {p | p.1 ∈ closedBall x₀ r ∧ |v p.2| ≤ 2 * η ∧
    u p.2 ∈ Icc (-(2 * η)) (T + 2 * η)} with hS
  have hSc : IsClosed S := (isClosed_closedBall.preimage continuous_fst).inter
    ((isClosed_le (hvs.continuous.comp continuous_snd).abs continuous_const).inter
      (isClosed_Icc.preimage (hus.continuous.comp continuous_snd)))
  have hS1 (p : ℂ × ℂ) (hp : p ∈ S) : ∃ t ∈ Icc 0 T, ‖p.2 - (z₀ + t * e)‖ ≤ 4 * η := by
    have h1 := hp.2.2
    refine ⟨max 0 (min (u p.2) T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩,
      (hz p.2 _).trans ?_⟩
    have h2 : |u p.2 - max 0 (min (u p.2) T)| ≤ 2 * η := by
      rw [abs_le]
      rcases max_cases 0 (min (u p.2) T) with h3 | h3 <;>
        rcases min_cases (u p.2) T with h4 | h4 <;>
          constructor <;> linarith [h1.1, h1.2]
    linarith [hp.2.1]
  have hS2 (p : ℂ × ℂ) (hp : p ∈ S) : ‖p.2‖ ≤ R - η := by
    obtain ⟨t, ht, htp⟩ := hS1 p hp
    have h1 := hTR t ht
    have h2 := norm_sub_norm_le p.2 (z₀ + t * e)
    linarith
  refine ⟨fun p => χ p.1 * (β (v p.2) * q (u p.2)), fun p => χ p.1 * (β (v p.2) * β (u p.2)), e,
    min (r / 2) η, by positivity, ?_, ?_, fun p => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp => ?_, S, ?_,
    fun p hp => ⟨hrD hp.1, ?_⟩, ?_, ?_, fun x i hx => ?_⟩
  · exact (χ.contDiff.comp contDiff_fst).mul ((hβ.comp (hvs.comp contDiff_snd)).mul
      (hq.comp (hus.comp contDiff_snd)))
  · exact (χ.continuous.comp continuous_fst).mul
      ((hβ.continuous.comp (hvs.continuous.comp continuous_snd)).mul
        (hβ.continuous.comp (hus.continuous.comp continuous_snd)))
  · exact mul_nonneg χ.nonneg (mul_nonneg (hβ0 _).1 (hβ0 _).1)
  · exact mul_le_one₀ χ.le_one (mul_nonneg (hβ0 _).1 (hβ0 _).1)
      (mul_le_one₀ (hβ0 _).2 (hβ0 _).1 (hβ0 _).2)
  · rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, dist_eq_norm p.2] at hp
    have h1 : ‖conj e * (p.2 - z₀)‖ < η := by
      rw [norm_mul, norm_conj, he, one_mul]
      exact hp.2.2
    have h2 : β (v p.2) = 1 := hβ1 _ ((abs_im_le_norm _).trans h1.le)
    have h3 : β (u p.2) = 1 := hβ1 _ ((abs_re_le_norm _).trans h1.le)
    have h4 : χ p.1 = 1 := χ.one_of_mem_closedBall hp.1.1.le
    simp only [h2, h3, h4, mul_one]
  · have hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => χ p.1 * (β (v p.2) * q (u p.2)) :=
      (χ.contDiff.comp contDiff_fst).mul ((hβ.comp (hvs.comp contDiff_snd)).mul
        (hq.comp (hus.comp contDiff_snd)))
    have h1 := (hg.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
      |>.hasLineDerivAt (0, e)
    have h2 : HasDerivAt (fun t : ℝ => χ p.1 * (β (v p.2) * q (u p.2 + t)))
        (χ p.1 * (β (v p.2) * (β (u p.2) - β (u p.2 - T)))) 0 := by
      have h3 := (hqd (u p.2 + 0)).comp_const_add (u p.2) 0
      rw [add_zero] at h3
      exact (h3.const_mul _).const_mul _
    have h3 : (fun t : ℝ => χ (p + t • ((0 : ℂ), e)).1 * (β (v (p + t • ((0 : ℂ), e)).2) *
        q (u (p + t • ((0 : ℂ), e)).2))) = fun t : ℝ => χ p.1 * (β (v p.2) * q (u p.2 + t)) := by
      funext t
      have h4 : conj e * (p.2 + t * e - z₀) = conj e * (p.2 - z₀) + t := by
        linear_combination (t : ℂ) * hee
      have h5 : u (p.2 + t * e) = u p.2 + t := by
        simp only [hu]
        rw [h4, add_re, ofReal_re]
      have h6 : v (p.2 + t * e) = v p.2 := by
        simp only [hv]
        rw [h4, add_im, ofReal_im, add_zero]
      rw [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, real_smul, add_zero, h5, h6]
    rw [HasLineDerivAt, h3] at h1
    rw [h1.unique h2]
    have h5 : β (v p.2) * β (u p.2 - T) = 0 := by
      by_contra h6
      have h7 : |v p.2| ≤ 2 * η := le_of_not_ge fun h4 => left_ne_zero_of_mul h6 (hβ2 _ h4)
      have h8 : |u p.2 - T| ≤ 2 * η := le_of_not_ge fun h4 => right_ne_zero_of_mul h6 (hβ2 _ h4)
      have h9 := hz p.2 T
      have h10 := norm_sub_norm_le (z₀ + T * e) p.2
      rw [norm_sub_rev] at h10
      linarith
    linear_combination (-χ p.1) * h5
  · exact ((isCompact_closedBall x₀ r).prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset hSc
      fun p hp => ⟨hp.1, mem_closedBall_zero_iff.2 (by linarith [hS2 p hp])⟩
  · rw [mem_ball_zero_iff]
    linarith [hS2 p hp]
  · refine closure_minimal (fun p hp => ?_) hSc
    rw [Function.mem_support] at hp
    have h1 := left_ne_zero_of_mul hp
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h4
      rw [mem_closedBall, not_le] at h4
      exact h1 (χ.zero_of_le_dist h4.le)
    · exact le_of_not_ge fun h4 => h2 (hβ2 _ h4)
    · exact le_of_not_ge fun h4 => h3 (hq1 _ h4)
    · exact le_of_not_ge fun h4 => h3 (hq2 _ h4)
  · refine closure_minimal (fun p hp => ?_) hSc
    rw [Function.mem_support] at hp
    have h1 := left_ne_zero_of_mul hp
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
    have h5 : |u p.2| ≤ 2 * η := le_of_not_ge fun h4 => h3 (hβ2 _ h4)
    rw [abs_le] at h5
    refine ⟨?_, ?_, h5.1, by linarith⟩
    · by_contra h4
      rw [mem_closedBall, not_le] at h4
      exact h1 (χ.zero_of_le_dist h4.le)
    · exact le_of_not_ge fun h4 => h2 (hβ2 _ h4)
  · obtain ⟨t, ht, htp⟩ := hS1 _ hx
    obtain ⟨j, hj⟩ := hry x hx.1 i
    have h1 := hc j t ht
    have h2 := norm_sub_le_norm_sub_add_norm_sub (y x₀ j) (y x i) (z₀ + t * e)
    rw [norm_sub_rev (y x₀ j) (y x i)] at h2
    dsimp only at htp
    linarith

end EmbeddedContact
