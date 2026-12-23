/-
Equations behind the barriers of a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WallSolutions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Equations behind the barriers

Behind the barriers of a wide strip the walls are high and do not depend on the time. There the
linearised equation of a curve has approximate solutions with values in `ℂ^g`, with one equation for
each component and each side of the strip.

## Main result

* `FloerAnalysis.exists_end_solution`: these solutions.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis

variable {g : ℕ}

private theorem integrable_norm_sq {A : ℂ → ℂ} (hA : Continuous A) (hc : HasCompactSupport A) :
    Integrable fun z => ‖A z‖ ^ 2 :=
  (hA.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun z hz h => hz (by simp [h]))

/-- Sums over both sides of the strip. -/
private theorem integral_norm_sq_le {A A' : Fin g → ℂ → ℂ} {B : Fin g → ℝ}
    (hA : ∀ j, Continuous (A j) ∧ HasCompactSupport (A j))
    (hA' : ∀ j, Continuous (A' j) ∧ HasCompactSupport (A' j))
    (h : ∀ j, (∫ z, ‖A j z‖ ^ 2) + ∫ z, ‖A' j z‖ ^ 2 ≤ B j) :
    ∫ z, ‖(WithLp.toLp 2 fun j => A j z + A' j z : EuclideanSpace ℂ (Fin g))‖ ^ 2 ≤
      2 * ∑ j, B j := by
  have h1 (j) := integrable_norm_sq (hA j).1 (hA j).2
  have h2 (j) := integrable_norm_sq (hA' j).1 (hA' j).2
  have h3 (z : ℂ) : ‖(WithLp.toLp 2 fun j => A j z + A' j z : EuclideanSpace ℂ (Fin g))‖ ^ 2 ≤
      2 * ∑ j, (‖A j z‖ ^ 2 + ‖A' j z‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A j z) (A' j z)) 2
    change ‖A j z + A' j z‖ ^ 2 ≤ _
    linarith [sq_nonneg (‖A j z‖ - ‖A' j z‖), add_sq ‖A j z‖ ‖A' j z‖,
      sub_sq ‖A j z‖ ‖A' j z‖]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun j _ => (h1 j).add (h2 j)).const_mul 2) (.of_forall h3)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (integral_finsetSum _ fun j _ => (h1 j).add (h2 j)).trans_le
    (Finset.sum_le_sum fun j _ => ?_)
  exact (integral_add (h1 j) (h2 j)).trans_le (h j)

/-- Equations behind a high wall, on one side of the strip. -/
private theorem exists_side_solution : ∃ C : ℝ, 0 < C ∧
    ∀ {r x₀ x₁ σ : ℝ} {m : ℝ → ℝ} {f : ℂ → ℂ}, 0 < r → σ = 1 ∨ σ = -1 → Continuous m →
      (∀ s ∈ Icc x₀ x₁, r⁻¹ ≤ σ * m s) → Continuous f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → z.re ∈ Icc (x₀ + r) (x₁ - r)) → ∀ ε > 0,
      ∃ a h₀ h₁ : ℂ → ℂ, (ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ re ⁻¹' Ioo x₀ x₁) ∧
        (ContDiff ℝ ∞ h₀ ∧ HasCompactSupport h₀ ∧
          ∀ z, h₀ z ≠ 0 → z.re ∈ Ioo x₀ x₁ ∩ Iio (x₀ + r)) ∧
        (ContDiff ℝ ∞ h₁ ∧ HasCompactSupport h₁ ∧
          ∀ z, h₁ z ≠ 0 → z.re ∈ Ioo x₀ x₁ ∩ Ioi (x₁ - r)) ∧
        ∫ z, ‖a z‖ ^ 2 ≤ C * r ^ 2 * ∫ z, ‖f z‖ ^ 2 ∧ ∫ z, ‖h₀ z‖ ^ 2 ≤ C * ∫ z, ‖f z‖ ^ 2 ∧
        ∫ z, ‖h₁ z‖ ^ 2 ≤ C * ∫ z, ‖f z‖ ^ 2 ∧
        ∫ z, ‖fderiv ℝ a z I - I * fderiv ℝ a z 1 + I * (m z.re * conj (a z)) -
          (f z + h₀ z + h₁ z)‖ ^ 2 ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_wall_solution
  refine ⟨C, hC, fun {r x₀ x₁ σ m f} hr hσ hm hm' hf hfc h0 ε hε => ?_⟩
  rcases le_or_gt (x₀ + r) (x₁ - r) with h2 | h2
  · obtain ⟨a, h₀, h₁, ha, ⟨k1, k2, k3⟩, ⟨k4, k5, k6⟩, h3⟩ :=
      h1 hr hσ hm.continuousOn hm' hf hfc h0 ε hε
    exact ⟨a, h₀, h₁, ha,
      ⟨k1, k2, fun z hz => ⟨⟨(k3 z hz).1, by linarith [(k3 z hz).2]⟩, (k3 z hz).2⟩⟩,
      ⟨k4, k5, fun z hz => ⟨⟨by linarith [(k6 z hz).1], (k6 z hz).2⟩, (k6 z hz).1⟩⟩, h3⟩
  · have h3 : f = 0 := funext fun z => by_contra fun h3 => by linarith [(h0 z h3).1, (h0 z h3).2]
    have h4 : ContDiff ℝ ∞ (0 : ℂ → ℂ) ∧ HasCompactSupport (0 : ℂ → ℂ) := ⟨contDiff_const, .zero⟩
    exact ⟨0, 0, 0, ⟨h4.1, h4.2, by simp⟩, ⟨h4.1, h4.2, by simp⟩, ⟨h4.1, h4.2, by simp⟩,
      by simp [h3, hε.le]⟩

/-- The errors of approximate solutions are continuous, with compact support. -/
private theorem continuous_error {a f h₀ h₁ : ℂ → ℂ} {m : ℝ → ℝ} (hm : Continuous m)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hf : Continuous f)
    (hfc : HasCompactSupport f) (h : Continuous h₀) (hc : HasCompactSupport h₀)
    (h' : Continuous h₁) (hc' : HasCompactSupport h₁) :
    Continuous (fun z => fderiv ℝ a z I - I * fderiv ℝ a z 1 + I * (m z.re * conj (a z)) -
      (f z + h₀ z + h₁ z)) ∧ HasCompactSupport fun z => fderiv ℝ a z I - I * fderiv ℝ a z 1 +
        I * (m z.re * conj (a z)) - (f z + h₀ z + h₁ z) := by
  have h1 : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  have h2 : HasCompactSupport fun z => fderiv ℝ a z I - I * fderiv ℝ a z 1 +
      I * (m z.re * conj (a z)) := hac.mono' fun z hz => by_contra fun h3 => hz (by
    simp [fderiv_of_notMem_tsupport ℝ h3, image_eq_zero_of_notMem_tsupport h3])
  exact ⟨by fun_prop, h2.sub ((hfc.add hc).add hc')⟩

/-- **Equations behind the barriers** have approximate solutions, on both sides of the strip: `a`
solves the equation for `c`, up to functions `h` near the numbers `q j` and `h'` near the numbers
`p j`. -/
theorem exists_end_solution : ∃ C : ℝ, 0 < C ∧
    ∀ {g : ℕ} {r : ℝ} {p q : Fin g → Bool → ℝ} {m : Fin g → ℝ → ℝ}
      {c : ℂ → EuclideanSpace ℂ (Fin g)}, 0 < r → (∀ j, p j false ≤ 0 ∧ 1 ≤ p j true) →
      (∀ j, Continuous (m j)) → (∀ j, ∀ s ∈ Icc (q j false) (p j false), r⁻¹ ≤ m j s) →
      (∀ j, ∀ s ∈ Icc (p j true) (q j true), r⁻¹ ≤ -m j s) → Continuous c → HasCompactSupport c →
      (∀ j z, c z j ≠ 0 → z.re ∈ Icc (q j false + r) (p j false - r) ∪
        Icc (p j true + r) (q j true - r)) → ∀ ε > 0,
      ∃ a h h' : ℂ → EuclideanSpace ℂ (Fin g),
        (∀ j, (ContDiff ℝ ∞ (fun z => a z j) ∧ HasCompactSupport (fun z => a z j) ∧
            tsupport (fun z => a z j) ⊆
              re ⁻¹' (Ioo (q j false) (p j false) ∪ Ioo (p j true) (q j true))) ∧
          (ContDiff ℝ ∞ (fun z => h z j) ∧ HasCompactSupport (fun z => h z j) ∧ ∀ z, h z j ≠ 0 →
            z.re ∈ Ioo (q j false) (p j false) ∩ Iio (q j false + r) ∪
              Ioo (p j true) (q j true) ∩ Ioi (q j true - r)) ∧
          (ContDiff ℝ ∞ (fun z => h' z j) ∧ HasCompactSupport (fun z => h' z j) ∧ ∀ z, h' z j ≠ 0 →
            z.re ∈ Ioo (q j false) (p j false) ∩ Ioi (p j false - r) ∪
              Ioo (p j true) (q j true) ∩ Iio (p j true + r))) ∧
        ∫ z, ‖a z‖ ^ 2 ≤ C * r ^ 2 * ∫ z, ‖c z‖ ^ 2 ∧ ∫ z, ‖h z‖ ^ 2 ≤ C * ∫ z, ‖c z‖ ^ 2 ∧
        ∫ z, ‖h' z‖ ^ 2 ≤ C * ∫ z, ‖c z‖ ^ 2 ∧
        ∫ z, ‖(WithLp.toLp 2 fun j => fderiv ℝ (fun z => a z j) z I -
          I * fderiv ℝ (fun z => a z j) z 1 + I * (m j z.re * conj (a z j)) :
            EuclideanSpace ℂ (Fin g)) - (c z + h z + h' z)‖ ^ 2 ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_side_solution
  refine ⟨2 * C, by positivity, fun {g r p q m c} hr hp hm hl hr' hc hcs h0 ε hε => ?_⟩
  -- the parts of `c` on both sides
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ → ℝ, χ = fun z => max 0 (min 1 (1 - z.re)) := ⟨_, rfl⟩
  have hχc : Continuous χ := by rw [hχ]; fun_prop
  have hχ1 (z) : χ z ∈ Icc (0 : ℝ) 1 := by
    rw [hχ]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχl {z : ℂ} (hz : z.re ≤ 0) : χ z = 1 := by
    rw [hχ]
    simp [min_eq_left (by linarith : 1 ≤ 1 - z.re)]
  have hχr {z : ℂ} (hz : 1 ≤ z.re) : χ z = 0 := by
    rw [hχ]
    simp [hz]
  have hcj (j) : Continuous fun z => c z j := by fun_prop
  have hcsj (j) : HasCompactSupport fun z => c z j := hcs.mono fun z hz h => hz (by simp [h])
  have hfl (j) (z) (hz : (χ z : ℂ) * c z j ≠ 0) :
      z.re ∈ Icc (q j false + r) (p j false - r) := by
    refine (h0 j z (right_ne_zero_of_mul hz)).resolve_right fun h2 => hz ?_
    rw [hχr (by linarith [h2.1, (hp j).2]), ofReal_zero, zero_mul]
  have hfr (j) (z) (hz : ((1 - χ z : ℝ) : ℂ) * c z j ≠ 0) :
      z.re ∈ Icc (p j true + r) (q j true - r) := by
    refine (h0 j z (right_ne_zero_of_mul hz)).resolve_left fun h2 => hz ?_
    rw [hχl (by linarith [h2.2, (hp j).1]), sub_self, ofReal_zero, zero_mul]
  have hε' : 0 < ε / (4 * (g + 1)) := by positivity
  have key0 (j) := h1 (f := fun z => (χ z : ℂ) * c z j) hr (.inl rfl) (hm j)
    (fun s hs => (hl j s hs).trans_eq (one_mul _).symm) (by fun_prop)
    ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz) (hfl j) _ hε'
  have key1 (j) := h1 (f := fun z => ((1 - χ z : ℝ) : ℂ) * c z j) hr (.inr rfl) (hm j)
    (fun s hs => (hr' j s hs).trans_eq (neg_one_mul _).symm) (by fun_prop)
    ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz) (hfr j) _ hε'
  choose a₀ h₀ k₀ ha₀ hh₀ hk₀ ha₀' hh₀' hk₀' he₀ using key0
  choose a₁ k₁ h₁ ha₁ hk₁ hh₁ ha₁' hk₁' hh₁' he₁ using key1
  have hF (j) : (∫ z, ‖(χ z : ℂ) * c z j‖ ^ 2) + ∫ z, ‖((1 - χ z : ℝ) : ℂ) * c z j‖ ^ 2 ≤
      ∫ z, ‖c z j‖ ^ 2 := by
    rw [← integral_add (integrable_norm_sq (by fun_prop)
      ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz)) (integrable_norm_sq (by fun_prop)
      ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz))]
    refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (integrable_norm_sq (hcj j) (hcsj j)) (.of_forall fun z => ?_)
    simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
    rw [← add_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hχ1 z).1, (hχ1 z).2])
  have hS : ∑ j, ∫ z, ‖c z j‖ ^ 2 = ∫ z, ‖c z‖ ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => integrable_norm_sq (hcj j) (hcsj j)]
    simp only [EuclideanSpace.norm_sq_eq]
  have key {A A' : Fin g → ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
      (hA : ∀ j, Continuous (A j) ∧ HasCompactSupport (A j))
      (hA' : ∀ j, Continuous (A' j) ∧ HasCompactSupport (A' j))
      (h : ∀ j, ∫ z, ‖A j z‖ ^ 2 ≤ B * ∫ z, ‖(χ z : ℂ) * c z j‖ ^ 2)
      (h' : ∀ j, ∫ z, ‖A' j z‖ ^ 2 ≤ B * ∫ z, ‖((1 - χ z : ℝ) : ℂ) * c z j‖ ^ 2) :
      ∫ z, ‖(WithLp.toLp 2 fun j => A j z + A' j z : EuclideanSpace ℂ (Fin g))‖ ^ 2 ≤
        2 * (B * ∫ z, ‖c z‖ ^ 2) := by
    rw [← hS, Finset.mul_sum]
    exact integral_norm_sq_le hA hA' fun j => (add_le_add (h j) (h' j)).trans
      ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (hF j) hB))
  refine ⟨fun z => .toLp 2 fun j => a₀ j z + a₁ j z, fun z => .toLp 2 fun j => h₀ j z + h₁ j z,
    fun z => .toLp 2 fun j => k₀ j z + k₁ j z,
    fun j => ⟨⟨(ha₀ j).1.add (ha₁ j).1, (ha₀ j).2.1.add (ha₁ j).2.1, ?_⟩,
      ⟨(hh₀ j).1.add (hh₁ j).1, (hh₀ j).2.1.add (hh₁ j).2.1, fun z hz => ?_⟩,
      ⟨(hk₀ j).1.add (hk₁ j).1, (hk₀ j).2.1.add (hk₁ j).2.1, fun z hz => ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact (tsupport_add _ _).trans (union_subset ((ha₀ j).2.2.trans fun z hz => .inl hz)
      ((ha₁ j).2.2.trans fun z hz => .inr hz))
  · by_cases h2 : h₀ j z = 0
    · exact .inr ((hh₁ j).2.2 z fun h3 => hz (by simp [h2, h3]))
    · exact .inl ((hh₀ j).2.2 z h2)
  · by_cases h2 : k₀ j z = 0
    · exact .inr ((hk₁ j).2.2 z fun h3 => hz (by simp [h2, h3]))
    · exact .inl ((hk₀ j).2.2 z h2)
  · refine (key (by positivity) (fun j => ⟨(ha₀ j).1.continuous, (ha₀ j).2.1⟩)
      (fun j => ⟨(ha₁ j).1.continuous, (ha₁ j).2.1⟩) ha₀' ha₁').trans_eq (by ring)
  · refine (key hC.le (fun j => ⟨(hh₀ j).1.continuous, (hh₀ j).2.1⟩)
      (fun j => ⟨(hh₁ j).1.continuous, (hh₁ j).2.1⟩) hh₀' hh₁').trans_eq (by ring)
  · refine (key hC.le (fun j => ⟨(hk₀ j).1.continuous, (hk₀ j).2.1⟩)
      (fun j => ⟨(hk₁ j).1.continuous, (hk₁ j).2.1⟩) hk₀' hk₁').trans_eq (by ring)
  · have h2 (j) := continuous_error (hm j) (ha₀ j).1 (ha₀ j).2.1
      (f := fun z => (χ z : ℂ) * c z j) (by fun_prop)
      ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz) (hh₀ j).1.continuous (hh₀ j).2.1
      (hk₀ j).1.continuous (hk₀ j).2.1
    have h3 (j) := continuous_error (hm j) (ha₁ j).1 (ha₁ j).2.1
      (f := fun z => ((1 - χ z : ℝ) : ℂ) * c z j) (by fun_prop)
      ((hcsj j).mono fun z hz => right_ne_zero_of_mul hz) (hk₁ j).1.continuous (hk₁ j).2.1
      (hh₁ j).1.continuous (hh₁ j).2.1
    have h4 := integral_norm_sq_le h2 h3 fun j => add_le_add (he₀ j) (he₁ j)
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_)) (h4.trans ?_)
    · refine congrArg (‖·‖ ^ 2) (PiLp.ext fun j => ?_)
      have h5 (x : ℂ) : fderiv ℝ (fun z => a₀ j z + a₁ j z) z x =
          fderiv ℝ (a₀ j) z x + fderiv ℝ (a₁ j) z x := by
        rw [fderiv_fun_add ((ha₀ j).1.differentiable (by simp) z)
          ((ha₁ j).1.differentiable (by simp) z)]
        rfl
      change fderiv ℝ (fun z => a₀ j z + a₁ j z) z I - I * fderiv ℝ (fun z => a₀ j z + a₁ j z) z 1 +
        I * (m j z.re * conj (a₀ j z + a₁ j z)) -
          (c z j + (h₀ j z + h₁ j z) + (k₀ j z + k₁ j z)) = _
      rw [h5, h5, map_add]
      push_cast
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h5 : ε / (4 * (g + 1)) * (4 * (g + 1)) = ε := by field_simp
      linarith

end FloerAnalysis
