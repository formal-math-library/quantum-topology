/-
Decay of periodic functions on long cylinders from the equation of their slices.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Interpolation
import Canon.Lemmas.EmbeddedContact.Ends.Slices
import Canon.Lemmas.SpectralFlow.GapDecay

/-!
# Decay of periodic functions on long cylinders

Let the slices of periodic functions on long cylinders solve the flow equation of a symmetric
operator with a gap, up to a small error.  Then the slices decay exponentially in the distance from
the ends, and if all derivatives are bounded, the functions decay with all derivatives.

## Main results

* `EmbeddedContact.Ends.exists_norm_slice_le`: the decay of the slices.
* `EmbeddedContact.Ends.HasDepthDecay.of_norm_slice_le`: **the decay of the functions**.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

section Operator

variable {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S) {J : Set ℝ} {f : ℝ × ℝ → ℂ}
  (hf : IsPeriodicOn J f) (hJ : IsOpen J)
include hS hf hJ

theorem isPeriodicOn_loopOperator :
    IsPeriodicOn J fun z => -I * fderiv ℝ f z (0, 1) - S z.2 (f z) where
  contDiffOn := (contDiffOn_const.mul (hf.fderiv hJ _).contDiffOn).sub
    ((hS.contDiff.comp contDiff_snd).contDiffOn.clm_apply hf.contDiffOn)
  map_add_one s t hs := by
    rw [(hf.fderiv hJ _).map_add_one s t hs, hf.map_add_one s t hs, hS.periodic]

/-- The operator of an orbit on slices. -/
theorem loopOperator_slice {s : ℝ} (hs : s ∈ J) : loopOperator hS (slice f s) =
    slice (fun z => -I * fderiv ℝ f z (0, 1) - S z.2 (f z)) s := by
  refine Subtype.ext (funext fun t => ?_)
  rw [slice_apply (isPeriodicOn_loopOperator hS hf hJ) hJ hs, loopOperator_apply,
    slice_apply hf hJ hs, ← slice_apply (hf.fderiv hJ _) hJ hs, ← loopDeriv_slice hf hJ hs]
  rfl

end Operator

/-- A loop with small norm and bounded second derivative is small. -/
theorem norm_apply_le_of_second {f : loops} {B : ℝ}
    (hB : ∀ t, ‖(loopDeriv (loopDeriv f) : ℝ → ℂ) t‖ ≤ B) (t : ℝ) :
    ‖(f : ℝ → ℂ) t‖ ≤ 2 * ‖f‖ + 2 * √(B * ‖f‖) := by
  refine (norm_apply_le f t).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _)
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, inner_loopDeriv]
  have h := abs_real_inner_le_norm f (loopDeriv (loopDeriv f))
  have h1 := mul_le_mul_of_nonneg_left (norm_le_of_forall_le hB) (norm_nonneg f)
  linarith [neg_le_abs ⟪f, loopDeriv (loopDeriv f)⟫]

variable {ι : Type*} {R : ι → ℝ} {f : ι → ℝ × ℝ → ℂ} {δ δ' : ℝ}

/-- The heights between `-R` and `R`. -/
theorem isOpen_abs_lt (R : ℝ) : IsOpen {s : ℝ | |s| < R} :=
  isOpen_lt continuous_abs continuous_const

theorem abs_depth_sub_le (R : ℝ) (x y : ℝ × ℝ) : |R - |x.1| - (R - |y.1|)| ≤ ‖x - y‖ := by
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (norm_fst_le (y - x))

/-- **The decay of the slices** which solve the flow equation of an operator with a gap, up to a
small error, at a distance `c₀` from the ends. -/
theorem exists_norm_slice_le {T : Module.End ℝ loops} (hT : T.IsSymmetric) {g ε c₀ : ℝ}
    (hgap : ∀ v, g * ‖v‖ ≤ ‖T v‖) (hδ : 0 < δ) (hg : 4 * δ < g) (hε0 : 0 ≤ ε)
    (hε : ε * (1 + 1 / g) ≤ 1 / 4) (hc₀ : 0 < c₀) (hf : ∀ i, IsPeriodicOn {s | |s| < R i} (f i))
    (hTc : ∀ i, ContinuousOn (fun s => T (slice (f i) s)) {s | |s| < R i})
    (hM : ∀ c > 0, ∃ M, ∀ i s, c ≤ R i - |s| → ‖slice (f i) s‖ ≤ M)
    (hTM : ∃ M, ∀ i s, c₀ ≤ R i - |s| → ‖T (slice (f i) s)‖ ≤ M)
    (he : ∃ M, ∀ i s, c₀ ≤ R i - |s| →
      ‖slice (fun z => fderiv ℝ (f i) z (1, 0)) s - T (slice (f i) s)‖ ≤
        ε * ‖slice (f i) s‖ + M * Real.exp (-δ * (R i - |s|))) {c : ℝ} (hc : 0 < c) :
    ∃ C, ∀ i s, c ≤ R i - |s| → ‖slice (f i) s‖ ≤ C * Real.exp (-δ * (R i - |s|)) := by
  obtain ⟨C, hC⟩ := SpectralFlow.exists_norm_le_exp hT hgap hδ hg hε
  obtain ⟨M₀, hM₀⟩ := hM c₀ hc₀
  obtain ⟨M₁, hM₁⟩ := hTM
  obtain ⟨M₂, hM₂⟩ := he
  obtain ⟨M₃, hM₃⟩ := hM c hc
  set M := |M₀| + |M₁| + |M₂| with hMdef
  refine ⟨max (|C| * M * (2 * Real.exp (δ * c₀))) (|M₃| * Real.exp (δ * (c₀ + 1))),
    fun i s hs => ?_⟩
  have hM0 : 0 ≤ M := by positivity
  rcases le_total (c₀ + 1) (R i - |s|) with h | h
  · have hs1 := abs_le.1 (show |s| ≤ R i - c₀ - 1 by linarith)
    have hsub {t : ℝ} (ht : t ∈ Icc (-(R i - c₀)) (R i - c₀)) : c₀ ≤ R i - |t| := by
      linarith [abs_le.2 ht]
    have hlt {t : ℝ} (ht : t ∈ Icc (-(R i - c₀)) (R i - c₀)) : t ∈ {s | |s| < R i} := by
      show |t| < R i
      linarith [hsub ht]
    have hab : -(R i - c₀) ≤ R i - c₀ := by linarith
    have h0 := hsub (left_mem_Icc.2 hab)
    have h1 := hsub (right_mem_Icc.2 hab)
    have h2 := hC (-(R i - c₀)) (R i - c₀) M (slice (f i))
      (fun t => slice (fun z => fderiv ℝ (f i) z (1, 0)) t - T (slice (f i) t))
      (fun t ht => ?_) ((hTc i).mono fun t ht => hlt ht) (fun t ht => ?_)
      ((hM₀ i _ h0).trans ?_) ((hM₁ i _ h0).trans ?_) ((hM₀ i _ h1).trans ?_)
      ((hM₁ i _ h1).trans ?_) s (by linarith) (by linarith)
    · refine h2.trans ?_
      have h3 {x : ℝ} (hx : R i - |s| - c₀ ≤ x) :
          Real.exp (-δ * x) ≤ Real.exp (δ * c₀) * Real.exp (-δ * (R i - |s|)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have h4 := add_le_add (h3 (x := s - -(R i - c₀)) (by linarith [neg_abs_le s]))
        (h3 (x := R i - c₀ - s) (by linarith [le_abs_self s]))
      have h5 := mul_le_mul_of_nonneg_right (le_max_left (|C| * M * (2 * Real.exp (δ * c₀)))
        (|M₃| * Real.exp (δ * (c₀ + 1)))) (Real.exp_pos (-δ * (R i - |s|))).le
      have h6 := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hM0) h4 (by positivity)
        (by positivity)
      linarith
    · rw [add_sub_cancel]
      exact (hasDerivAt_slice (hf i) (isOpen_abs_lt _) (hlt ht)).hasDerivWithinAt
    · refine (hM₂ i t (hsub ht)).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε0
      · refine mul_le_mul (by linarith [le_abs_self M₂, abs_nonneg M₀, abs_nonneg M₁]) ?_
          (Real.exp_pos _).le hM0
        rcases abs_cases t with h3 | h3
        · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
          exact Real.exp_le_exp.2 (by nlinarith)
        · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
          exact Real.exp_le_exp.2 (by nlinarith)
    all_goals linarith [le_abs_self M₀, le_abs_self M₁, abs_nonneg M₀, abs_nonneg M₁, abs_nonneg M₂]
  · refine (hM₃ i s hs).trans ((le_abs_self M₃).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg M₃) (Real.one_le_exp (by nlinarith))

/-- **The decay of the functions.**  If the slices decay and all derivatives are bounded, then the
functions decay with all derivatives. -/
theorem HasDepthDecay.of_norm_slice_le (hf : ∀ i, IsPeriodicOn {s | |s| < R i} (f i))
    (hb : HasDepthDecay (fun i z => R i - |z.1|) 0 f) (hδ : 0 ≤ δ)
    (hd : ∀ c > 0, ∃ C, ∀ i s, c ≤ R i - |s| →
      ‖slice (f i) s‖ ≤ C * Real.exp (-δ * (R i - |s|))) (hδ' : δ' < δ / 2) :
    HasDepthDecay (fun i z => R i - |z.1|) δ' f := by
  refine hb.of_norm_le (fun i => abs_depth_sub_le (R i)) (fun i x hx => (hf i).contDiffAt
    (isOpen_abs_lt _) (show |x.1| < R i by linarith)) (fun c hc => ?_) (by linarith) hδ'
  obtain ⟨C, hC⟩ := hd c hc
  obtain ⟨B, hB⟩ := hb 2 c hc
  refine ⟨2 * |C| + 2 * √(|B| * |C|), fun i z hz => ?_⟩
  have hJ := isOpen_abs_lt (R i)
  have hz' : z.1 ∈ {s | |s| < R i} := show |z.1| < R i by linarith
  have h1 (t : ℝ) : ‖(loopDeriv (loopDeriv (slice (f i) z.1)) : ℝ → ℂ) t‖ ≤ |B| := by
    have h2 := hB i (z.1, t) hz
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at h2
    have h3 : DifferentiableAt ℝ (fderiv ℝ (f i)) (z.1, t) :=
      (((hf i).contDiffAt hJ (z := (z.1, t)) hz').fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
    rw [loopDeriv_slice (hf i) hJ hz', loopDeriv_slice ((hf i).fderiv hJ _) hJ hz',
      slice_apply (((hf i).fderiv hJ _).fderiv hJ _) hJ hz',
      fderiv_clm_apply h3 (differentiableAt_const _)]
    have h4 := (fderiv ℝ (fderiv ℝ (f i)) (z.1, t)).le_opNorm₂ (0, 1) (0, 1)
    simp only [Prod.norm_def, norm_zero, norm_one, zero_le_one, sup_of_le_right, mul_one] at h4
    simpa using h4.trans (h2.trans (le_abs_self B))
  have h2 := norm_apply_le_of_second h1 z.2
  rw [slice_apply (hf i) hJ hz'] at h2
  have h3 := (hC i z.1 hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have h4 : Real.exp (-δ * (R i - |z.1|)) = Real.exp (-(δ / 2) * (R i - |z.1|)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h5 : Real.exp (-(δ / 2) * (R i - |z.1|)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h6 := Real.exp_pos (-(δ / 2) * (R i - |z.1|))
  have h7 : √(|B| * ‖slice (f i) z.1‖) ≤
      √(|B| * |C|) * Real.exp (-(δ / 2) * (R i - |z.1|)) := by
    rw [← Real.sqrt_sq h6.le, ← Real.sqrt_mul (by positivity), mul_assoc, ← h4]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (abs_nonneg B))
  rw [h4] at h3
  have h8 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h6.le h5) (abs_nonneg C)
  rw [← sq] at h8
  linarith

end EmbeddedContact.Ends
