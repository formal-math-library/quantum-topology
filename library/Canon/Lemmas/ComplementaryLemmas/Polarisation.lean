import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Sums of products of holomorphic and antiholomorphic functions

If `∑ i, f i x * conj (g i x)` vanishes for all `x` in a connected open set, for holomorphic
functions `f i` and `g i`, then `∑ i, f i x * conj (g i y)` vanishes for all `x` and `y`.
-/

open Set Filter Metric
open scoped Topology ComplexConjugate

namespace ComplementaryLemmas

/-- A function that is holomorphic on a disc around `0` and vanishes at the real points vanishes. -/
theorem eq_zero_of_forall_real {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (h : ∀ t : ℝ, |t| < r → f t = 0) {z : ℂ} (hz : z ∈ ball 0 r) : f z = 0 := by
  have hr : 0 < r := pos_of_mem_ball hz
  refine (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_ hz
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 ht)
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hr)] with t ht
  exact h t (by simpa using ht)

variable {ι : Type*} [Fintype ι] {D : Set ℂ} {f g : ι → ℂ → ℂ}

/-- **Polarisation.** -/
theorem sum_mul_conj_eq_zero (hDo : IsOpen D) (hD' : IsPreconnected D)
    (hf : ∀ i, DifferentiableOn ℂ (f i) D) (hg : ∀ i, DifferentiableOn ℂ (g i) D)
    (h : ∀ x ∈ D, ∑ i, f i x * conj (g i x) = 0) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) :
    ∑ i, f i x * conj (g i y) = 0 := by
  obtain ⟨r, hr, hb⟩ := isOpen_iff.1 hDo y hy
  have hD (z : ℂ) (hz : ‖z‖ < r) : D ∈ 𝓝 (y + z) :=
    hDo.mem_nhds (hb (by rwa [mem_ball_iff_norm, add_sub_cancel_left]))
  let Φ (z w : ℂ) : ℂ := ∑ i, f i (y + z) * conj (g i (y + conj w))
  have hΦ {z w : ℂ → ℂ} (hz : Differentiable ℂ z) (hw : Differentiable ℂ w) {t : ℂ}
      (h1 : ‖z t‖ < r) (h2 : ‖w t‖ < r) : DifferentiableAt ℂ (fun t => Φ (z t) (w t)) t := by
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.mul ?_ ?_
    · exact ((hf i).differentiableAt (hD _ h1)).comp t ((differentiableAt_const y).add (hz t))
    · have h3 : DifferentiableAt ℂ (fun u => g i (y + u)) (conj (w t)) :=
        ((hg i).differentiableAt (hD _ (by rwa [RCLike.norm_conj]))).comp (conj (w t))
          ((differentiableAt_const y).add differentiableAt_id)
      have h4 := h3.conj_conj
      rw [Complex.conj_conj] at h4
      exact h4.comp t (hw t)
  have hI (t s : ℂ) (ht : ‖t‖ < r / 2) (hs : ‖s‖ < r / 2) :
      ‖t + Complex.I * s‖ < r ∧ ‖t - Complex.I * s‖ < r := by
    have h1 : ‖Complex.I * s‖ < r / 2 := by rwa [norm_mul, Complex.norm_I, one_mul]
    exact ⟨(norm_add_le _ _).trans_lt (by linarith), (norm_sub_le _ _).trans_lt (by linarith)⟩
  have hre (s : ℝ) (hs : |s| < r / 2) (t : ℂ) (ht : t ∈ ball 0 (r / 2)) :
      Φ (t + Complex.I * s) (t - Complex.I * s) = 0 := by
    refine eq_zero_of_forall_real (f := fun t => Φ (t + Complex.I * s) (t - Complex.I * s))
      (fun t ht => ?_) (fun t ht => ?_) ht
    · obtain ⟨h1, h2⟩ := hI t s (mem_ball_zero_iff.1 ht) (by rwa [Complex.norm_real])
      exact (hΦ (z := fun t => t + Complex.I * s) (w := fun t => t - Complex.I * s)
        (by fun_prop) (by fun_prop) h1 h2).differentiableWithinAt
    · obtain ⟨h1, -⟩ := hI t s (by rwa [Complex.norm_real]) (by rwa [Complex.norm_real])
      have h2 : conj ((t : ℂ) - Complex.I * s) = t + Complex.I * s := by simp
      simp only [Φ, h2]
      exact h _ (mem_of_mem_nhds (hD _ h1))
  have hco (t s : ℂ) (ht : t ∈ ball 0 (r / 2)) (hs : s ∈ ball 0 (r / 2)) :
      Φ (t + Complex.I * s) (t - Complex.I * s) = 0 := by
    refine eq_zero_of_forall_real (f := fun s => Φ (t + Complex.I * s) (t - Complex.I * s))
      (fun s hs => ?_) (fun s hs => hre s hs t ht) hs
    obtain ⟨h1, h2⟩ := hI t s (mem_ball_zero_iff.1 ht) (mem_ball_zero_iff.1 hs)
    exact (hΦ (z := fun s => t + Complex.I * s) (w := fun s => t - Complex.I * s)
      (by fun_prop) (by fun_prop) h1 h2).differentiableWithinAt
  have hF : DifferentiableOn ℂ (fun x => ∑ i, f i x * conj (g i y)) D :=
    DifferentiableOn.fun_sum fun i _ => (hf i).mul_const _
  refine (hF.analyticOnNhd hDo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hD' hy ?_ hx
  filter_upwards [ball_mem_nhds y hr] with x hx
  have h1 : ‖(x - y) / 2‖ < r / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_lt_div_of_pos_right (mem_ball_iff_norm.1 hx) two_pos
  have h2 := hco ((x - y) / 2) (-Complex.I * ((x - y) / 2)) (mem_ball_zero_iff.2 h1)
    (mem_ball_zero_iff.2 (by rwa [norm_mul, norm_neg, Complex.norm_I, one_mul]))
  have h3 : Complex.I * (-Complex.I * ((x - y) / 2)) = (x - y) / 2 := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [h3, add_halves, sub_self] at h2
  rw [Pi.zero_apply]
  simpa only [Φ, map_zero, add_zero, add_sub_cancel] using h2

/-- Polarisation of an equation between two sums. -/
theorem sum_mul_conj_eq {κ : Type*} [Fintype κ] {f' g' : κ → ℂ → ℂ} (hDo : IsOpen D)
    (hD' : IsPreconnected D) (hf : ∀ i, DifferentiableOn ℂ (f i) D)
    (hg : ∀ i, DifferentiableOn ℂ (g i) D) (hf' : ∀ k, DifferentiableOn ℂ (f' k) D)
    (hg' : ∀ k, DifferentiableOn ℂ (g' k) D)
    (h : ∀ x ∈ D, ∑ i, f i x * conj (g i x) = ∑ k, f' k x * conj (g' k x)) {x y : ℂ} (hx : x ∈ D)
    (hy : y ∈ D) : ∑ i, f i x * conj (g i y) = ∑ k, f' k x * conj (g' k y) := by
  have h1 := sum_mul_conj_eq_zero (f := Sum.elim f fun k x => -f' k x) (g := Sum.elim g g') hDo hD'
    (Sum.rec hf fun k => (hf' k).neg) (Sum.rec hg hg') (fun x hx => by
      rw [Fintype.sum_sum_type]
      simp [h x hx]) hx hy
  rw [Fintype.sum_sum_type] at h1
  simpa [add_neg_eq_zero] using h1

/-- Independent functions are combinations of the functions of any other decomposition of the same
sum. -/
theorem mem_span_of_sum_mul_conj_eq {X κ : Type*} [Fintype κ] {f g : ι → X → ℂ} {f' g' : κ → X → ℂ}
    (hg : LinearIndependent ℂ g)
    (h : ∀ x y, ∑ i, f i x * conj (g i y) = ∑ k, f' k x * conj (g' k y)) (i : ι) :
    f i ∈ Submodule.span ℂ (range f') := by
  classical
  let N := (Submodule.span ℂ (range f')).comap (Fintype.linearCombination ℂ f)
  have hN : N = ⊤ := by
    by_contra hN
    obtain ⟨φ, hφ, hφN⟩ := Submodule.exists_le_ker_of_lt_top N (lt_top_iff_ne_top.2 hN)
    have h1 (y : X) : (fun i => conj (g i y)) ∈ N := by
      have h2 : Fintype.linearCombination ℂ f (fun i => conj (g i y)) =
          ∑ k, conj (g' k y) • f' k := funext fun x => by
        simpa [Fintype.linearCombination_apply, mul_comm] using h x y
      rw [Submodule.mem_comap, h2]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have h2 := Fintype.linearIndependent_iff.1 hg (fun i => conj (φ (Pi.single i 1)))
      (funext fun y => by
        have h3 := congrArg conj (LinearMap.mem_ker.1 (hφN (h1 y)))
        rw [← (Pi.basisFun ℂ ι).sum_repr fun i => conj (g i y)] at h3
        simpa [mul_comm] using h3)
    exact hφ ((Pi.basisFun ℂ ι).ext fun i => by simpa using h2 i)
  have h1 : Pi.single i 1 ∈ N := hN ▸ Submodule.mem_top
  rwa [Submodule.mem_comap, Fintype.linearCombination_apply_single, one_smul] at h1

end ComplementaryLemmas
