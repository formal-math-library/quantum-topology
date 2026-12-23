/-
Means of labels over parts of the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.Sheets.MapKernel
import Canon.Lemmas.BareCurves.Sheets.Unordered

/-!
# Means of labels

The mean of the labels over the part of the domain that a map carries to some part of the target
does not depend on the point of the domain.  It depends continuously on the map, also if this part
becomes small.

## Main definitions

* `BareCurves.meanWeight`: the weight of a point in a mean.
* `BareCurves.Labels.mean`: the mean of the labels.

## Main results

* `BareCurves.Labels.isContinuous_integral_mul`: integrals of functions of the labels are
  continuous.
* `BareCurves.Labels.isContinuous_mean`: the mean is continuous.
* `BareCurves.Labels.mean_mem`: it is in each closed convex set that contains `0` and the labels.
* `BareCurves.Labels.apply_mean`, `BareCurves.Labels.mean_eq`: labels that do not depend on the
  point are not changed.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {L : Set X} {N m : ℕ} (D : Labels σ J L N (Fin m → ℝ))
  (μ : ℝ → ∀ u : BareMap L, Measure u.carrier)

/-- The weight of the point `p` in a mean over the part of the domain of `v` where `φ` is positive.
If this part is smaller than `c`, then the points where `e` is positive count, too. -/
def meanWeight (φ e : X → ℝ) (c t : ℝ) (v : BareMap L) (p : v.carrier) : ℝ :=
  let a := ∫ p, φ (v.toFun p) ∂μ t v
  let b := ∫ p, e (v.toFun p) ∂μ t v
  φ (v.toFun p) / max a c + (1 - a / max a c) * (e (v.toFun p) / max b c)

namespace Labels

/-- **The mean** of the labels. -/
def mean (φ e : X → ℝ) (c t : ℝ) (v : BareMap L) (k : Fin N) (j : Fin m) : ℝ :=
  ∫ p, meanWeight μ φ e c t v p * D.label t v k p j ∂μ t v

variable {D μ} {φ e : X → ℝ} {c B : ℝ}

/-- **Integrals of functions of the labels** are continuous. -/
theorem isContinuous_integral_mul (hμ : HasLimits σ J μ)
    (hB : ∀ t v k p, ‖D.label t v k p‖ ≤ B) (hφ : Continuous φ) {Z : Type*} [TopologicalSpace Z]
    {z : ℝ → BareMap L → Fin N → Z} (hz : D.IsContinuous z) {G : (Fin m → ℝ) × Z → ℝ}
    (hG : Continuous G) :
    D.IsContinuous fun t v k => ∫ p, φ (v.toFun p) * G (D.label t v k p, z t v k) ∂μ t v := by
  intro t u k P
  have ha : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  have hc (t : ℝ) (v : BareMap L) (l : Fin N) (y : Z) :
      Continuous fun p => φ (v.toFun p) * G (D.label t v l p, y) :=
    (hφ.comp v.continuous_toFun).mul (hG.comp ((D.contMDiff t v l).continuous.prodMk
      continuous_const))
  -- the integrands are bounded
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hφ.comp u.continuous_toFun).continuousOn
  have h1 : ∀ᶠ x in D.near t u k P, ∀ p, |φ (x.1.2.1.toFun p)| ≤ B₁ + 1 := by
    filter_upwards [ha.eventually (Sheets.eventually_isNear hφ isOpen_univ (subset_univ _)
      one_pos)] with x hx p
    obtain ⟨p', -, h2⟩ := hx.exists_abs_sub_le p (by simp)
    have h3 := hB₁ p' (mem_univ p')
    rw [Real.norm_eq_abs] at h3
    exact (sub_le_iff_le_add'.1 (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add h3 h2)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : Fin m → ℝ) B).exists_bound_of_continuousOn
    (hG.comp (Continuous.prodMk_left (z t u k))).continuousOn
  have h2 : ∀ᶠ z' in 𝓝 (z t u k), ∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) B,
      |G (y, z')| < B₂ + 1 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y hy => ?_
    have h3 : Continuous fun x : Z × (Fin m → ℝ) => |G (x.2, x.1)| :=
      (hG.comp continuous_swap).abs
    exact h3.continuousAt.eventually_lt_const ((hB₂ y hy).trans_lt (lt_add_one _))
  refine hμ.tendsto_integral (B := (B₁ + 1) * (B₂ + 1)) ha (fun x => hc _ _ _ _) ?_ (hc _ _ _ _)
    fun O hO hP ε hε => eventually_forall_abs_sub_le (fun l hl a ha' a₀ ha₀ => ?_) hε
  · filter_upwards [h1, (hz t u k P).eventually h2] with x h3 h4 p
    rw [abs_mul]
    exact mul_le_mul (h3 p) (h4 _ (by simpa using hB _ _ _ p)).le (abs_nonneg _)
      ((abs_nonneg _).trans (h3 p))
  · have key {Y : Type} [PseudoMetricSpace Y] {f : _ → u.carrier → Y} {g : u.carrier → Y}
        (hg : Continuous g) (h : ∀ ε > 0, ∀ᶠ x in D.near t u k P, ∀ p ∉ O, dist (f x p) (g p) ≤ ε) :
        Tendsto (fun x => f x (a x)) l (𝓝 (g a₀)) := by
      refine ((hg.tendsto a₀).comp ha₀).congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
      filter_upwards [hl (h (ε / 2) (half_pos hε))] with x hx
      rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
      exact (hx _ (ha' x)).trans_lt (half_lt_self hε)
    have h3 := key (f := fun x p => φ (x.1.2.1.toFun (x.1.2.2 p)))
      (hφ.comp u.continuous_toFun) fun ε hε => ha.eventually
        ((Sheets.eventually_isNear hφ hO hP hε).mono fun q hq => hq.abs_sub_le)
    have h4 := key (f := fun x p => D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p))
      (D.contMDiff t u k).continuous fun ε hε => mem_near.2
        ⟨O, hO, hP, ε, hε, .of_forall fun _ _ h p hp => (dist_eq_norm _ _).trans_le (h p hp)⟩
    simpa using (h3.mul ((hG.tendsto _).comp (h4.prodMk_nhds ((hz t u k P).mono_left hl)))).sub
      (((hc t u k (z t u k)).tendsto a₀).comp ha₀)

variable {t : ℝ} {v : BareMap L} {k : Fin N}

private theorem continuous_meanWeight (hφ : Continuous φ) (he : Continuous e) :
    Continuous (meanWeight μ φ e c t v) :=
  ((hφ.comp v.continuous_toFun).div_const _).add
    (((he.comp v.continuous_toFun).div_const _).const_mul _)

/-- The mean of a function on the domain. -/
private theorem integral_meanWeight_mul [IsFiniteMeasure (μ t v)] (hφ : Continuous φ)
    (he : Continuous e) {g : v.carrier → ℝ} (hg : Continuous g) :
    ∫ p, meanWeight μ φ e c t v p * g p ∂μ t v =
      (∫ p, φ (v.toFun p) * g p ∂μ t v) / max (∫ p, φ (v.toFun p) ∂μ t v) c +
        (1 - (∫ p, φ (v.toFun p) ∂μ t v) / max (∫ p, φ (v.toFun p) ∂μ t v) c) *
          ((∫ p, e (v.toFun p) * g p ∂μ t v) / max (∫ p, e (v.toFun p) ∂μ t v) c) := by
  have h1 {f : X → ℝ} (hf : Continuous f) : Integrable (fun p => f (v.toFun p) * g p) (μ t v) :=
    ((hf.comp v.continuous_toFun).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 := integral_add ((h1 hφ).div_const (max (∫ p, φ (v.toFun p) ∂μ t v) c))
    (((h1 he).div_const (max (∫ p, e (v.toFun p) ∂μ t v) c)).const_mul
      (1 - (∫ p, φ (v.toFun p) ∂μ t v) / max (∫ p, φ (v.toFun p) ∂μ t v) c))
  rw [integral_const_mul, integral_div, integral_div] at h2
  refine (integral_congr_ae (.of_forall fun p => ?_)).trans h2
  simp only [meanWeight]
  ring

/-- **The mean** is continuous. -/
theorem isContinuous_mean (hμ : HasLimits σ J μ) (hB : ∀ t v k p, ‖D.label t v k p‖ ≤ B)
    (hφ : Continuous φ) (he : Continuous e) (hc : 0 < c) : D.IsContinuous (D.mean μ φ e c) := by
  have := hμ.1
  have h1 {f : X → ℝ} (hf : Continuous f) :
      D.IsContinuous fun t v _ => ∫ p, f (v.toFun p) ∂μ t v := by
    simpa using isContinuous_integral_mul hμ hB hf (z := fun _ _ _ => ())
      (fun _ _ _ _ => tendsto_const_nhds) (G := fun _ => 1) continuous_const
  have h2 {f : X → ℝ} (hf : Continuous f) (j : Fin m) :
      D.IsContinuous fun t v k => ∫ p, f (v.toFun p) * D.label t v k p j ∂μ t v :=
    isContinuous_integral_mul hμ hB hf (z := fun _ _ _ => ())
      (fun _ _ _ _ => tendsto_const_nhds) (G := fun x => x.1 j) (by fun_prop)
  have h3 (t : ℝ) (v : BareMap L) (k : Fin N) (j : Fin m) :=
    integral_meanWeight_mul (μ := μ) (c := c) (t := t) hφ he
      ((continuous_apply j).comp (D.contMDiff t v k).continuous)
  intro t u k P
  refine tendsto_pi_nhds.2 fun j => ?_
  have h4 {f : X → ℝ} (hf : Continuous f) := (h1 hf t u k P).max (tendsto_const_nhds (x := c))
  have h5 (x : ℝ) : max x c ≠ 0 := (hc.trans_le (le_max_right _ _)).ne'
  simp only [mean, comp_apply] at h3 ⊢
  simp only [h3]
  exact ((h2 hφ j t u k P).div (h4 hφ) (h5 _)).add
    ((((h1 hφ t u k P).div (h4 hφ) (h5 _)).const_sub 1).mul
      ((h2 he j t u k P).div (h4 he) (h5 _)))

section Finite

variable [IsFiniteMeasure (μ t v)]

/-- A linear function of the mean is the mean of its values. -/
private theorem apply_mean_eq_integral (hφ : Continuous φ) (he : Continuous e)
    (f : (Fin m → ℝ) →L[ℝ] ℝ) : f (D.mean μ φ e c t v k) =
      ∫ p, meanWeight μ φ e c t v p * f (D.label t v k p) ∂μ t v := by
  have h1 : Continuous fun p => meanWeight μ φ e c t v p • D.label t v k p :=
    (continuous_meanWeight hφ he).smul (D.contMDiff t v k).continuous
  have h2 := h1.integrable_of_hasCompactSupport (μ := μ t v) (HasCompactSupport.of_compactSpace _)
  have h3 : D.mean μ φ e c t v k = ∫ p, meanWeight μ φ e c t v p • D.label t v k p ∂μ t v :=
    funext fun j =>
      (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).integral_comp_comm h2
  rw [h3, ← f.integral_comp_comm h2]
  simp

/-- The weights together. -/
private theorem integral_meanWeight (hφ : Continuous φ) (he : Continuous e) :
    ∫ p, meanWeight μ φ e c t v p ∂μ t v =
      (∫ p, φ (v.toFun p) ∂μ t v) / max (∫ p, φ (v.toFun p) ∂μ t v) c +
        (1 - (∫ p, φ (v.toFun p) ∂μ t v) / max (∫ p, φ (v.toFun p) ∂μ t v) c) *
          ((∫ p, e (v.toFun p) ∂μ t v) / max (∫ p, e (v.toFun p) ∂μ t v) c) := by
  simpa using integral_meanWeight_mul (μ := μ) (c := c) (t := t) (v := v) (g := fun _ => 1) hφ he
    continuous_const

/-- **The mean** is in each closed convex set that contains `0` and the labels. -/
theorem mean_mem (hφ : Continuous φ) (he : Continuous e) (hφ0 : ∀ x, 0 ≤ φ x) (he0 : ∀ x, 0 ≤ e x)
    (hc : 0 < c) {C : Set (Fin m → ℝ)} (hC : Convex ℝ C) (hC' : IsClosed C) (h0 : 0 ∈ C)
    (h : ∀ p, D.label t v k p ∈ C) : D.mean μ φ e c t v k ∈ C := by
  by_contra h1
  obtain ⟨f, s, hf, hs⟩ := geometric_hahn_banach_closed_point hC hC' h1
  have hs0 : 0 < s := by simpa using hf 0 h0
  have h2 (x : ℝ) : x / max x c ≤ 1 :=
    div_le_one_of_le₀ (le_max_left _ _) (hc.le.trans (le_max_right _ _))
  have h3 (x : ℝ) : 0 < max x c := hc.trans_le (le_max_right _ _)
  have h4 (p : v.carrier) : 0 ≤ meanWeight μ φ e c t v p :=
    add_nonneg (div_nonneg (hφ0 _) (h3 _).le)
      (mul_nonneg (sub_nonneg.2 (h2 _)) (div_nonneg (he0 _) (h3 _).le))
  have h5 : ∫ p, meanWeight μ φ e c t v p ∂μ t v ≤ 1 := by
    rw [integral_meanWeight hφ he]
    nlinarith [h2 (∫ p, φ (v.toFun p) ∂μ t v), h2 (∫ p, e (v.toFun p) ∂μ t v)]
  have h6 := continuous_meanWeight (μ := μ) (c := c) (t := t) (v := v) hφ he
  refine hs.not_ge ?_
  calc f (D.mean μ φ e c t v k) = ∫ p, meanWeight μ φ e c t v p * f (D.label t v k p) ∂μ t v :=
        apply_mean_eq_integral hφ he f
    _ ≤ ∫ p, meanWeight μ φ e c t v p * s ∂μ t v :=
        integral_mono ((h6.mul (f.continuous.comp (D.contMDiff t v
          k).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((h6.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun p =>
              mul_le_mul_of_nonneg_left (hf _ (h p)).le (h4 p)
    _ = (∫ p, meanWeight μ φ e c t v p ∂μ t v) * s := integral_mul_const _ _
    _ ≤ s := mul_le_of_le_one_left hs0.le h5

/-- If a linear function of the labels does not depend on the point where `e` is not zero, then it
has the same value at the mean. -/
theorem apply_mean (hφ : Continuous φ) (he : Continuous e) (hφe : ∀ x, φ x ≠ 0 → e x ≠ 0)
    (hc : 0 < c) (hc' : c ≤ ∫ p, e (v.toFun p) ∂μ t v) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : (Fin m → ℝ) →ₗ[ℝ] F) {y : F}
    (h : ∀ p, e (v.toFun p) ≠ 0 → A (D.label t v k p) = y) : A (D.mean μ φ e c t v k) = y := by
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun g => ?_
  have h1 (p : v.carrier) : meanWeight μ φ e c t v p * g (A (D.label t v k p)) =
      meanWeight μ φ e c t v p * g y := by
    by_cases h2 : e (v.toFun p) = 0
    · simp [meanWeight, h2, not_not.1 (mt (hφe (v.toFun p)) (not_not.2 h2))]
    · rw [h p h2]
  refine (apply_mean_eq_integral hφ he (g.comp A.toContinuousLinearMap)).trans ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', h1,
    integral_mul_const, integral_meanWeight hφ he, max_eq_left hc', div_self (hc.trans_le hc').ne',
    mul_one, add_sub_cancel, one_mul]

end Finite

/-- A coordinate of the labels that does not depend on the point where `φ` is not zero is the one of
the mean. -/
theorem mean_eq (hc : 0 < c) (hc' : c ≤ ∫ p, φ (v.toFun p) ∂μ t v) {y : ℝ} {j : Fin m}
    (h : ∀ p, φ (v.toFun p) ≠ 0 → D.label t v k p j = y) : D.mean μ φ e c t v k j = y := by
  have h0 := (hc.trans_le hc').ne'
  have h1 (p : v.carrier) : meanWeight μ φ e c t v p * D.label t v k p j =
      φ (v.toFun p) / (∫ p, φ (v.toFun p) ∂μ t v) * y := by
    simp only [meanWeight, max_eq_left hc', div_self h0, sub_self, zero_mul, add_zero]
    by_cases h2 : φ (v.toFun p) = 0
    · simp [h2]
    · rw [h p h2]
  simp only [mean, h1, integral_mul_const, integral_div, div_self h0, one_mul]

end Labels

end BareCurves
