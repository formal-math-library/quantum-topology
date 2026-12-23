/-
Integration by parts along vector fields.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Integration by parts along vector fields

Let `X` be a smooth vector field on an open set of a finite-dimensional space. In an integral
against a test function `g` the derivative of a function along `X` can be moved to `g`. So the
integral is bounded in terms of the function itself and the derivatives of `g`.

## Main results

* `FieldParts.abs_integral_mul_fderiv_le`: one derivative.
* `FieldParts.abs_integral_mul_fderiv_fderiv_le`: two derivatives.
* `FieldParts.exists_abs_integral_mul_le`: sums of derivatives of small functions.
* `FieldParts.exists_forall_abs_integral_mul_le`: the same, uniformly in the vector fields.
-/

open MeasureTheory Module Set Topology
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FieldParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U M : Set E} {X Y : E → E} {f g : E → ℝ}

/-- A function that is smooth on an open set and vanishes off a closed subset is smooth. -/
theorem contDiff_of_eq_zero {n : WithTop ℕ∞} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hM : IsClosed M) (hMU : M ⊆ U) (h0 : ∀ p ∉ M, f p = 0) : ContDiff ℝ n f := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hp)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hM.isOpen_compl.mem_nhds fun h => hp (hMU h)] with q hq using h0 q hq

/-- A test function and its derivative vanish off its support. -/
theorem eq_zero_of_notMem {g : E → F} (hgM : tsupport g ⊆ M) {p : E} (hp : p ∉ M) :
    g p = 0 ∧ fderiv ℝ g p = 0 :=
  have h := fun h => hp (hgM h)
  ⟨image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h⟩

omit [NormedSpace ℝ E] in
/-- A function that is continuous on a compact set and vanishes off it is integrable. -/
theorem integrable_of_eq_zero [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (hM : IsCompact M) (hf : ContinuousOn f M)
    (h0 : ∀ p ∉ M, f p = 0) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h0)).1
    (hf.integrableOn_compact hM)

section Test

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {m : E → ℝ} (hM : IsCompact M) (hg : ContDiff ℝ ∞ g) (hgM : tsupport g ⊆ M)
  (hm : ContinuousOn m M)

include hM hg hgM hm

/-- The test function and its derivatives, weighted by `m`. -/
theorem integrable_add_mul : Integrable
    (fun p => |g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p) μ := by
  have hg' := hg.fderiv_right (m := ∞) (by simp)
  refine integrable_of_eq_zero hM (hg.continuous.abs.continuousOn.add
    ((hg'.continuous.norm.add (hg'.continuous_fderiv (by simp)).norm).continuousOn.mul hm))
      fun p hp => ?_
  have h := eq_zero_of_notMem (g := fderiv ℝ g) ((tsupport_fderiv_subset ℝ).trans hgM) hp
  rw [(eq_zero_of_notMem hgM hp).1, h.1, h.2]
  simp

/-- A function that is at most a multiple of `m`, against a test function and its derivatives. -/
theorem integral_mul_abs_le {n : E → ℝ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ p, 0 ≤ n p ∧ n p ≤ |g p| + ‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖)
    (hf : ∀ p ∈ M, |f p| ≤ c * m p ∧ m p ≤ 2) : ∫ p, n p * |f p| ∂μ ≤
      2 * c * ∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (hn p).1 (abs_nonneg _))
    ((integrable_add_mul hM hg hgM hm).const_mul _) (.of_forall fun p => ?_)
  dsimp only
  by_cases hp : p ∈ M
  · obtain ⟨h2, h3⟩ := hf p hp
    have h4 : 0 ≤ m p := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) hc
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |g p| * c)
    have h6 : 0 ≤ (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * (c * m p) := by positivity
    have h7 := mul_le_mul (hn p).2 h2 (abs_nonneg _) (by positivity)
    linarith
  · have h2 := eq_zero_of_notMem (g := fderiv ℝ g) ((tsupport_fderiv_subset ℝ).trans hgM) hp
    have h3 := hn p
    simp only [(eq_zero_of_notMem hgM hp).1, h2.1, h2.2, norm_zero, abs_zero, add_zero] at h3
    simp only [(eq_zero_of_notMem hgM hp).1, h2.1, h2.2, norm_zero, abs_zero, add_zero, zero_mul,
      mul_zero, le_antisymm h3.2 h3.1, le_refl]

end Test

variable [FiniteDimensional ℝ E]

/-- The divergence of a vector field. -/
def divergence (X : E → E) (p : E) : ℝ :=
  ∑ i, (finBasis ℝ E).coord i (fderiv ℝ X p (finBasis ℝ E i))

theorem contDiffOn_divergence (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) :
    ContDiffOn ℝ ∞ (divergence X) U :=
  ContDiffOn.sum fun i _ => ((finBasis ℝ E).coord i).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((hX.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts** along a vector field. -/
theorem integral_mul_fderiv_eq (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hM : IsCompact M)
    (hMU : M ⊆ U) (hg : ContDiff ℝ ∞ g) (hgM : tsupport g ⊆ M) (hf : ContDiffOn ℝ ∞ f U) :
    ∫ p, g p * fderiv ℝ f p (X p) ∂μ =
      -∫ p, (fderiv ℝ g p (X p) + g p * divergence X p) * f p ∂μ := by
  have h0 (p) (hp : p ∉ M) := eq_zero_of_notMem hgM hp
  set b := finBasis ℝ E
  set φ := fun i => (b.coord i).toContinuousLinearMap
  set H := fun i p => g p * f p * φ i (X p)
  have hH (i) : ContDiff ℝ ∞ (H i) := contDiff_of_eq_zero hU ((hg.contDiffOn.mul hf).mul
    ((φ i).contDiff.comp_contDiffOn hX)) hM.isClosed hMU fun p hp => by simp [H, (h0 p hp).1]
  have hHc (i) : HasCompactSupport (H i) := .intro hM fun p hp => by simp [H, (h0 p hp).1]
  have hXc := hX.continuousOn.mono hMU
  have hfc := hf.continuousOn.mono hMU
  have i1 : Integrable (fun p => g p * fderiv ℝ f p (X p)) μ :=
    integrable_of_eq_zero hM (hg.continuous.continuousOn.mul
      (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hMU).clm_apply hXc))
      fun p hp => by simp [(h0 p hp).1]
  have i2 : Integrable (fun p => (fderiv ℝ g p (X p) + g p * divergence X p) * f p) μ :=
    integrable_of_eq_zero hM ((((hg.continuous_fderiv (by simp)).continuousOn.clm_apply hXc).add
      (hg.continuous.continuousOn.mul ((contDiffOn_divergence hU hX).continuousOn.mono hMU))).mul
        hfc) fun p hp => by simp [h0 p hp]
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2]
  have h1 (p) : g p * fderiv ℝ f p (X p) + (fderiv ℝ g p (X p) + g p * divergence X p) * f p =
      ∑ i, fderiv ℝ (H i) p (b i) := by
    by_cases hp : p ∈ U
    · have d1 := (hg.differentiable (by simp) p).hasFDerivAt
      have d2 := ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      have d3 := ((hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      have h2 (i) : fderiv ℝ (H i) p (b i) = (g p * fderiv ℝ f p (b i) + f p * fderiv ℝ g p (b i)) *
          φ i (X p) + g p * f p * φ i (fderiv ℝ X p (b i)) := by
        have h : HasFDerivAt (H i) _ p := (d1.mul d2).mul ((φ i).hasFDerivAt.comp p d3)
        rw [h.fderiv]
        simp
        ring
      have h3 (L : E →L[ℝ] ℝ) : ∑ i, L (b i) * φ i (X p) = L (X p) := by
        conv_rhs => rw [← b.sum_repr (X p), map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [φ, mul_comm]
      simp only [h2, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
      rw [divergence]
      simp [φ]
      ring
    · have hp' := fun h => hp (hMU h)
      have h2 (i) : fderiv ℝ (H i) p = 0 := fderiv_of_notMem_tsupport ℝ fun h => hp' <|
        closure_minimal (Function.support_subset_iff'.2 fun q hq => by simp [H, h0 q hq])
          hM.isClosed h
      simp [h0 p hp', h2]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (((hH i).continuous_fderiv (by simp)).clm_apply
    continuous_const).integrable_of_hasCompactSupport ((hHc i).fderiv_apply ℝ (b i))]
  exact Finset.sum_eq_zero fun i _ =>
    DiracSystem.integral_fderiv_apply_eq_zero ((hH i).of_le (by simp)) (hHc i) (b i)

/-- **One derivative** along a vector field in an integral against a test function. -/
theorem abs_integral_mul_fderiv_le (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hM : IsCompact M)
    (hMU : M ⊆ U) (hg : ContDiff ℝ ∞ g) (hgM : tsupport g ⊆ M) (hf : ContDiffOn ℝ ∞ f U) {B : ℝ}
    (hB : ∀ p ∈ M, ‖X p‖ ≤ B ∧ |divergence X p| ≤ B) :
    |∫ p, g p * fderiv ℝ f p (X p) ∂μ| ≤ B * ∫ p, (|g p| + ‖fderiv ℝ g p‖) * |f p| ∂μ := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have i1 : Integrable (fun p => (|g p| + ‖fderiv ℝ g p‖) * |f p|) μ := integrable_of_eq_zero hM
    ((hg.continuous.abs.add hg'.norm).continuousOn.mul (hf.continuousOn.mono hMU).abs)
      fun p hp => by simp [eq_zero_of_notMem hgM hp]
  rw [integral_mul_fderiv_eq hU hX hM hMU hg hgM hf, abs_neg, ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i1.const_mul _) (.of_forall fun p => ?_)
  by_cases hp : p ∈ M
  · have h1 := ((fderiv ℝ g p).le_opNorm (X p)).trans
      (mul_le_mul_of_nonneg_left (hB p hp).1 (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left (hB p hp).2 (abs_nonneg (g p))
    rw [norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, Real.norm_eq_abs (g p), Real.norm_eq_abs (divergence X p)]
    linarith
  · simp [eq_zero_of_notMem hgM hp]

/-- **Two derivatives** along vector fields in an integral against a test function. -/
theorem abs_integral_mul_fderiv_fderiv_le (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hM : IsCompact M) (hMU : M ⊆ U) (hg : ContDiff ℝ ∞ g)
    (hgM : tsupport g ⊆ M) (hf : ContDiffOn ℝ ∞ f U) {B B' : ℝ} (hB' : 0 ≤ B')
    (hB : ∀ p ∈ M, ‖X p‖ ≤ B ∧ |divergence X p| ≤ B ∧ ‖fderiv ℝ X p‖ ≤ B ∧
      ‖fderiv ℝ (divergence X) p‖ ≤ B) (hY' : ∀ p ∈ M, ‖Y p‖ ≤ B' ∧ |divergence Y p| ≤ B') :
    |∫ p, g p * fderiv ℝ (fun q => fderiv ℝ f q (Y q)) p (X p) ∂μ| ≤
      B' * (3 * B) * ∫ p, (|g p| + ‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * |f p| ∂μ := by
  have hXd := contDiffOn_divergence hU hX
  have hg' := hg.fderiv_right (m := ∞) (by simp)
  set k : E → ℝ := fun p => fderiv ℝ g p (X p) + g p * divergence X p
  have hk : ContDiff ℝ ∞ k := contDiff_of_eq_zero hU ((hg'.contDiffOn.clm_apply hX).add
    (hg.contDiffOn.mul hXd)) hM.isClosed hMU fun p hp => by simp [k, eq_zero_of_notMem hgM hp]
  have hkM : tsupport k ⊆ M := closure_minimal (Function.support_subset_iff'.2 fun p hp => by
    simp [k, eq_zero_of_notMem hgM hp]) hM.isClosed
  rw [integral_mul_fderiv_eq hU hX hM hMU hg hgM
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply hY), abs_neg, mul_assoc]
  refine (abs_integral_mul_fderiv_le hU hY hM hMU hk hkM hf hY').trans
    (mul_le_mul_of_nonneg_left ?_ hB')
  rw [← integral_const_mul]
  have hk' : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by simp)
  have i1 : Integrable (fun p => (|k p| + ‖fderiv ℝ k p‖) * |f p|) μ := integrable_of_eq_zero hM
    ((hk.continuous.abs.add hk'.norm).continuousOn.mul (hf.continuousOn.mono hMU).abs)
      fun p hp => by simp [eq_zero_of_notMem hkM hp]
  have i2 : Integrable
      (fun p => (|g p| + ‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * |f p|) μ := by
    have h1 : Continuous fun p => |g p| + ‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖ :=
      (hg.continuous.abs.add hg'.continuous.norm).add (hg'.continuous_fderiv (by simp)).norm
    refine integrable_of_eq_zero hM (h1.continuousOn.mul (hf.continuousOn.mono hMU).abs)
      fun p hp => ?_
    have h2 := eq_zero_of_notMem (g := fderiv ℝ g) ((tsupport_fderiv_subset ℝ).trans hgM) hp
    rw [(eq_zero_of_notMem hgM hp).1, h2.1, h2.2]
    simp
  refine integral_mono i1 (i2.const_mul (3 * B)) fun p => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hp : p ∈ M
  · have hpU := hU.mem_nhds (hMU hp)
    have d1 := (hX.contDiffAt hpU).differentiableAt (by simp)
    have d2 := (hXd.contDiffAt hpU).differentiableAt (by simp)
    have h1 : HasFDerivAt k _ p := ((hg'.differentiable (by simp) p).hasFDerivAt.clm_apply
      d1.hasFDerivAt).add ((hg.differentiable (by simp) p).hasFDerivAt.mul d2.hasFDerivAt)
    obtain ⟨a1, a2, a3, a4⟩ := hB p hp
    have h2 : |k p| ≤ ‖fderiv ℝ g p‖ * B + |g p| * B := by
      refine (abs_add_le _ _).trans (add_le_add (((fderiv ℝ g p).le_opNorm (X p)).trans ?_) ?_)
      · gcongr
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
    have h3 : ‖fderiv ℝ k p‖ ≤ ‖fderiv ℝ g p‖ * B + ‖fderiv ℝ (fderiv ℝ g) p‖ * B +
        (|g p| * B + B * ‖fderiv ℝ g p‖) := by
      rw [h1.fderiv]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        ((ContinuousLinearMap.le_opNorm _ _).trans ?_))) ((norm_add_le _ _).trans ?_))
      · gcongr
      · rw [ContinuousLinearMap.opNorm_flip]
        gcongr
      · rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left a4 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))
    have h4 : 0 ≤ B * (|g p| + 2 * ‖fderiv ℝ (fderiv ℝ g) p‖) :=
      mul_nonneg ((norm_nonneg _).trans a1) (by positivity)
    linarith
  · rw [(eq_zero_of_notMem hkM hp).1, (eq_zero_of_notMem hkM hp).2]
    have h2 := eq_zero_of_notMem (g := fderiv ℝ g) ((tsupport_fderiv_subset ℝ).trans hgM) hp
    simp [(eq_zero_of_notMem hgM hp).1, h2.1, h2.2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a smooth function are bounded on compact sets. -/
theorem exists_norm_iteratedFDeriv_le {G : E → F} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hM : IsCompact M) (hMU : M ⊆ U) (j : ℕ) : ∃ B, ∀ p ∈ M, ‖iteratedFDeriv ℝ j G p‖ ≤ B :=
  hM.exists_bound_of_continuousOn (((hG.continuousOn_iteratedFDerivWithin (mod_cast le_top)
    hU.uniqueDiffOn).congr fun _ hp => (iteratedFDerivWithin_of_isOpen j hU hp).symm).mono hMU)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a composition are bounded in terms of those of the inner function, if its
values are in a compact set. -/
theorem exists_norm_iteratedFDeriv_comp_le {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G : E → F} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hM : IsCompact M) (hMU : M ⊆ U) (n : ℕ)
    (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {V : Set D} {f : D → E}, IsOpen V → ContDiffOn ℝ ∞ f V → ∀ p ∈ V,
      f p ∈ M → (∀ j ≤ n, ‖iteratedFDeriv ℝ j f p‖ ≤ K) →
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun q => G (f q)) p‖ ≤ C := by
  choose B hB using exists_norm_iteratedFDeriv_le hU hG hM hMU
  set B' := ∑ j ∈ Finset.range (n + 1), |B j|
  have hB' : 0 ≤ B' := by positivity
  refine ⟨n.factorial * B' * max K 1 ^ n, by positivity, fun {V f} hV hf p hp hpM hK j hj => ?_⟩
  have hW : IsOpen (V ∩ f ⁻¹' U) := hf.continuousOn.isOpen_inter_preimage hV hU
  have hpW : p ∈ V ∩ f ⁻¹' U := ⟨hp, hMU hpM⟩
  have h1 := norm_iteratedFDerivWithin_comp_le (n := j) (C := B') (D := max K 1) hG
    (hf.mono inter_subset_left) (mod_cast le_top) hU.uniqueDiffOn hW.uniqueDiffOn
    (fun q hq => hq.2) hpW (fun i hi => ?_) fun i hi hij => ?_
  · rw [iteratedFDerivWithin_of_isOpen j hW hpW] at h1
    refine h1.trans ?_
    gcongr
    exact le_max_right _ _
  · rw [iteratedFDerivWithin_of_isOpen i hU (hMU hpM)]
    exact (hB i _ hpM).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  · rw [iteratedFDerivWithin_of_isOpen i hW hpW]
    exact (hK i (hij.trans hj)).trans ((le_max_left _ _).trans
      (le_self_pow₀ (le_max_right _ _) (by omega)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a multiple of a function. -/
theorem norm_iteratedFDeriv_smul_le_of_isOpen (hU : IsOpen U) {k : E → ℝ} {Z : E → F}
    (hk : ContDiffOn ℝ ∞ k U) (hZ : ContDiffOn ℝ ∞ Z U) {p : E} (hp : p ∈ U) {n : ℕ} {B B' : ℝ}
    (hB : ∀ j ≤ n, ‖iteratedFDeriv ℝ j k p‖ ≤ B) (hB' : ∀ j ≤ n, ‖iteratedFDeriv ℝ j Z p‖ ≤ B') :
    ‖iteratedFDeriv ℝ n (fun q => k q • Z q) p‖ ≤ 2 ^ n * (B * B') := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hp]
  refine (norm_iteratedFDerivWithin_smul_le hk hZ hU.uniqueDiffOn hp (mod_cast le_top)).trans ?_
  have h1 := Nat.sum_range_choose n
  have h2 : (2 : ℝ) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by exact_mod_cast h1.symm
  rw [h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [iteratedFDerivWithin_of_isOpen i hU hp, iteratedFDerivWithin_of_isOpen (n - i) hU hp,
    mul_assoc]
  have h3 := hB i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  exact mul_le_mul_of_nonneg_left (mul_le_mul h3 (hB' _ (Nat.sub_le n i)) (norm_nonneg _)
    ((norm_nonneg _).trans h3)) (Nat.cast_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
variable (E) in
/-- The divergence is bounded by the derivatives. -/
theorem exists_divergence_le : ∃ N : ℝ, 1 ≤ N ∧ ∀ {U : Set E} {X : E → E}, IsOpen U →
    ContDiffOn ℝ ∞ X U → ∀ p ∈ U, |divergence X p| ≤ N * ‖fderiv ℝ X p‖ ∧
      ‖fderiv ℝ (divergence X) p‖ ≤ N * ‖fderiv ℝ (fderiv ℝ X) p‖ := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ := ∑ i, ((finBasis ℝ E).coord i).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ E (finBasis ℝ E i))
  have hT (X : E → E) : divergence X = fun p => T (fderiv ℝ X p) := by
    funext p
    simp [divergence, T]
  refine ⟨max 1 ‖T‖, le_max_left _ _, fun {U X} hU hX p hp => ?_⟩
  have h1 := (((hX.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (fun p => T (fderiv ℝ X p)) p = _ := (T.hasFDerivAt.comp p h1).fderiv
  rw [hT, h2]
  exact ⟨(T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- **A sum of derivatives of small functions** in an integral against a test function `g`: up to a
bounded function, `s` is a sum of derivatives of functions that are at most as large as `m`. The
constant depends only on bounds for the derivatives of the vector fields. -/
theorem exists_forall_abs_integral_mul_le (ι : Type*) [Fintype ι] {B : ℝ} (hB : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ {U M : Set E} {Z : ι → E → E} {k : E → ℝ}, IsOpen U →
      (∀ i, ContDiffOn ℝ ∞ (Z i) U) → ContDiffOn ℝ ∞ k U → IsCompact M → M ⊆ U →
      (∀ p ∈ M, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j k p‖ ≤ B ∧ ∀ i, ‖iteratedFDeriv ℝ j (Z i) p‖ ≤ B) →
      ∀ (g f : E → ℝ) (h : ι → E → ℝ) (m s : E → ℝ) (c : ℝ),
        ContDiff ℝ ∞ g → tsupport g ⊆ M → ContDiffOn ℝ ∞ f U → (∀ i, ContDiffOn ℝ ∞ (h i) U) →
        ContinuousOn m M → ContinuousOn s M → 0 < c →
        (∀ p ∈ M, |f p| ≤ c * m p ∧ (∀ i, |h i p| ≤ c * m p) ∧ m p ≤ 2 ∧
          |s p - ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Z i q)) p (Z i p) -
            ∑ i, fderiv ℝ (h i) p (Z i p)| ≤ c) →
        |∫ p, g p * (k p * s p) ∂μ| ≤
          C * c * ∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p) ∂μ := by
  obtain ⟨N, hN, hdiv⟩ := exists_divergence_le E
  set B₁ := N * (4 * (B * B))
  set B₂ := N * B
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  refine ⟨B + 2 * ∑ _i : ι, (B₁ + B₂ * (3 * B₁)), by positivity,
    fun {U M Z k} hU hZ hk hM hMU hZk g f h m s c hg hgM hf hh hm hs hc H => ?_⟩
  have hkZ i : ContDiffOn ℝ ∞ (fun p => k p • Z i p) U := hk.smul (hZ i)
  have b1 i p (hp : p ∈ M) : ‖k p • Z i p‖ ≤ B₁ ∧ |divergence (fun p => k p • Z i p) p| ≤ B₁ ∧
      ‖fderiv ℝ (fun p => k p • Z i p) p‖ ≤ B₁ ∧
      ‖fderiv ℝ (divergence fun p => k p • Z i p) p‖ ≤ B₁ := by
    have h1 n (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n (fun p => k p • Z i p) p‖ ≤ 4 * (B * B) := by
      refine (norm_iteratedFDeriv_smul_le_of_isOpen hU hk (hZ i) (hMU hp)
        (fun j hj => (hZk p hp j (hj.trans hn)).1) fun j hj => (hZk p hp j (hj.trans hn)).2 i).trans
          (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hB))
      exact (pow_le_pow_right₀ one_le_two hn).trans_eq (by norm_num)
    have h2 : 4 * (B * B) ≤ B₁ := le_mul_of_one_le_left (by positivity) hN
    obtain ⟨h3, h4⟩ := hdiv hU (hkZ i) p (hMU hp)
    have h5 := h1 0 (by norm_num)
    have h6 := h1 1 (by norm_num)
    have h7 := h1 2 le_rfl
    rw [norm_iteratedFDeriv_zero] at h5
    rw [norm_iteratedFDeriv_one] at h6
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h7
    exact ⟨h5.trans h2, h3.trans (mul_le_mul_of_nonneg_left h6 (by linarith)), h6.trans h2,
      h4.trans (mul_le_mul_of_nonneg_left h7 (by linarith))⟩
  have b2 i p (hp : p ∈ M) : ‖Z i p‖ ≤ B₂ ∧ |divergence (Z i) p| ≤ B₂ := by
    have h5 := (hZk p hp 0 (by norm_num)).2 i
    have h6 := (hZk p hp 1 (by norm_num)).2 i
    rw [norm_iteratedFDeriv_zero] at h5
    rw [norm_iteratedFDeriv_one] at h6
    exact ⟨h5.trans (le_mul_of_one_le_left hB hN), (hdiv hU (hZ i) p (hMU hp)).1.trans
      (mul_le_mul_of_nonneg_left h6 (by linarith))⟩
  set N : E → ℝ := fun p => |g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p
  set T : ι → E → ℝ := fun i p =>
    g p * fderiv ℝ (fun q => fderiv ℝ f q (Z i q)) p (k p • Z i p)
  set S : ι → E → ℝ := fun i p => g p * fderiv ℝ (h i) p (k p • Z i p)
  have iN : Integrable N μ := integrable_add_mul hM hg hgM hm
  have hfZ i : ContDiffOn ℝ ∞ (fun q => fderiv ℝ f q (Z i q)) U :=
    (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply (hZ i)
  have i1 {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) i :
      Integrable (fun p => g p * fderiv ℝ F p (k p • Z i p)) μ :=
    integrable_of_eq_zero hM (hg.continuous.continuousOn.mul (((hF.continuousOn_fderiv_of_isOpen hU
      (by simp)).mono hMU).clm_apply ((hkZ i).continuousOn.mono hMU)))
      fun p hp => by rw [(eq_zero_of_notMem hgM hp).1, zero_mul]
  have i2 i : Integrable (fun p => T i p + S i p) μ := (i1 (hfZ i) i).add (i1 (hh i) i)
  have i3 : Integrable (fun p => g p * (k p * s p)) μ := integrable_of_eq_zero hM
    (hg.continuous.continuousOn.mul ((hk.continuousOn.mono hMU).mul hs))
    fun p hp => by rw [(eq_zero_of_notMem hgM hp).1, zero_mul]
  have hT i : |∫ p, (T i p + S i p) ∂μ| ≤ (B₁ + B₂ * (3 * B₁)) * (2 * c * ∫ p, N p ∂μ) := by
    rw [integral_add (i1 (hfZ i) i) (i1 (hh i) i), add_comm B₁, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_integral_mul_fderiv_fderiv_le hU (hkZ i) (hZ i)
      hM hMU hg hgM hf hB₂ (b1 i) (b2 i)).trans ?_) ((abs_integral_mul_fderiv_le hU (hkZ i) hM hMU
        hg hgM (hh i) fun p hp => ⟨(b1 i p hp).1, (b1 i p hp).2.1⟩).trans ?_))
    · exact mul_le_mul_of_nonneg_left (integral_mul_abs_le hM hg hgM hm hc (fun p =>
        ⟨by positivity, le_rfl⟩) fun p hp => ⟨(H p hp).1, (H p hp).2.2.1⟩) (by positivity)
    · exact mul_le_mul_of_nonneg_left (integral_mul_abs_le hM hg hgM hm hc (fun p =>
        ⟨by positivity, le_add_of_nonneg_right (norm_nonneg _)⟩) fun p hp =>
          ⟨(H p hp).2.1 i, (H p hp).2.2.1⟩) hB₁
  have hR : |∫ p, (g p * (k p * s p) - ∑ i, (T i p + S i p)) ∂μ| ≤ B * c * ∫ p, N p ∂μ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iN.const_mul _) (.of_forall fun p => ?_)
    by_cases hp : p ∈ M
    · obtain ⟨h3, -, -, h4⟩ := H p hp
      have h5 : 0 ≤ m p := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h3) hc
      have h6 : g p * (k p * s p) - ∑ i, (T i p + S i p) = g p * (k p * (s p -
          ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Z i q)) p (Z i p) -
            ∑ i, fderiv ℝ (h i) p (Z i p))) := by
        simp only [T, S, map_smul, smul_eq_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
        ring
      rw [h6, norm_mul, norm_mul]
      have h7 : ‖k p‖ ≤ B := by simpa using (hZk p hp 0 (by norm_num)).1
      calc |g p| * (‖k p‖ * _) ≤ |g p| * (B * c) := by gcongr; exact h4
        _ ≤ B * c * N p := by
          rw [mul_comm]
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    · have h3 := eq_zero_of_notMem (g := fderiv ℝ g) ((tsupport_fderiv_subset ℝ).trans hgM) hp
      simp only [T, S, N, (eq_zero_of_notMem hgM hp).1, h3.1, h3.2, zero_mul, add_zero, sub_zero,
        Finset.sum_const_zero, norm_zero, abs_zero, mul_zero, le_refl]
  rw [integral_sub i3 (integrable_finsetSum _ fun i _ => i2 i)] at hR
  have h3 : |∫ p, ∑ i, (T i p + S i p) ∂μ| ≤
      (∑ _i : ι, (B₁ + B₂ * (3 * B₁))) * (2 * c * ∫ p, N p ∂μ) := by
    rw [integral_finsetSum _ fun i _ => i2 i, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hT i)
  rw [abs_le] at hR h3 ⊢
  constructor <;> linarith

/-- **A sum of derivatives of small functions** for fixed vector fields. -/
theorem exists_abs_integral_mul_le {ι : Type*} [Fintype ι] {Z : ι → E → E} {k : E → ℝ}
    (hU : IsOpen U) (hZ : ∀ i, ContDiffOn ℝ ∞ (Z i) U) (hk : ContDiffOn ℝ ∞ k U) (hM : IsCompact M)
    (hMU : M ⊆ U) : ∃ C, 0 ≤ C ∧ ∀ (g f : E → ℝ) (h : ι → E → ℝ) (m s : E → ℝ) (c : ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ M → ContDiffOn ℝ ∞ f U → (∀ i, ContDiffOn ℝ ∞ (h i) U) →
      ContinuousOn m M → ContinuousOn s M → 0 < c →
      (∀ p ∈ M, |f p| ≤ c * m p ∧ (∀ i, |h i p| ≤ c * m p) ∧ m p ≤ 2 ∧
        |s p - ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Z i q)) p (Z i p) -
          ∑ i, fderiv ℝ (h i) p (Z i p)| ≤ c) →
      |∫ p, g p * (k p * s p) ∂μ| ≤
        C * c * ∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p) ∂μ := by
  choose b hb using exists_norm_iteratedFDeriv_le hU hk hM hMU
  choose b' hb' using fun i => exists_norm_iteratedFDeriv_le hU (hZ i) hM hMU
  obtain ⟨C, hC, h2⟩ := exists_forall_abs_integral_mul_le (μ := μ) ι
    (B := ∑ j ∈ Finset.range 3, (|b j| + ∑ i, |b' i j|)) (by positivity)
  refine ⟨C, hC, h2 hU hZ hk hM hMU fun p hp j hj => ?_⟩
  have h3 := Finset.single_le_sum (f := fun j => |b j| + ∑ i, |b' i j|) (fun j _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
  refine ⟨(hb j p hp).trans ((le_abs_self _).trans ((le_add_of_nonneg_right (by positivity)).trans
    h3)), fun i => (hb' i j p hp).trans ((le_abs_self _).trans (.trans ?_ h3))⟩
  exact (Finset.single_le_sum (f := fun i => |b' i j|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))

end FieldParts
