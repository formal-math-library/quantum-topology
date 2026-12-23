/-
Superpositions of translates of a smooth map.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Superpositions of translates

The translates `u (x + y t)` of a smooth map on `ℝⁿ`, integrated over a compact set of parameters
`t` with continuous weights, form a smooth map.  It commutes with partial derivatives and linear
maps of the values, and on the sections of a trivial bundle it is a proper map of fields, its own
transpose when the translations are even.

## Main definitions and results

* `BVTheory.superpose`: the superposition.
* `BVTheory.contDiff_setIntegral`, `BVTheory.partialDeriv_superpose`.
* `BVTheory.isProperFieldMap_superpose`, `BVTheory.isTransposePair_superpose`.
-/

open scoped Manifold ContDiff Topology Pointwise
open MeasureTheory Set FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K : Set E} {w : E → ℝ} {n : ℕ} {y : E → Rn n}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The superposition of the translates `u (x + y t)` of a map with weights `w t`, for `t` in
`K`. -/
def superpose (μ : Measure E) (K : Set E) (w : E → ℝ) (y : E → Rn n) (u : Rn n → V) (x : Rn n) :
    V :=
  ∫ t in K, w t • u (x + y t) ∂μ

/-- An integral over a compact set depends smoothly on parameters. -/
theorem contDiff_setIntegral [CompleteSpace V] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hK : IsCompact K) (hw : Continuous w) {f : P × E → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => ∫ t in K, w t • f (q, t) ∂μ :=
  contDiffOn_univ.1 (ParametricSetIntegral.contDiffOn_setIntegral isOpen_univ uniqueDiffOn_univ hK
    (subset_univ K) hw.continuousOn hf.contDiffOn)

/-- The derivative of an integral over a compact set in a parameter. -/
theorem fderiv_setIntegral [CompleteSpace V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hK : IsCompact K) (hw : Continuous w) {f : P × E → V}
    (hf : ContDiff ℝ ∞ f) (q v : P) : fderiv ℝ (fun q => ∫ t in K, w t • f (q, t) ∂μ) q v =
      ∫ t in K, w t • fderiv ℝ (fun q => f (q, t)) q v ∂μ := by
  rw [ParametricSetIntegral.fderiv_setIntegral_apply isOpen_univ uniqueDiffOn_univ hK
    (subset_univ K) hw.continuousOn (hf.of_le (by simp)).contDiffOn (mem_univ q)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h : HasFDerivAt (fun q => f (q, t))
      ((fderiv ℝ f (q, t)).comp (ContinuousLinearMap.inl ℝ P E)) q :=
    HasFDerivAt.comp q (hf.differentiable (by simp) (q, t)).hasFDerivAt
      (hasFDerivAt_prodMk_left q t)
  simp [h.fderiv]

section Calculus

variable (hK : IsCompact K) (hw : Continuous w)
include hK hw

omit [NormedSpace ℝ E] in
theorem integrableOn_superpose (hy : Continuous y) {u : Rn n → V} (hu : Continuous u) (x : Rn n) :
    IntegrableOn (fun t => w t • u (x + y t)) K μ :=
  (hw.smul (hu.comp (continuous_const.add hy))).continuousOn.integrableOn_compact hK

omit [NormedSpace ℝ E] in
/-- Superpositions commute with finite sums. -/
theorem superpose_sum (hy : Continuous y) {ι : Type*} (s : Finset ι) {u : ι → Rn n → V}
    (hu : ∀ i ∈ s, Continuous (u i)) :
    superpose μ K w y (∑ i ∈ s, u i) = ∑ i ∈ s, superpose μ K w y (u i) := by
  funext x
  simp only [superpose, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => integrableOn_superpose hK hw hy (hu i hi) x

variable [CompleteSpace V] (hy : ContDiff ℝ ∞ y)
include hy

/-- The superpositions of a smooth family form a smooth family. -/
theorem contDiff_superpose_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {u : P × Rn n → V} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun q : P × Rn n => superpose μ K w y (fun x => u (q.1, x)) q.2 :=
  contDiff_setIntegral hK hw (f := fun r : (P × Rn n) × E => u (r.1.1, r.1.2 + y r.2))
    (hu.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add (hy.comp contDiff_snd))))

/-- A superposition of translates of a smooth map is smooth. -/
theorem contDiff_superpose {u : Rn n → V} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (superpose μ K w y u) :=
  contDiff_setIntegral hK hw (f := fun r : Rn n × E => u (r.1 + y r.2))
    (hu.comp (contDiff_fst.add (hy.comp contDiff_snd)))

/-- **Superpositions commute with partial derivatives.** -/
theorem partialDeriv_superpose {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    partialDeriv i (superpose μ K w y u) = superpose μ K w y (partialDeriv i u) := by
  funext x
  refine (fderiv_setIntegral hK hw (f := fun r : Rn n × E => u (r.1 + y r.2))
    (hu.comp (contDiff_fst.add (hy.comp contDiff_snd))) x _).trans ?_
  simp only [superpose, partialDeriv, fderiv_comp_add_right]

omit [NormedSpace ℝ E] hy in
/-- Superpositions commute with linear maps of the values. -/
theorem superpose_clm [CompleteSpace W] (hy : Continuous y) {u : Rn n → V} (hu : Continuous u)
    (L : V →L[ℝ] W) :
    superpose μ K w y (fun x => L (u x)) = fun x => L (superpose μ K w y u x) := by
  funext x
  rw [superpose, superpose, ← L.integral_comp_comm (integrableOn_superpose hK hw hy hu x)]
  simp only [map_smul]

end Calculus

section Fields

variable {B : FieldBundle n (Rn n)} (hB : ∀ x, B.proj x = 1) (hK : IsCompact K)
  (hw : Continuous w)
include hB hK hw

/-- On the sections of a trivial bundle a superposition of translates is a proper map. -/
theorem isProperFieldMap_superpose (hy : ContDiff ℝ ∞ y) :
    IsProperFieldMap (superpose μ K w y : FieldOp B) := by
  have hP : ∀ u, B.projectField u = u := fun u => funext fun x => by
    simp [FieldBundle.projectField, hB]
  have hi : ∀ {u : Rn n → Fin B.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin B.size → ℝ) ∞ u → ∀ x,
      IntegrableOn (fun t => w t • u (x + y t)) K μ := fun hu =>
    integrableOn_superpose hK hw hy.continuous hu.continuous
  have hyK := hK.image hy.continuous
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u _ => by rw [hP],
    fun u _ => hP _, fun C hC => ⟨C + y '' K, hC.add hyK, fun u _ h0 x hx => ?_⟩,
    fun C hC => ⟨C + -(y '' K), hC.add hyK.neg, fun u _ hsub x hx => ?_⟩⟩
  · funext x
    simp only [superpose, Pi.add_apply, smul_add]
    exact integral_add (hi hu x) (hi hv x)
  · funext x
    simp only [superpose, Pi.smul_apply, smul_comm _ c]
    exact integral_smul c _
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ ⊢
    exact contMDiff_iff_contDiff.2
      (contDiff_superpose_family hK hw hy (contMDiff_iff_contDiff.1 hΦ))
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [(h0 _ (add_mem_add hx (mem_image_of_mem y ht))).eq_of_nhds, Pi.zero_apply, smul_zero]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have h0 : u (x + y t) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx ⟨_, hsub h, _, neg_mem_neg.2 (mem_image_of_mem y ht), add_neg_cancel_right _ _⟩
    rw [h0, smul_zero]

/-- A superposition of translates that is even is its own transpose. -/
theorem isTransposePair_superpose [SFinite μ] (hy : ContDiff ℝ ∞ y) {ι : E → E}
    (hι : MeasurePreserving ι (μ.restrict K) (μ.restrict K)) (hιe : MeasurableEmbedding ι)
    (hwι : ∀ t, w (ι t) = w t) (hyι : ∀ t, y (ι t) = -y t) :
    IsTransposePair volume (superpose μ K w y : FieldOp B) (superpose μ K w y : FieldOp B) := by
  have hA := isProperFieldMap_superpose (μ := μ) hB hK hw hy
  -- the double integral, one factor moved
  have hint : ∀ {u v : Rn n → Fin B.size → ℝ}, Continuous u → Continuous v → HasCompactSupport v →
      Integrable (Function.uncurry fun x t => w t * ∑ a, u (x + y t) a * v x a)
        (volume.prod (μ.restrict K)) := fun {u v} hu hv hvc => by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Rn n))), Measure.prod_restrict]
    have hF : Continuous (Function.uncurry fun x t => w t * ∑ a, u (x + y t) a * v x a) := by
      have hy' := hy.continuous
      fun_prop
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (hF.continuousOn.integrableOn_compact (hvc.isCompact.prod hK))
      (MeasurableSet.univ.prod hK.measurableSet) fun p hp => ?_
    have h0 : v p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp.2 ⟨h, hp.1.2⟩
    simp [Function.uncurry, h0]
  have hswap : ∀ {u v : Rn n → Fin B.size → ℝ}, Continuous u → Continuous v →
      HasCompactSupport v → ∫ x, ∑ a, superpose μ K w y u x a * v x a =
        ∫ t in K, w t * (∫ x, ∑ a, u (x + y t) a * v x a) ∂μ := fun {u v} hu hv hvc => by
    simp only [← integral_const_mul]
    rw [← integral_integral_swap (hint hu hv hvc)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hi := integrableOn_superpose (μ := μ) hK hw hy.continuous hu x
    simp only [superpose]
    have e : ∀ a, (∫ t in K, w t • u (x + y t) ∂μ) a = ∫ t in K, w t * u (x + y t) a ∂μ := fun a =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.size => ℝ) a).integral_comp_comm
        hi).symm
    simp only [e, ← integral_mul_const]
    rw [← integral_finsetSum]
    · simp only [Finset.mul_sum, mul_assoc]
    · exact fun a _ => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.size => ℝ)
        a).integrable_comp hi).mul_const _)
  refine ⟨hA, hA, fun u v hu huc hv hvc => ?_⟩
  have h2 : ∫ x, ∑ a, u x a * superpose μ K w y v x a =
      ∫ t in K, w t * (∫ x, ∑ a, v (x + y t) a * u x a) ∂μ := by
    rw [← hswap hv.continuous hu.continuous huc]
    simp only [mul_comm]
  rw [hswap hu.continuous hv.continuous hvc, h2, ← hι.integral_comp hιe]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [hwι, hyι]
  rw [← integral_add_right_eq_self _ (y t)]
  simp [mul_comm]

end Fields

end BVTheory
