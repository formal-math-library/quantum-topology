/-
Tests for normal operators, indicial roots and elliptic weights.
-/
import Canon.Gauge.NahmPole.Linearisation.Sanity
import Canon.Lemmas.FurtherTheorems.NahmPole.ChartChange
import Canon.Lemmas.FurtherTheorems.NahmPole.Dilation
import Canon.Lemmas.FurtherTheorems.NahmPole.Elliptic
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialValues
import Canon.Lemmas.FurtherTheorems.NahmPole.QuasiregularModel
import Canon.Lemmas.FurtherNotions.NahmPole.IndicialRoots
import Canon.FurtherTheorems.NahmPole.EllipticWeight
import Canon.FurtherTheorems.NahmPole.QuasiregularTriple
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for elliptic weights

* `s^λ L²` and `s^λ H¹₀` are the spaces of the source: `Ψ` is in them exactly when `s^(-λ) Ψ` is in
  `L²` and `H¹₀`, and a continuously differentiable function is in `s^λ H¹₀` exactly when it and its
  derivatives along the edge vector fields are in `s^λ L²`.  Near the boundary `s^λ₀` lies in
  `s^(λ₀ + 1/2 + ε) L²` exactly when `ε < 0`.
* The normal operator at a boundary point is unique; it exists for every elliptic uniformly
  degenerate operator, and does not for `∂₃`.
* At a Nahm pole every chart gives the same indicial roots, and they lie symmetrically about `0`.
  At the Nahm pole of `SU(2)` on the half-space they are `-2`, `-1`, `1` and `2`; at the zero fields
  the only one is `0`.
* At the Nahm pole the elliptic weights are those between `-1` and `1`.  An indicial root is not an
  elliptic weight, and `s⁻¹` times a normal operator is an isomorphism only between spaces whose
  weights differ by one.
-/

namespace FurtherTheorems.NahmPole.EllipticWeightSanity

open MeasureTheory Set Filter KapustinWitten Metric
open scoped Manifold ContDiff Distributions ENNReal Topology Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

section Spaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The weighted norm of a function is the norm of `s^(-λ)` times it in `L²`. -/
theorem eLpNorm_halfSpaceMeasure (lam : ℝ) (f : Coord → V) :
    eLpNorm f 2 (halfSpaceMeasure lam) =
      eLpNorm (fun z => z 3 ^ (-lam) • f z) 2 (volume.restrict openHalfSpace) := by
  have hm : Measurable fun z : Coord => ENNReal.ofReal (z 3 ^ (-2 * lam)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, halfSpaceMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  congr 1
  refine setLIntegral_congr_fun openHalfSpace.isOpen.measurableSet fun z hz => ?_
  have hz0 : 0 < z 3 := hz
  simp only [Pi.mul_apply, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, enorm_smul, mul_pow]
  congr 1
  rw [Real.enorm_of_nonneg (Real.rpow_nonneg hz0.le _), ← ENNReal.ofReal_pow
    (Real.rpow_nonneg hz0.le _), ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
  congr 2
  push_cast
  ring

/-- The volume of the half-space is absolutely continuous for the weighted measure. -/
theorem restrict_absolutelyContinuous (lam : ℝ) :
    volume.restrict openHalfSpace ≪ halfSpaceMeasure lam := fun s hs => by
  have h := ae_restrict_of_ae_halfSpaceMeasure (p := fun z => z ∉ s)
    (measure_eq_zero_iff_ae_notMem.1 hs)
  exact measure_eq_zero_iff_ae_notMem.2 h

/-- Square integrable functions for the weighted measure. -/
theorem memLp_halfSpaceMeasure_iff {lam : ℝ} {f : Coord → V} :
    MemLp f 2 (halfSpaceMeasure lam) ↔
      MemLp (fun z => z 3 ^ (-lam) • f z) 2 (volume.restrict openHalfSpace) := by
  have hm : ∀ p : ℝ, Measurable fun z : Coord => z 3 ^ p := fun p => by fun_prop
  refine ⟨fun h => ⟨(hm _).aestronglyMeasurable.smul (h.1.mono_ac
    (restrict_absolutelyContinuous lam)), ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [← eLpNorm_halfSpaceMeasure]
    exact h.2
  · have h1 : AEStronglyMeasurable f (volume.restrict openHalfSpace) := by
      refine ((hm lam).aestronglyMeasurable.smul h.1).congr ?_
      filter_upwards [ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z hz
      have hz0 : 0 < z 3 := hz
      simp only [Pi.smul_apply']
      rw [smul_smul, ← Real.rpow_add hz0, add_neg_cancel, Real.rpow_zero, one_smul]
    exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
  · rw [eLpNorm_halfSpaceMeasure]
    exact h.2

/-- The functions of `s^λ L²` are those whose multiple by `s^(-λ)` is in `L²`. -/
theorem exists_halfSpaceLebesgue_iff {lam : ℝ} {f : Coord → V} :
    (∃ F : HalfSpaceLebesgue V lam, F =ᵐ[volume.restrict openHalfSpace] f) ↔
      MemLp (fun z => z 3 ^ (-lam) • f z) 2 (volume.restrict openHalfSpace) := by
  refine ⟨fun ⟨F, hF⟩ => (memLp_halfSpaceMeasure_iff.1 (Lp.memLp F)).ae_eq ?_, fun h =>
    ⟨(memLp_halfSpaceMeasure_iff.2 h).toLp f, ae_restrict_of_ae_halfSpaceMeasure
      (MemLp.coeFn_toLp _)⟩⟩
  filter_upwards [hF] with z hz
  rw [hz]

/-- The norm of `s^λ L²`. -/
theorem norm_halfSpaceLebesgue {lam : ℝ} (F : HalfSpaceLebesgue V lam) :
    ‖F‖ = (eLpNorm (fun z => z 3 ^ (-lam) • F z) 2 (volume.restrict openHalfSpace)).toReal := by
  rw [Lp.norm_def, eLpNorm_halfSpaceMeasure]

/-- A power of `s` times a test function is one. -/
def weightTest (p : ℝ) (χ : 𝓓(openHalfSpace, ℝ)) : 𝓓(openHalfSpace, ℝ) where
  toFun z := z 3 ^ p * χ z
  contDiff' := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · have hz0 : 0 < z 3 := χ.tsupport_subset hz
      exact ((contDiffAt_apply ℝ ℝ 3 z).rpow_const_of_ne hz0.ne').mul χ.contDiff.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]; simp
  hasCompactSupport' := χ.hasCompactSupport.mul_left
  tsupport_subset' := (tsupport_mul_subset_right).trans χ.tsupport_subset

theorem weightTest_apply (p : ℝ) (χ : 𝓓(openHalfSpace, ℝ)) (z : Coord) :
    weightTest p χ z = z 3 ^ p * χ z := rfl

theorem fderiv_weightTest (p : ℝ) (χ : 𝓓(openHalfSpace, ℝ)) {z : Coord} (hz : 0 < z 3) (μ : Fin 4) :
    fderiv ℝ (weightTest p χ) z (Pi.single μ 1) = z 3 ^ p * (fderiv ℝ χ z (Pi.single μ 1) +
      χ z / z 3 * if μ = 3 then p else 0) := by
  have h1 : HasFDerivAt (fun w : Coord => w 3 ^ p) _ z :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).rpow_const (Or.inl hz.ne')
  have h2 : HasFDerivAt χ (fderiv ℝ χ z) z :=
    (χ.contDiff.differentiable (by simp) z).hasFDerivAt
  have h3 := (h1.mul h2).fderiv
  have h4 : fderiv ℝ (weightTest p χ) z = fderiv ℝ (fun w : Coord => w 3 ^ p * χ w) z := rfl
  rw [h4]
  erw [h3]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  have h5 : z 3 ^ (p - 1) = z 3 ^ p / z 3 := Real.rpow_sub_one hz.ne' p
  by_cases h : μ = 3
  · subst h
    simp [h5]
    ring
  · simp [h, Ne.symm h]

/-- The jet of `s^p Ψ` from that of `Ψ`. -/
def rescale (p : ℝ) (f : Coord → V × (Fin 4 → V)) (z : Coord) : V × (Fin 4 → V) :=
  (z 3 ^ p • (f z).1, fun μ => z 3 ^ p • ((f z).2 μ + (if μ = 3 then p else 0) • (f z).1))

theorem isEdgeJet_rescale {lam : ℝ} {f : Coord → V × (Fin 4 → V)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) (h : IsEdgeJet f) (p : ℝ) :
    IsEdgeJet (rescale p f) := by
  intro χ ℓ μ
  set c : ℝ := if μ = 3 then p else 0 with hc
  have hm := openHalfSpace.isOpen.measurableSet
  have hp : ContinuousOn (fun z : Coord => z 3 ^ p) openHalfSpace :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz)
  have hK := χ.hasCompactSupport.isCompact
  have i1 : IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) * ℓ (z 3 ^ p • (f z).1))
      openHalfSpace := by
    refine (integrableOn_mul_of_memLp hf (g := fun z => fderiv ℝ χ z (Pi.single μ 1) * z 3 ^ p)
      ((χ.contDiff.continuous_fderiv (by simp) |>.clm_apply continuous_const).continuousOn.mul hp)
      hK χ.tsupport_subset (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])
      (ℓ.comp (ContinuousLinearMap.fst ℝ V (Fin 4 → V)))).congr_fun (fun z _ => ?_) hm
    simp [mul_assoc]
  have i2 : IntegrableOn (fun z => χ z / z 3 * ℓ (z 3 ^ p • c • (f z).1)) openHalfSpace := by
    refine (integrableOn_mul_of_memLp hf (g := fun z => χ z / z 3 * z 3 ^ p * c)
      (((χ.continuous.continuousOn.div (continuous_apply 3).continuousOn
        fun z hz => ne_of_gt hz).mul hp).mul continuousOn_const)
      hK χ.tsupport_subset (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      (ℓ.comp (ContinuousLinearMap.fst ℝ V (Fin 4 → V)))).congr_fun (fun z _ => ?_) hm
    simp [mul_assoc]
  have i3 : IntegrableOn (fun z => χ z / z 3 * ℓ (z 3 ^ p • (f z).2 μ)) openHalfSpace := by
    refine (integrableOn_mul_of_memLp hf (g := fun z => χ z / z 3 * z 3 ^ p)
      ((χ.continuous.continuousOn.div (continuous_apply 3).continuousOn
        fun z hz => ne_of_gt hz).mul hp)
      hK χ.tsupport_subset (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      (ℓ.comp ((ContinuousLinearMap.proj μ).comp
        (ContinuousLinearMap.snd ℝ V (Fin 4 → V))))).congr_fun (fun z _ => ?_) hm
    simp [mul_assoc]
  have h1 := h (weightTest p χ) ℓ μ
  have h2 : ∫ z in openHalfSpace, fderiv ℝ (weightTest p χ) z (Pi.single μ 1) * ℓ (f z).1 =
      (∫ z in openHalfSpace, fderiv ℝ χ z (Pi.single μ 1) * ℓ (z 3 ^ p • (f z).1)) +
        ∫ z in openHalfSpace, χ z / z 3 * ℓ (z 3 ^ p • c • (f z).1) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hm fun z hz => ?_
    simp only [fderiv_weightTest p χ hz μ, map_smul, smul_eq_mul, ← hc]
    ring
  have h3 : ∫ z in openHalfSpace, weightTest p χ z / z 3 * ℓ ((f z).2 μ) =
      ∫ z in openHalfSpace, χ z / z 3 * ℓ (z 3 ^ p • (f z).2 μ) := by
    refine setIntegral_congr_fun hm fun z hz => ?_
    simp only [weightTest_apply, map_smul, smul_eq_mul]
    ring
  have h4 : ∫ z in openHalfSpace, χ z / z 3 * ℓ ((rescale p f z).2 μ) =
      (∫ z in openHalfSpace, χ z / z 3 * ℓ (z 3 ^ p • (f z).2 μ)) +
        ∫ z in openHalfSpace, χ z / z 3 * ℓ (z 3 ^ p • c • (f z).1) := by
    rw [← integral_add i3 i2]
    refine setIntegral_congr_fun hm fun z hz => ?_
    simp only [rescale, smul_add, map_add, mul_add, ← hc]
  rw [h2, h3] at h1
  rw [h4]
  show ∫ z in openHalfSpace, fderiv ℝ χ z (Pi.single μ 1) * ℓ (z 3 ^ p • (f z).1) = _
  linarith

/-- Multiplication by `s^p` maps `s^λ H¹₀` to `s^(λ + p) H¹₀`. -/
theorem exists_rescale {lam lam' p : ℝ} (hp : lam + p = lam') (f : HalfSpaceSobolev V lam) :
    ∃ g : HalfSpaceSobolev V lam', ∀ᵐ z ∂volume.restrict openHalfSpace,
      (g.1 z).1 = z 3 ^ p • (f.1 z).1 := by
  subst hp
  have hm := openHalfSpace.isOpen.measurableSet
  have hf := Lp.memLp f.1
  have h0 : MemLp (rescale p f.1) 2 (halfSpaceMeasure (lam + p)) := by
    rw [memLp_halfSpaceMeasure_iff] at hf ⊢
    let L : V × (Fin 4 → V) →L[ℝ] V × (Fin 4 → V) :=
      (ContinuousLinearMap.fst ℝ V (Fin 4 → V)).prod (ContinuousLinearMap.pi fun μ =>
        (ContinuousLinearMap.proj μ).comp (ContinuousLinearMap.snd ℝ V (Fin 4 → V)) +
          (if μ = 3 then p else 0) • ContinuousLinearMap.fst ℝ V (Fin 4 → V))
    refine (L.comp_memLp' hf).ae_eq ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    have hz0 : 0 < z 3 := hz
    have h1 : z 3 ^ (-(lam + p)) * z 3 ^ p = z 3 ^ (-lam) := by
      rw [← Real.rpow_add hz0]
      congr 1
      ring
    have h3 : rescale p f.1 z = z 3 ^ p • L (f.1 z) := rfl
    rw [Function.comp_apply, map_smul, h3, smul_smul, h1]
  exact ⟨⟨h0.toLp _, (isEdgeJet_rescale (Lp.memLp f.1) f.2 p).congr
    (ae_restrict_of_ae_halfSpaceMeasure h0.coeFn_toLp)⟩, by
      filter_upwards [ae_restrict_of_ae_halfSpaceMeasure h0.coeFn_toLp] with z hz
      exact congrArg Prod.fst hz⟩

/-- The definition of the weighted space in the source: a function `Ψ` is in `s^λ H¹₀` exactly when
`s^(-λ) Ψ` is in `H¹₀`. -/
theorem exists_halfSpaceSobolev_iff {lam : ℝ} {Ψ : Coord → V} :
    (∃ f : HalfSpaceSobolev V lam, ∀ᵐ z ∂volume.restrict openHalfSpace, (f.1 z).1 = Ψ z) ↔
      ∃ f : HalfSpaceSobolev V 0, ∀ᵐ z ∂volume.restrict openHalfSpace,
        (f.1 z).1 = z 3 ^ (-lam) • Ψ z := by
  have hm := openHalfSpace.isOpen.measurableSet
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_rescale (add_neg_cancel lam) f
    exact ⟨g, by filter_upwards [hf, hg] with z h1 h2; rw [h2, h1]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_rescale (zero_add lam) f
    refine ⟨g, ?_⟩
    filter_upwards [hf, hg, ae_restrict_mem hm] with z h1 h2 hz
    rw [h2, h1, smul_smul, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, one_smul]

/-- A continuously differentiable function and its edge derivatives satisfy the weak condition. -/
theorem isEdgeJet_of_contDiffOn {u : Coord → V} (hu : ContDiffOn ℝ 1 u openHalfSpace) :
    IsEdgeJet fun z => (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1)) :=
  setIntegral_edge_eq (fun _ hz => ne_of_gt hz) hu

/-- A continuously differentiable function that lies in `s^λ L²` with its derivatives along the edge
vector fields is in `s^λ H¹₀`. -/
theorem exists_halfSpaceSobolev_of_contDiffOn {u : Coord → V} (hu : ContDiffOn ℝ 1 u openHalfSpace)
    {lam : ℝ} (h1 : MemLp u 2 (halfSpaceMeasure lam))
    (h2 : ∀ μ, MemLp (fun z => z 3 • fderiv ℝ u z (Pi.single μ 1)) 2 (halfSpaceMeasure lam)) :
    ∃ f : HalfSpaceSobolev V lam, ∀ᵐ z ∂volume.restrict openHalfSpace,
      f.1 z = (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1)) := by
  have h3 : MemLp (fun z => (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1))) 2
      (halfSpaceMeasure lam) := memLp_prod_iff.2 ⟨h1, memLp_pi_iff.2 h2⟩
  exact ⟨⟨h3.toLp _, (isEdgeJet_of_contDiffOn hu).congr
    (ae_restrict_of_ae_halfSpaceMeasure h3.coeFn_toLp)⟩,
    ae_restrict_of_ae_halfSpaceMeasure h3.coeFn_toLp⟩

/-- Square integrability on the compact subsets of the half-space. -/
def IsLocallyL2 (f : Coord → V) : Prop :=
  ∀ K : Set Coord, IsCompact K → K ⊆ openHalfSpace → MemLp f 2 (volume.restrict K)

omit [NormedSpace ℝ V] in
theorem isLocallyL2_of_memLp {lam : ℝ} {f : Coord → V} (hf : MemLp f 2 (halfSpaceMeasure lam)) :
    IsLocallyL2 f := fun K hK hKS => by
  obtain ⟨C, hC, hle⟩ := exists_restrict_le_smul_halfSpaceMeasure lam hK hKS
  exact hf.of_measure_le_smul hC hle

omit [NormedSpace ℝ V] in
theorem isLocallyL2_of_continuousOn {f : Coord → V} (hf : ContinuousOn f openHalfSpace) :
    IsLocallyL2 f := fun K hK hKS => by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKS)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound ((hf.mono hKS).aestronglyMeasurable_of_isCompact hK hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)

/-- The edge derivatives are determined by the function. -/
theorem ae_eq_of_fst_ae_eq [FiniteDimensional ℝ V] {f g : Coord → V × (Fin 4 → V)}
    (hf : IsLocallyL2 f) (hg : IsLocallyL2 g) (hf' : IsEdgeJet f) (hg' : IsEdgeJet g)
    (h : ∀ᵐ z ∂volume.restrict openHalfSpace, (f z).1 = (g z).1) :
    ∀ᵐ z ∂volume.restrict openHalfSpace, f z = g z := by
  have hm := openHalfSpace.isOpen.measurableSet
  have key : ∀ (ℓ : V →L[ℝ] ℝ) (μ : Fin 4), ∀ᵐ z ∂volume.restrict openHalfSpace,
      ℓ ((f z).2 μ) = ℓ ((g z).2 μ) := fun ℓ μ => by
    let L : V × (Fin 4 → V) →L[ℝ] ℝ := ℓ.comp ((ContinuousLinearMap.proj μ).comp
      (ContinuousLinearMap.snd ℝ V (Fin 4 → V)))
    have hK : ∀ {k : Coord → V × (Fin 4 → V)}, IsLocallyL2 k → ∀ K : Set Coord, IsCompact K →
        K ⊆ openHalfSpace → IntegrableOn (fun z => L (k z)) K := fun hk K hK hKS => by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      exact (L.comp_memLp' (hk K hK hKS)).integrable one_le_two
    have hi : ∀ {k : Coord → V × (Fin 4 → V)}, IsLocallyL2 k → ∀ ψ : 𝓓(openHalfSpace, ℝ),
        IntegrableOn (fun z => ψ z / z 3 * L (k z)) openHalfSpace := fun hk ψ => by
      refine ((hK hk _ ψ.hasCompactSupport.isCompact ψ.tsupport_subset).continuousOn_mul
        (ψ.continuous.continuousOn.div (continuous_apply 3).continuousOn fun z hz =>
          ne_of_gt (ψ.tsupport_subset hz)) ψ.hasCompactSupport.isCompact).of_forall_sdiff_eq_zero hm
          fun z hz => ?_
      simp [image_eq_zero_of_notMem_tsupport hz.2]
    have h1 : ∀ᵐ z ∂volume, z ∈ openHalfSpace → (z 3)⁻¹ * (L (f z) - L (g z)) = 0 := by
      refine openHalfSpace.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_
        fun χ h1 h2 h3 => ?_
      · refine (locallyIntegrableOn_iff openHalfSpace.isOpen.isLocallyClosed).2 fun K hKS hKc => ?_
        exact ((hK hf K hKc hKS).sub (hK hg K hKc hKS)).continuousOn_mul
          ((continuous_apply 3).continuousOn.inv₀ fun z hz => ne_of_gt (hKS hz)) hKc
      · let ψ : 𝓓(openHalfSpace, ℝ) := ⟨χ, h1, h2, h3⟩
        have e1 := hf' ψ ℓ μ
        have e2 := hg' ψ ℓ μ
        have e3 : ∫ z in openHalfSpace, fderiv ℝ ψ z (Pi.single μ 1) * ℓ (f z).1 =
            ∫ z in openHalfSpace, fderiv ℝ ψ z (Pi.single μ 1) * ℓ (g z).1 :=
          integral_congr_ae (h.mono fun z hz => by simp only [hz])
        have e4 : ∫ z in openHalfSpace, ψ z / z 3 * L (f z) =
            ∫ z in openHalfSpace, ψ z / z 3 * L (g z) := by
          rw [e1, e2] at e3
          exact neg_inj.1 e3
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openHalfSpace) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (h3 h), zero_smul]]
        rw [← sub_eq_zero, ← integral_sub (hi hf ψ) (hi hg ψ)] at e4
        refine (setIntegral_congr_fun hm fun z _ => ?_).trans e4
        show χ z • ((z 3)⁻¹ * (L (f z) - L (g z))) = χ z / z 3 * L (f z) - χ z / z 3 * L (g z)
        rw [smul_eq_mul]
        ring
    filter_upwards [(ae_restrict_iff' hm).2 h1, ae_restrict_mem hm] with z hz hz0
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (inv_ne_zero (ne_of_gt hz0)))
  let b := Module.finBasis ℝ V
  have h2 : ∀ᵐ z ∂volume.restrict openHalfSpace, ∀ μ i,
      LinearMap.toContinuousLinearMap (b.coord i) ((f z).2 μ) =
        LinearMap.toContinuousLinearMap (b.coord i) ((g z).2 μ) :=
    ae_all_iff.2 fun μ => ae_all_iff.2 fun i => key _ μ
  filter_upwards [h, h2] with z h3 h4
  exact Prod.ext h3 (funext fun μ => b.ext_elem fun i => h4 μ i)

/-- A continuously differentiable function lies in `s^λ H¹₀` exactly when it and its derivatives
along the edge vector fields lie in `s^λ L²`. -/
theorem exists_halfSpaceSobolev_iff_of_contDiffOn [FiniteDimensional ℝ V] {u : Coord → V}
    (hu : ContDiffOn ℝ 1 u openHalfSpace) (lam : ℝ) :
    (∃ f : HalfSpaceSobolev V lam, ∀ᵐ z ∂volume.restrict openHalfSpace, (f.1 z).1 = u z) ↔
      MemLp u 2 (halfSpaceMeasure lam) ∧
        ∀ μ, MemLp (fun z => z 3 • fderiv ℝ u z (Pi.single μ 1)) 2 (halfSpaceMeasure lam) := by
  set j : Coord → V × (Fin 4 → V) := fun z => (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1))
    with hj
  have hjc : ContinuousOn j openHalfSpace := hu.continuousOn.prodMk (continuousOn_pi.2 fun μ =>
    (continuous_apply 3).continuousOn.smul
      ((hu.continuousOn_fderiv_of_isOpen openHalfSpace.isOpen le_rfl).clm_apply continuousOn_const))
  have hac : halfSpaceMeasure lam ≪ volume.restrict openHalfSpace :=
    withDensity_absolutelyContinuous _ _
  constructor
  · rintro ⟨f, hf⟩
    have h1 := ae_eq_of_fst_ae_eq (isLocallyL2_of_memLp (Lp.memLp f.1))
      (isLocallyL2_of_continuousOn hjc) f.2 (isEdgeJet_of_contDiffOn hu) hf
    have h2 : MemLp j 2 (halfSpaceMeasure lam) := (Lp.memLp f.1).ae_eq (hac.ae_le h1)
    exact ⟨(ContinuousLinearMap.fst ℝ V (Fin 4 → V)).comp_memLp' h2, fun μ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => V) μ).comp
        (ContinuousLinearMap.snd ℝ V (Fin 4 → V))).comp_memLp' h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨f, hf⟩ := exists_halfSpaceSobolev_of_contDiffOn hu h1 h2
    exact ⟨f, hf.mono fun z hz => congrArg Prod.fst hz⟩

/-- An integral over a box of a function of `s`. -/
theorem setLIntegral_pi_univ (S : Fin 4 → Set ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in univ.pi S, g (z 3) =
      (∏ j ∈ Finset.univ.erase 3, volume (S j)) * ∫⁻ s in S 3, g s := by
  rw [volume_pi, Measure.restrict_pi_pi]
  have h := Measure.pi_map_eval (μ := fun i => volume.restrict (S i)) 3
  refine (lintegral_map (μ := Measure.pi fun i => volume.restrict (S i)) hg
    (measurable_pi_apply 3)).symm.trans ?_
  erw [h]
  rw [lintegral_smul_measure, smul_eq_mul]
  simp

/-- The box `(-c, c)³ × (0, c)` at the boundary. -/
def box (c : ℝ) : Set Coord := openHalfSpace ∩ ball 0 c

theorem measurableSet_box (c : ℝ) : MeasurableSet (box c) :=
  (openHalfSpace.isOpen.inter isOpen_ball).measurableSet

theorem box_eq {c : ℝ} (hc : 0 < c) :
    box c = univ.pi fun i => if i = 3 then Ioo 0 c else Ioo (-c) c := by
  ext z
  simp only [box, mem_inter_iff, mem_ball_zero_iff, pi_norm_lt_iff hc, Real.norm_eq_abs, abs_lt,
    mem_univ_pi]
  refine ⟨fun h i => ?_, fun h => ⟨?_, fun i => ?_⟩⟩
  · split_ifs with hi
    · subst hi
      exact ⟨h.1, (h.2 3).2⟩
    · exact h.2 i
  · have := h 3
    rw [if_pos rfl] at this
    exact this.1
  · have := h i
    split_ifs at this
    · exact ⟨by linarith [this.1], this.2⟩
    · exact this

/-- The square of the norm of a power of `s` on a box. -/
theorem eLpNorm_box_sq {c : ℝ} (hc : 0 < c) (q : ℝ) :
    eLpNorm ((box c).indicator fun z : Coord => z 3 ^ q) 2 (volume.restrict openHalfSpace) ^ 2 =
      ENNReal.ofReal ((2 * c) ^ 3) * ∫⁻ s in Ioo 0 c, ENNReal.ofReal (s ^ (2 * q)) := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (2 * q)) := by fun_prop
  have h1 : ∫⁻ z in box c, ‖z 3 ^ q‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ∫⁻ z in box c, ENNReal.ofReal (z 3 ^ (2 * q)) := by
    refine setLIntegral_congr_fun (measurableSet_box c) fun z hz => ?_
    have hz0 : 0 < z 3 := hz.1
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg hz0.le _), ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hz0.le _), ← Real.rpow_mul_natCast hz0.le]
    congr 2
    push_cast
    ring
  have h2 : ∏ j ∈ Finset.univ.erase (3 : Fin 4), volume (if j = 3 then Ioo 0 c else Ioo (-c) c) =
      ENNReal.ofReal ((2 * c) ^ 3) := by
    rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, if_false, Finset.prod_singleton, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_box c), Measure.restrict_restrict
    (measurableSet_box c), inter_eq_self_of_subset_left (s := box c) fun z hz => hz.1,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, h1, box_eq hc,
    setLIntegral_pi_univ _ hm, if_pos rfl, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The norm of a power of `s` on a box. -/
theorem eLpNorm_box {c q : ℝ} (hc : 0 < c) (hq : -1 / 2 < q) :
    eLpNorm ((box c).indicator fun z : Coord => z 3 ^ q) 2 (volume.restrict openHalfSpace) =
      ENNReal.ofReal √((2 * c) ^ 3 * (c ^ (2 * q + 1) / (2 * q + 1))) := by
  have hq' : -1 < 2 * q := by linarith
  have hq'' : 0 < 2 * q + 1 := by linarith
  have h2 : ∫⁻ s in Ioo 0 c, ENNReal.ofReal (s ^ (2 * q)) =
      ENNReal.ofReal (c ^ (2 * q + 1) / (2 * q + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
        integral_rpow (Or.inl hq'), Real.zero_rpow hq''.ne', sub_zero]
    · exact (intervalIntegral.integrableOn_Ioo_rpow_iff hc).2 hq'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg hs.1.le _
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [eLpNorm_box_sq hc, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow
    (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- Near the boundary `s^λ₀` lies in `s^(λ₀ + 1/2 + ε) L²` exactly when `ε < 0`. -/
theorem exists_halfSpaceLebesgue_rpow_iff (lam₀ ε : ℝ) :
    (∃ F : HalfSpaceLebesgue ℝ (lam₀ + 1 / 2 + ε),
      F =ᵐ[volume.restrict openHalfSpace]
        ({z | 0 < z 3} ∩ ball 0 1).indicator fun z => z 3 ^ lam₀) ↔ ε < 0 := by
  have h1 : (fun z : Coord => z 3 ^ (-(lam₀ + 1 / 2 + ε)) •
      (box 1).indicator (fun z => z 3 ^ lam₀) z) =
        (box 1).indicator fun z => z 3 ^ (-(1 / 2 + ε)) := by
    ext z
    by_cases hz : z ∈ box 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul, ← Real.rpow_add (hz.1)]
      congr 1
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
  have hm : AEStronglyMeasurable ((box 1).indicator fun z : Coord => z 3 ^ (-(1 / 2 + ε)))
      (volume.restrict openHalfSpace) :=
    (((measurable_pi_apply 3).pow_const _).indicator (measurableSet_box 1)).aestronglyMeasurable
  refine exists_halfSpaceLebesgue_iff.trans (h1 ▸ (and_iff_right hm).trans ?_)
  have h2 : ∀ x : ℝ≥0∞, x < ⊤ ↔ x ^ 2 < ⊤ := fun x => by simp [ENNReal.pow_lt_top_iff]
  have h3 : IntegrableOn (fun s : ℝ => s ^ (2 * -(1 / 2 + ε))) (Ioo 0 1) ↔
      ∫⁻ s in Ioo 0 1, ENNReal.ofReal (s ^ (2 * -(1 / 2 + ε))) < ⊤ := by
    refine (and_iff_right (measurable_id.pow_const _).aestronglyMeasurable).trans
      (hasFiniteIntegral_iff_ofReal ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [h2, eLpNorm_box_sq one_pos, ENNReal.mul_lt_top_iff]
  have h4 := h3.symm.trans (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos)
  constructor
  · rintro (h | h | h)
    · linarith [h4.1 h.2]
    · exact absurd h (by norm_num)
    · linarith [h4.1 (h ▸ ENNReal.zero_lt_top)]
  · exact fun h => Or.inl ⟨ENNReal.ofReal_lt_top, h4.2 (by linarith)⟩

end Spaces

section Weyl

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The bump function of the boxes. -/
def bump : ContDiffBump (0 : Coord) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The functions `s^r κ p` of the Weyl sequence. -/
def weylFunction (r : ℝ) (p : V) (z : Coord) : V := (z 3 ^ r * bump z) • p

theorem contDiffOn_weylFunction (r : ℝ) (p : V) : ContDiffOn ℝ 1 (weylFunction r p) openHalfSpace :=
  (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.rpow_const_of_ne fun _ hz => ne_of_gt hz).mul
    bump.contDiff.contDiffOn).smul contDiffOn_const

theorem smul_fderiv_weylFunction (r : ℝ) (p : V) {z : Coord} (hz : 0 < z 3) (μ : Fin 4) :
    z 3 • fderiv ℝ (weylFunction r p) z (Pi.single μ 1) = (z 3 ^ r *
      ((if μ = 3 then r else 0) * bump z + z 3 * fderiv ℝ bump z (Pi.single μ 1))) • p := by
  have h1 : HasFDerivAt (fun w : Coord => w 3 ^ r) _ z :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).rpow_const (Or.inl hz.ne')
  have h2 : HasFDerivAt bump (fderiv ℝ bump z) z :=
    (bump.contDiff.differentiable (n := 1) one_ne_zero z).hasFDerivAt
  have h3 := ((h1.mul h2).smul_const p).fderiv
  have h4 : fderiv ℝ (weylFunction r p) z =
      fderiv ℝ (fun w : Coord => (w 3 ^ r * bump w) • p) z := rfl
  rw [h4]
  erw [h3]
  have h5 : z 3 ^ (r - 1) = z 3 ^ r / z 3 := Real.rpow_sub_one hz.ne' r
  have h6 : z 3 ≠ 0 := hz.ne'
  by_cases h : μ = 3
  · subst h
    simp [h5, smul_smul]
    congr 1
    field_simp
    ring
  · simp [h, Ne.symm h, smul_smul]
    congr 1
    ring

/-- A bound for the bump function and its derivatives. -/
theorem exists_bound_bump : ∃ C, 0 ≤ C ∧ ∀ z : Coord, 0 < z 3 →
    |bump z| ≤ (box 2).indicator 1 z ∧
      ∀ μ, |fderiv ℝ bump z (Pi.single μ 1)| ≤ C * (box 2).indicator 1 z := by
  obtain ⟨C, hC⟩ := (bump.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((bump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun z hz => ?_⟩
  by_cases h : z ∈ box 2
  · rw [indicator_of_mem h, Pi.one_apply, mul_one]
    refine ⟨(abs_of_nonneg bump.nonneg).trans_le bump.le_one, fun μ =>
      ((fderiv ℝ bump z).le_opNorm _).trans ?_⟩
    rw [Pi.norm_single, norm_one, mul_one]
    exact hC z
  · have h1 : bump z = 0 := bump.zero_of_le_dist (not_lt.1 fun h2 => h ⟨hz, h2⟩)
    have h2 : fderiv ℝ bump z = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun w => h1.trans_le bump.nonneg)
    rw [h1, h2, indicator_of_notMem h]
    simp

/-- The value of an operator with constant coefficients on the functions of the Weyl sequence. -/
theorem sum_add_weylFunction {a : Fin 4 → V →L[ℝ] F} {b : V →L[ℝ] F} {lam : ℝ} {p : V}
    (hp : lam • a 3 p + b p = 0) (ε : ℝ) {z : Coord} (hz : 0 < z 3) :
    ∑ μ, a μ (z 3 • fderiv ℝ (weylFunction (lam + ε) p) z (Pi.single μ 1)) +
      b (weylFunction (lam + ε) p z) = z 3 ^ (lam + ε) • ((ε * bump z) • a 3 p +
        ∑ μ, (z 3 * fderiv ℝ bump z (Pi.single μ 1)) • a μ p) := by
  have hb : b p = -(lam • a 3 p) := eq_neg_of_add_eq_zero_right hp
  simp only [smul_fderiv_weylFunction _ _ hz, weylFunction, map_smul, hb, Fin.sum_univ_four,
    Fin.reduceEq, if_false, if_true]
  module

/-- The functions of the Weyl sequence lie in `s^(λ + 1/2) H¹₀`. -/
theorem exists_weylFunction (lam : ℝ) (p : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : HalfSpaceSobolev V (lam + 1 / 2), (∀ᵐ z ∂volume.restrict openHalfSpace,
      f.1 z = (weylFunction (lam + ε) p z,
        fun μ => z 3 • fderiv ℝ (weylFunction (lam + ε) p) z (Pi.single μ 1))) ∧
      ‖p‖ * √(4 / ε) ≤ ‖f‖ := by
  have hm := openHalfSpace.isOpen.measurableSet
  obtain ⟨C, hC0, hC⟩ := exists_bound_bump
  have hq : -1 / 2 < ε - 1 / 2 := by linarith
  have hpow : ∀ z : Coord, 0 < z 3 → z 3 ^ (-(lam + 1 / 2)) * z 3 ^ (lam + ε) = z 3 ^ (ε - 1 / 2) :=
    fun z hz => by
      rw [← Real.rpow_add hz]
      congr 1
      ring
  have key : ∀ {v : Coord → V} (r : Coord → ℝ) (B : ℝ), ContinuousOn v openHalfSpace →
      (∀ z : Coord, 0 < z 3 → v z = (z 3 ^ (lam + ε) * r z) • p) →
      (∀ z : Coord, 0 < z 3 → |r z| ≤ B * (box 2).indicator 1 z) →
        MemLp v 2 (halfSpaceMeasure (lam + 1 / 2)) := by
    intro v r B hv hvr hr
    have hg : MemLp ((box 2).indicator fun z : Coord => z 3 ^ (ε - 1 / 2)) 2
        (volume.restrict openHalfSpace) :=
      ⟨(((measurable_pi_apply 3).pow_const _).indicator
        (measurableSet_box 2)).aestronglyMeasurable,
          (eLpNorm_box two_pos hq).trans_lt ENNReal.ofReal_lt_top⟩
    refine memLp_halfSpaceMeasure_iff.2 ((hg.const_mul (B * ‖p‖)).mono'
      ((((continuous_apply 3).continuousOn.rpow_const fun z hz =>
        Or.inl (ne_of_gt hz)).smul hv).aestronglyMeasurable hm) ?_)
    filter_upwards [ae_restrict_mem hm] with z hz
    have hz0 : 0 < z 3 := hz
    rw [hvr z hz0, smul_smul, ← mul_assoc, hpow z hz0, norm_smul, norm_mul, Real.norm_eq_abs (r z),
      Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr z hz0)
      (Real.rpow_nonneg hz0.le _)) (norm_nonneg p)).trans_eq ?_
    by_cases h : z ∈ box 2
    · simp only [indicator_of_mem h, Pi.one_apply]
      ring
    · simp [indicator_of_notMem h]
  obtain ⟨f, hf⟩ := exists_halfSpaceSobolev_of_contDiffOn (contDiffOn_weylFunction (lam + ε) p)
    (key bump 1 (contDiffOn_weylFunction _ p).continuousOn (fun z _ => rfl) fun z hz => by
      simpa using (hC z hz).1) fun μ =>
    key _ (|lam + ε| + 2 * C) ((continuous_apply 3).continuousOn.smul
      (((contDiffOn_weylFunction (lam + ε) p).continuousOn_fderiv_of_isOpen openHalfSpace.isOpen
        le_rfl).clm_apply continuousOn_const)) (fun z hz => smul_fderiv_weylFunction _ p hz μ)
      fun z hz => by
        refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm)
        · rw [abs_mul]
          refine mul_le_mul ?_ (hC z hz).1 (abs_nonneg _) (abs_nonneg _)
          split_ifs
          · exact le_rfl
          · simp
        · by_cases h : z ∈ box 2
          · rw [abs_mul, mul_assoc]
            exact mul_le_mul ((norm_le_pi_norm z 3).trans (mem_ball_zero_iff.1 h.2).le)
              ((hC z hz).2 μ) (abs_nonneg _) zero_le_two
          · have := (hC z hz).2 μ
            rw [indicator_of_notMem h, mul_zero] at this ⊢
            rw [abs_nonpos_iff.1 this, mul_zero, abs_zero]
  refine ⟨f, hf, ?_⟩
  have h1 : ENNReal.ofReal (‖p‖ * √(4 / ε)) ≤ eLpNorm f.1 2 (halfSpaceMeasure (lam + 1 / 2)) := by
    have h2 : (2 * 1 : ℝ) ^ 3 * (1 ^ (2 * (ε - 1 / 2) + 1) / (2 * (ε - 1 / 2) + 1)) = 4 / ε := by
      rw [Real.one_rpow]
      field_simp
      ring
    rw [ENNReal.ofReal_mul (norm_nonneg p), ← h2, ← eLpNorm_box one_pos hq,
      eLpNorm_halfSpaceMeasure, ofReal_norm, ← enorm_norm, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae ?_
    filter_upwards [hf, ae_restrict_mem hm] with z h hz
    have hz0 : 0 < z 3 := hz
    by_cases hb : z ∈ box 1
    · rw [Pi.smul_apply, indicator_of_mem hb, h, norm_smul, norm_smul, norm_norm, mul_comm,
        ← hpow z hz0, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_fst_le _)) (norm_nonneg _)
      rw [weylFunction, norm_smul, norm_mul,
        bump.one_of_mem_closedBall (ball_subset_closedBall hb.2), norm_one, mul_one]
    · rw [Pi.smul_apply, indicator_of_notMem hb, smul_zero, norm_zero]
      exact norm_nonneg _
  exact (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top _)).1 h1

/-- The operator is bounded on the functions of the Weyl sequence up to a small multiple. -/
theorem exists_norm_le_weylFunction {E : Submodule ℝ F} {a : Fin 4 → V →L[ℝ] F} {b : V →L[ℝ] F}
    {lam : ℝ} {p : V} (hp : lam • a 3 p + b p = 0) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ g : HalfSpaceLebesgue E (lam - 1 / 2),
      (∀ᵐ z ∂volume.restrict openHalfSpace, (g z : F) = (z 3)⁻¹ •
        (∑ μ, a μ (z 3 • fderiv ℝ (weylFunction (lam + ε) p) z (Pi.single μ 1)) +
          b (weylFunction (lam + ε) p z))) → ‖g‖ ≤ C * (ε * √(4 / ε) + 1) := by
  have hm := openHalfSpace.isOpen.measurableSet
  obtain ⟨C, hC0, hC⟩ := exists_bound_bump
  refine ⟨8 * ‖a 3 p‖ + 32 * (C * ∑ μ, ‖a μ p‖), fun ε hε g hg => ?_⟩
  have hq : -1 / 2 < ε - 1 / 2 := by linarith [hε.1]
  have hq' : -1 / 2 < ε + 1 / 2 := by linarith [hε.1]
  have hε0 : 0 < ε := hε.1
  have hA : 0 ≤ ε * ‖a 3 p‖ := by positivity
  have hS : 0 ≤ C * ∑ μ, ‖a μ p‖ := by positivity
  have h1 : eLpNorm g 2 (halfSpaceMeasure (lam - 1 / 2)) ≤
      ENNReal.ofReal ((ε * ‖a 3 p‖) * (8 * √(4 / ε)) + (C * ∑ μ, ‖a μ p‖) * 32) := by
    rw [eLpNorm_halfSpaceMeasure]
    have hbound : ∀ᵐ z ∂volume.restrict openHalfSpace, ‖z 3 ^ (-(lam - 1 / 2)) • g z‖ ≤
        ‖((ε * ‖a 3 p‖) • (box 2).indicator (fun z : Coord => z 3 ^ (ε - 1 / 2)) +
          (C * ∑ μ, ‖a μ p‖) • (box 2).indicator (fun z : Coord => z 3 ^ (ε + 1 / 2))) z‖ := by
      filter_upwards [hg, ae_restrict_mem hm] with z h hz
      have hz0 : 0 < z 3 := hz
      have e1 : z 3 ^ (-(lam - 1 / 2)) * ((z 3)⁻¹ * z 3 ^ (lam + ε)) = z 3 ^ (ε - 1 / 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hz0, ← Real.rpow_add hz0]
        congr 1
        ring
      have e2 : z 3 ^ (ε + 1 / 2) = z 3 ^ (ε - 1 / 2) * z 3 := by
        rw [← Real.rpow_add_one hz0.ne']
        congr 1
        ring
      have e3 : ‖(ε * bump z) • a 3 p + ∑ μ, (z 3 * fderiv ℝ bump z (Pi.single μ 1)) • a μ p‖ ≤
          (ε * ‖a 3 p‖ + z 3 * (C * ∑ μ, ‖a μ p‖)) * (box 2).indicator 1 z := by
        have e4 : ‖(ε * bump z) • a 3 p‖ ≤ ε * (box 2).indicator 1 z * ‖a 3 p‖ := by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg hε0.le]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC z hz0).1 hε0.le)
            (norm_nonneg _)
        have e5 : ∀ μ, ‖(z 3 * fderiv ℝ bump z (Pi.single μ 1)) • a μ p‖ ≤
            z 3 * (C * (box 2).indicator 1 z) * ‖a μ p‖ := fun μ => by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg hz0.le]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hC z hz0).2 μ) hz0.le)
            (norm_nonneg _)
        refine (norm_add_le _ _).trans ((add_le_add e4 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => e5 μ))).trans_eq ?_)
        rw [← Finset.mul_sum]
        ring
      rw [norm_smul, Submodule.coe_norm, h, sum_add_weylFunction hp ε hz0, smul_smul, norm_smul,
        ← mul_assoc, ← norm_mul, e1, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)]
      refine (mul_le_mul_of_nonneg_left e3 (Real.rpow_nonneg hz0.le _)).trans
        ((le_of_eq ?_).trans (le_abs_self _))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hb : z ∈ box 2
      · simp only [indicator_of_mem hb, Pi.one_apply, e2]
        ring
      · simp [indicator_of_notMem hb]
    refine (eLpNorm_mono_ae hbound).trans ((eLpNorm_add_le ?_ ?_ one_le_two).trans ?_)
    · exact ((((measurable_pi_apply 3).pow_const _).indicator
        (measurableSet_box 2)).const_smul _).aestronglyMeasurable
    · exact ((((measurable_pi_apply 3).pow_const _).indicator
        (measurableSet_box 2)).const_smul _).aestronglyMeasurable
    rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_box two_pos hq, eLpNorm_box two_pos hq',
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul hS, Real.enorm_of_nonneg hA, Real.enorm_of_nonneg hS]
    have e1 : (2 : ℝ) ^ (2 * (ε - 1 / 2) + 1) ≤ 2 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hε.2])
    have e2 : (2 : ℝ) ^ (2 * (ε + 1 / 2) + 1) ≤ 2 ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hε.2])
    have e3 : √((2 * 2) ^ 3 * (2 ^ (2 * (ε - 1 / 2) + 1) / (2 * (ε - 1 / 2) + 1))) ≤
        8 * √(4 / ε) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow 8, Real.sq_sqrt (by positivity)]
      have h3 : 2 * (ε - 1 / 2) + 1 = 2 * ε := by ring
      norm_num at e1
      rw [h3] at e1 ⊢
      have h4 : (2 : ℝ) ^ (2 * ε) / (2 * ε) ≤ 4 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]
        nlinarith
      linarith
    have e4 : √((2 * 2) ^ 3 * (2 ^ (2 * (ε + 1 / 2) + 1) / (2 * (ε + 1 / 2) + 1))) ≤ 32 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num at e2
      have h4 : (2 : ℝ) ^ (2 * (ε + 1 / 2) + 1) / (2 * (ε + 1 / 2) + 1) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    gcongr
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
  have h2 : 0 ≤ ε * √(4 / ε) := by positivity
  nlinarith [norm_nonneg (a 3 p), mul_nonneg h2 hS]

/-- The operator lowers the weight by one: it is an isomorphism between spaces of no other
weights. -/
theorem eq_add_one_of_equiv [Nontrivial V] {E : Submodule ℝ F} {a : Fin 4 → V →L[ℝ] F}
    {b : V →L[ℝ] F} {α β : ℝ} (T : HalfSpaceSobolev V α ≃L[ℝ] HalfSpaceLebesgue E β)
    (hT : ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
      (T f z : F) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)) : α = β + 1 :=
  eq_add_one_of_dilation (ν := halfSpaceMeasure) (fun _ => rfl) (fun _ hu _ hf =>
    (isEdgeJet_of_contDiffOn (hu.of_le (by simp)).contDiffOn).congr
      (ae_restrict_of_ae_halfSpaceMeasure hf)) T hT

end Weyl

section General

variable {W : Type*} [TopologicalSpace W]
  {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {L₀ : (Coord → V) → Coord → F} {z₀ : Coord}
  {a a' : Fin 4 → V →L[ℝ] F} {b b' : V →L[ℝ] F}

open HalfSpace

/-- The derivative of `w ↦ (wᵘ - zᵘ) p` along `∂ᵥ`. -/
theorem fderiv_sub_smul (μ ν : Fin 4) (z : Coord) (p : V) :
    DifferentiableAt ℝ (fun v : Coord => (v μ - z μ) • p) z ∧
      fderiv ℝ (fun v : Coord => (v μ - z μ) • p) z (Pi.single ν 1) = if ν = μ then p else 0 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) μ z).sub_const
    (z μ)).smul_const p
  refine ⟨hd.differentiableAt, ?_⟩
  erw [hd.fderiv]
  show (Pi.single ν 1 : Coord) μ • p = _
  by_cases h : ν = μ
  · rw [if_pos h, h, Pi.single_eq_same, one_smul]
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), zero_smul]

/-- The normal operator at a boundary point is unique. -/
theorem isNormalOperator_unique (h : IsNormalOperator φ L₀ z₀ a b)
    (h' : IsNormalOperator φ L₀ z₀ a' b') : a = a' ∧ b = b' := by
  obtain ⟨⟨hz₀, -⟩, A, B, hA, hB, heq⟩ := h
  obtain ⟨-, A', B', hA', hB', heq'⟩ := h'
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz₀
  have key : ∀ z ∈ domain φ ∩ {z | 0 < z 3}, (∀ μ, A μ z = A' μ z) ∧ B z = B' z := by
    rintro z ⟨hz, hy⟩
    have hy0 : z 3 ≠ 0 := ne_of_gt hy
    refine ⟨fun μ => ContinuousLinearMap.ext fun p => ?_, ContinuousLinearMap.ext fun p => ?_⟩
    · have hd := fun ν => fderiv_sub_smul μ ν z p
      have e := (heq _ z hz hy (hd 0).1).symm.trans (heq' _ z hz hy (hd 0).1)
      have h1 : ∀ (C : Fin 4 → V →L[ℝ] F) (D : V →L[ℝ] F), ∑ ν, C ν (z 3 • fderiv ℝ
          (fun v : Coord => (v μ - z μ) • p) z (Pi.single ν 1)) + D ((z μ - z μ) • p) =
            z 3 • C μ p := fun C D => by
        simp only [(hd _).2, sub_self, zero_smul, map_zero, add_zero]
        rw [Fintype.sum_eq_single μ fun ν hν => by rw [if_neg hν, smul_zero, map_zero], if_pos rfl,
          map_smul]
      rw [h1, h1] at e
      exact smul_right_injective F hy0 e
    · have e := (heq (fun _ => p) z hz hy (differentiableAt_const p)).symm.trans
        (heq' (fun _ => p) z hz hy (differentiableAt_const p))
      simpa using e
  constructor
  · funext μ
    refine tendsto_nhds_unique (hA μ) ((hA' μ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((key z hz).1 μ).symm
  · refine tendsto_nhds_unique hB (hB'.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (key z hz).2.symm

/-- An elliptic uniformly degenerate operator has a normal operator at every boundary point of the
chart, which is elliptic. -/
theorem exists_isNormalOperator [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (h : IsEllipticUniformlyDegenerateOn φ L₀) (hz₀ : z₀ ∈ domain φ) (hy : z₀ 3 = 0) :
    ∃ a b, IsNormalOperator φ L₀ z₀ a b ∧
      ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective fun p => ∑ μ, ξ μ • a μ p := by
  obtain ⟨-, A, B, hA, hB, -, heq, hbij⟩ := h
  exact ⟨fun μ => A μ z₀, B z₀, ⟨⟨hz₀, hy⟩, A, B,
    fun μ => ((hA μ).continuousOn z₀ hz₀).mono_left (nhdsWithin_mono _ inter_subset_left),
    (hB.continuousOn z₀ hz₀).mono_left (nhdsWithin_mono _ inter_subset_left), heq⟩, hbij z₀ hz₀⟩

/-- The derivative of `s^λ p`. -/
theorem fderiv_rpow_smul (lam : ℝ) (p : V) {z : Coord} (hy : 0 < z 3) :
    DifferentiableAt ℝ (fun w : Coord => w 3 ^ lam • p) z ∧ ∀ μ : Fin 4,
      fderiv ℝ (fun w : Coord => w 3 ^ lam • p) z (Pi.single μ 1) =
        if μ = 3 then (lam * z 3 ^ (lam - 1)) • p else 0 := by
  have hd : HasFDerivAt (fun w : Coord => w 3 ^ lam • p) _ z :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).rpow_const
      (Or.inl hy.ne')).smul_const p
  refine ⟨hd.differentiableAt, fun μ => ?_⟩
  erw [hd.fderiv]
  by_cases hμ : μ = 3
  · subst hμ
    simp
  · simp [hμ, Ne.symm hμ]

/-- A solution `s^λ p` makes `λ` an indicial root. -/
theorem smul_add_eq_zero_of_solution (h : IsNormalOperator φ L₀ z₀ a b) {lam : ℝ} {p : V}
    (hp : ∀ z ∈ domain φ, 0 < z 3 → L₀ (fun z => z 3 ^ lam • p) z = 0) :
    lam • a 3 p + b p = 0 := by
  obtain ⟨⟨hz₀, -⟩, A, B, hA, hB, heq⟩ := h
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz₀
  have hev : ∀ {C : Coord → V →L[ℝ] F} {c : V →L[ℝ] F},
      Tendsto C (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 c) →
        Tendsto (fun z => C z p) (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 (c p)) := fun h =>
    ((ContinuousLinearMap.apply ℝ F p).continuous.tendsto _).comp h
  refine tendsto_nhds_unique (((hev (hA 3)).const_smul lam).add (hev hB))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hy : 0 < z 3 := hz.2
  obtain ⟨hd, hd'⟩ := fderiv_rpow_smul lam p hy
  have e := (heq _ z hz.1 hy hd).symm.trans (hp z hz.1 hy)
  simp only [hd'] at e
  rw [Fintype.sum_eq_single 3 fun ν hν => by rw [if_neg hν, smul_zero, map_zero], if_pos rfl,
    smul_smul, map_smul, map_smul] at e
  have h1 : z 3 * (lam * z 3 ^ (lam - 1)) = z 3 ^ lam * lam := by
    rw [Real.rpow_sub_one hy.ne']
    field_simp
  rw [h1, mul_smul, ← smul_add] at e
  exact ((smul_eq_zero.1 e).resolve_left (Real.rpow_pos_of_pos hy lam).ne').symm

/-- An operator with constant coefficients is its own normal operator at the origin of the
half-space, and a term with a further factor `y` does not count. -/
theorem isNormalOperator_chart (a : Fin 4 → V →L[ℝ] F) (b c : V →L[ℝ] F) :
    IsNormalOperator chart (fun u z =>
      ∑ μ, a μ (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b (u z) + z 3 • c (u z)) 0 a b := by
  refine ⟨⟨mem_domain_chart.2 le_rfl, rfl⟩, fun μ _ => a μ, fun z => b + z 3 • c,
    fun μ => tendsto_const_nhds, ?_, fun u z _ _ _ => by simp [add_assoc]⟩
  exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds

/-- The normal operator of `y ∂₃ - c`. -/
theorem isNormalOperator_sub_smul (J : V →L[ℝ] F) (c : ℝ) (hz₀ : z₀ ∈ domain φ) (hy : z₀ 3 = 0) :
    IsNormalOperator φ (fun u z => J (z 3 • fderiv ℝ u z (Pi.single 3 1) - c • u z)) z₀
      (fun μ => if μ = 3 then J else 0) (-c • J) := by
  refine ⟨⟨hz₀, hy⟩, fun μ _ => if μ = 3 then J else 0, fun _ => -c • J,
    fun μ => tendsto_const_nhds, tendsto_const_nhds, fun u z _ _ _ => ?_⟩
  rw [Fintype.sum_eq_single 3 fun μ hμ => by simp [hμ]]
  simp [sub_eq_add_neg]
/-- The operator `∂₃` is not uniformly degenerate and has no normal operator. -/
theorem not_isNormalOperator_fderiv [Nontrivial V] (z₀ : Coord) (a : Fin 4 → V →L[ℝ] V)
    (b : V →L[ℝ] V) :
    ¬ IsNormalOperator chart (fun (u : Coord → V) z => fderiv ℝ u z (Pi.single 3 1)) z₀ a b := by
  rintro ⟨⟨hz₀, hy⟩, A, B, hA, -, h⟩
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := chart) hz₀
  obtain ⟨p, hp⟩ := exists_ne (0 : V)
  refine hp (tendsto_nhds_unique (f := fun _ : Coord => p)
    (l := 𝓝[domain chart ∩ {z | 0 < z 3}] z₀) tendsto_const_nhds ?_)
  have h1 : Tendsto (fun z : Coord => z 3 • A 3 z p) (𝓝[domain chart ∩ {z | 0 < z 3}] z₀)
      (𝓝 (z₀ 3 • a 3 p)) :=
    ((continuous_apply 3).tendsto _ |>.mono_left nhdsWithin_le_nhds).smul
      (((ContinuousLinearMap.apply ℝ V p).continuous.tendsto _).comp (hA 3))
  rw [hy, zero_smul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hd := fun ν => fderiv_sub_smul 3 ν z p
  have e := h _ z hz.1 hz.2 (hd 0).1
  simp only [(hd _).2, sub_self, zero_smul, map_zero, add_zero] at e
  rw [Fintype.sum_eq_single 3 fun ν hν => by rw [if_neg hν, smul_zero, map_zero], if_pos rfl,
    if_pos trivial, map_smul] at e
  exact e.symm

/-- **The indicial roots do not depend on the chart.**  Let two expressions of a uniformly
degenerate operator, in charts around a boundary point `x`, differ by the change of coordinates and
isomorphisms of the fibres.  Then `λ a³ + b` has a kernel for both or for none. -/
theorem exists_kernel_iff_chart [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {x : W} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    {L L' : (Coord → V) → Coord → F} {a a' : Fin 4 → V →L[ℝ] F} {b b' : V →L[ℝ] F}
    (h : IsNormalOperator φ L (coords φ x) a b) (h' : IsNormalOperator ψ L' (coords ψ x) a' b')
    {M : Coord → V ≃L[ℝ] V} {N : Coord → F ≃L[ℝ] F}
    (hM : ContDiffOn ℝ 1 (fun z => (M z : V →L[ℝ] V)) (domain ψ))
    (hN : ContinuousOn (fun z => (N z : F →L[ℝ] F)) (domain ψ))
    (hL : ∀ u : Coord → V, ∀ z ∈ domain ψ, 0 < z 3 → param ψ z ∈ φ.source →
      DifferentiableAt ℝ u (coords φ (param ψ z)) →
      L' (fun w => M w (u (coords φ (param ψ w)))) z = N z (L u (coords φ (param ψ z)))) (lam : ℝ) :
    (∃ p, p ≠ 0 ∧ lam • a' 3 p + b' p = 0) ↔ ∃ p, p ≠ 0 ∧ lam • a 3 p + b p = 0 := by
  have key : ∀ p, lam • a' 3 (M (coords ψ x) p) + b' (M (coords ψ x) p) =
      N (coords ψ x) (lam • a 3 p + b p) := fun p => by
    have := DFunLike.congr_fun (indicial_chart_change hφ hψ hxφ hxψ h h' hM hN hL lam)
      (M (coords ψ x) p)
    simpa using this
  constructor
  · rintro ⟨p, hp, h0⟩
    refine ⟨(M (coords ψ x)).symm p, by simpa using hp, (N (coords ψ x)).map_eq_zero_iff.1 ?_⟩
    rw [← key, ContinuousLinearEquiv.apply_symm_apply, h0]
  · rintro ⟨p, hp, h0⟩
    exact ⟨M (coords ψ x) p, by simpa using hp, by rw [key, h0, map_zero]⟩

end General

section Bundle

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι → (Coord → fieldValues G) → Coord →
    Target 𝔸}

/-- So does an elliptic uniformly degenerate operator between the bundles of the equations. -/
theorem exists_isNormalOperator_bundle (h : IsEllipticUniformlyDegenerate P o L₀)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {z₀ : Coord} (hz₀ : z₀ ∈ domain φ) (hy : z₀ 3 = 0) :
    ∃ a b, IsNormalOperator φ (L₀ φ i) z₀ a b ∧
      ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Injective fun p => ∑ μ, ξ μ • a μ p := by
  obtain ⟨L, hL, hLe⟩ := h φ hφ i hi
  obtain ⟨a, b, ⟨h0, A, B, hA, hB, heq⟩, hbij⟩ := exists_isNormalOperator hL hz₀ hy
  let S : equationValues G →L[ℝ] Target 𝔸 := (equationValues G).subtypeL
  have hS : ∀ {C : Coord → fieldValues G →L[ℝ] equationValues G}
      {c : fieldValues G →L[ℝ] equationValues G} {l : Filter Coord}, Tendsto C l (𝓝 c) →
        Tendsto (fun z => S.comp (C z)) l (𝓝 (S.comp c)) := fun h =>
    ((ContinuousLinearMap.compL ℝ (fieldValues G) (equationValues G) (Target 𝔸)
      S).continuous.tendsto _).comp h
  refine ⟨fun μ => S.comp (a μ), S.comp b, ⟨h0, fun μ z => S.comp (A μ z), fun z => S.comp (B z),
    fun μ => hS (hA μ), hS hB, fun u z hz hy hu => ?_⟩, fun ξ hξ p q hpq => ?_⟩
  · rw [← hLe u z hz hy hu, heq u z hz hy hu]
    simp [S]
  · refine (hbij ξ hξ).injective (Subtype.ext ?_)
    simpa [S] using hpq

/-- **The choice of the chart is harmless**: for the linearisation at a Nahm pole, the normal
operator in any oriented chart around the boundary point and any trivialisation over it gives the
same indicial roots. -/
theorem isIndicialRoot_iff_of_chart [FiniteDimensional ℝ 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {t : Fin 3 → 𝔸} {F : Fields P} (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {i : P.ι} (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔ ∃ p, p ≠ 0 ∧ lam • a 3 p + b p = 0 :=
  isIndicialRoot_iff_of_isNormalOperator hpole hlie hx hφ hi hab

/-- The indicial roots at a Nahm pole lie symmetrically about zero. -/
theorem isIndicialRoot_neg_iff_of_isNahmPole [FiniteDimensional ℝ 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {t : Fin 3 → 𝔸} {F : Fields P} (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x (-lam) ↔
      IsIndicialRoot P o (scaledLinearization g F) x lam :=
  isIndicialRoot_neg_iff hpole hlie hx

/-- An indicial root at a boundary point is not an elliptic weight. -/
theorem not_isEllipticWeight_of_isIndicialRoot {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ}
    (h : IsIndicialRoot P o L₀ x lam) : ¬ IsEllipticWeight P o L₀ lam := by
  intro h'
  obtain ⟨φ, i, a, b, ⟨hφ, hxφ, hi⟩, hab, p, hp, h0⟩ := h
  obtain ⟨a', b', hab', T, hT⟩ := h' x hx φ hφ hxφ i hi
  obtain ⟨rfl, rfl⟩ := isNormalOperator_unique hab hab'
  obtain ⟨C, hC⟩ := exists_norm_le_weylFunction (E := equationValues G) h0
  refine hp (norm_le_zero_iff.1 ?_)
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖p‖ ≤ ‖T.symm.toContinuousLinearMap‖ * (C * (ε + √(ε / 4))) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    obtain ⟨f, hf, hf'⟩ := exists_weylFunction lam p hε.1
    have h1 := hC ε hε (T f) (by
      filter_upwards [hT f, hf] with z h1 h2
      rw [h1, h2])
    have h2 : ‖f‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T f‖ := by
      simpa using T.symm.toContinuousLinearMap.le_opNorm (T f)
    have h3 : √(4 / ε) * √(ε / 4) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg zero_le_four hε.1.le), div_mul_div_comm, mul_comm,
        div_self (mul_ne_zero hε.1.ne' four_ne_zero), Real.sqrt_one]
    calc ‖p‖ = ‖p‖ * √(4 / ε) * √(ε / 4) := by rw [mul_assoc, h3, mul_one]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * (C * (ε * √(4 / ε) + 1)) * √(ε / 4) :=
        mul_le_mul_of_nonneg_right (hf'.trans (h2.trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))) (Real.sqrt_nonneg _)
      _ = _ := by linear_combination ‖T.symm.toContinuousLinearMap‖ * C * ε * h3
  refine ge_of_tendsto ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds) key

/-- On a manifold without boundary every weight is elliptic. -/
theorem isEllipticWeight_of_boundary_eq_empty (h : (𝓡∂ 4).boundary W = ∅) (lam : ℝ) :
    IsEllipticWeight P o L₀ lam := fun _ hx => (h.le hx).elim

end Bundle

section Table

open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

/-- The Lie algebra of a closed group of unitary matrices with the operators of a triple. -/
theorem exists_triple_model (hG : IsCompactUnitaryGroup G)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hrel : t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1) :
    let _ := Gauge.frobeniusInner n
    let L := Submodule.span ℝ (Gauge.lieAlgebra G)
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
      ∃ (proj : Matrix n n ℂ →ₗ[ℝ] L) (cl : Fin 3 → L →ₗ[ℝ] L),
        (∀ X, proj (L.subtype X) = X) ∧
        (∀ a X, L.subtype (cl a X) = t a * L.subtype X - L.subtype X * t a) ∧
        (∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) ∧ _root_.NahmPole.IsTriple cl := by
  let _ := Gauge.frobeniusInner n
  have hcl := hG.isClosed
  have ht' : ∀ a, t a ∈ Gauge.lieAlgebra G := fun a => (Gauge.mem_span_lieAlgebra_iff hcl).1 (ht a)
  obtain ⟨proj, hproj⟩ := (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype
    |>.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨fun X hX Y hY => Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hcl
      ((Gauge.mem_span_lieAlgebra_iff hcl).1 hX) ((Gauge.mem_span_lieAlgebra_iff hcl).1 hY)),
    proj, fun a => Gauge.lieAd hcl ⟨t a, ht a⟩, fun X => LinearMap.congr_fun hproj X,
    fun a X => rfl, fun a p q => Gauge.re_trace_commutator
      (Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (ht' a)),
    Gauge.isTriple_lieAd hcl ht' hrel⟩

/-- **The choice of the chart and of the trivialisation plays no role** for the operator at a Nahm
pole: in each of them the indicial family has a kernel at the same numbers. -/
theorem isIndicialRoot_iff_of_isNormalOperator (hG : IsCompactUnitaryGroup G)
    (hpole : IsNahmPole g o t F) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    {b : fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) (lam : ℝ) :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔ ∃ p, p ≠ 0 ∧ lam • a 3 p + b p = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl', -, -⟩ :=
    exists_triple_model hG hpole.1.1 hpole.1.2
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  obtain ⟨M, N, hM⟩ := FurtherNotions.NahmPole.exists_indicialFrame hpole hφ hi hab hinc hproj hlie hcl'
  have key : ∀ p, lam • a 3 (M p) + b (M p) = N (lam • p + _root_.NahmPole.poleMap cl p) := fun p =>
    (congrArg₂ (fun v w => lam • v + w) (hM p).1 (hM p).2).trans (by rw [map_add, map_smul]; rfl)
  rw [isIndicialRoot_iff hpole hinc hproj hlie hcl' hx]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨M p, by simpa using hp, by rw [key, h, map_zero, ZeroMemClass.coe_zero]⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨M.symm p, by simpa using hp, ?_⟩
    rw [← M.apply_symm_apply p, key, ZeroMemClass.coe_eq_zero] at h
    exact N.map_eq_zero_iff.1 h

/-- At a Nahm pole the indicial family is `a₃ (lam + D)` with `a₃` injective, so the indicial roots
are minus the eigenvalues of `D`; and `D` has trace zero. -/
theorem trace_eq_zero_of_isNahmPole (hG : IsCompactUnitaryGroup G) (hpole : IsNahmPole g o t F)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {z : Coord}
    {a : Fin 4 → fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    {b : fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) z a b) :
    Function.Injective (a 3) ∧ ∃ D : fieldValues G →ₗ[ℝ] fieldValues G, (∀ p, a 3 (D p) = b p) ∧
      LinearMap.trace ℝ _ D = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl', -, -⟩ :=
    exists_triple_model hG hpole.1.1 hpole.1.2
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  obtain ⟨M, N, hM⟩ := FurtherNotions.NahmPole.exists_indicialFrame hpole hφ hi hab hinc hproj hlie hcl'
  have h3 : Function.Injective (a 3) := fun p q h => M.symm.injective (N.injective (Subtype.ext
    (((hM _).1.symm.trans (congrArg (a 3) (M.apply_symm_apply p))).trans
      (h.trans ((congrArg (a 3) (M.apply_symm_apply q)).symm.trans (hM _).1)))))
  have hD : ∀ p, a 3 (M.toLinearEquiv.conj (_root_.NahmPole.poleMap cl).toLinearMap p) = b p :=
    fun p => ((hM _).1.trans (hM _).2.symm).trans (congrArg b (M.apply_symm_apply p))
  exact ⟨h3, M.toLinearEquiv.conj (_root_.NahmPole.poleMap cl).toLinearMap, hD, by
    rw [LinearMap.trace_conj', FurtherNotions.NahmPole.trace_poleMap]⟩

/-- **The table of the source**: at a Nahm pole the indicial roots other than zero are the numbers
`±j` and `±(j + 1)`, where `j > 0` is a spin of the triple in the Lie algebra, so that the Casimir
has the eigenvalue `j (j + 1)`. -/
theorem isIndicialRoot_iff_spin (hG : IsCompactUnitaryGroup G) (hpole : IsNahmPole g o t F)
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} (h0 : lam ≠ 0) :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      ∃ j : ℝ, 0 < j ∧ lam ∈ ({j, -j, j + 1, -(j + 1)} : Set ℝ) ∧ ∃ X ∈ Gauge.lieAlgebra G, X ≠ 0 ∧
        -∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = (j * (j + 1)) • X := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl', hskew, htr⟩ :=
    exists_triple_model hG hpole.1.1 hpole.1.2
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  have hspin : ∀ (r : ℝ), (∃ p, p ≠ 0 ∧ _root_.NahmPole.casimir cl p = r • p) ↔
      ∃ X ∈ Gauge.lieAlgebra G, X ≠ 0 ∧
        -∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = r • X := fun r => by
    have hC : ∀ p, ((_root_.NahmPole.casimir cl p : Submodule.span ℝ (Gauge.lieAlgebra G)) :
        Matrix n n ℂ) = -∑ a, (t a * (t a * p - p * t a) - (t a * p - p * t a) * t a) := fun p => by
      have h1 : ∀ a, ((cl a (cl a p) : Submodule.span ℝ (Gauge.lieAlgebra G)) : Matrix n n ℂ) =
          t a * (t a * p - p * t a) - (t a * p - p * t a) * t a := fun a => by
        have h2 := hcl' a (cl a p)
        have h3 := hcl' a p
        simp only [Submodule.subtype_apply] at h2 h3
        rw [h2, h3]
      simp [_root_.NahmPole.casimir, h1]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 p.2, by simpa using hp, by
        rw [← hC, h]; rfl⟩
    · rintro ⟨X, hX, hX0, h⟩
      exact ⟨⟨X, Submodule.subset_span hX⟩, fun h' => hX0 (congrArg Subtype.val h'),
        Subtype.ext ((hC _).trans h)⟩
  rw [isIndicialRoot_iff hpole hinc hproj hlie hcl' hx,
    FurtherNotions.NahmPole.exists_smul_add_poleMap_iff]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · obtain ⟨j, hj, hj', hp⟩ :=
        FurtherNotions.NahmPole.exists_spin_of_blockPole_eq hskew htr h0 hu h
      exact ⟨j, hj, by rcases hj' with rfl | rfl <;> simp, (hspin _).1 hp⟩
    · obtain ⟨j, hj, hj', hp⟩ :=
        FurtherNotions.NahmPole.exists_spin_of_blockPole_eq hskew htr (neg_ne_zero.2 h0) hu h
      refine ⟨j, hj, ?_, (hspin _).1 hp⟩
      rcases hj' with h' | h'
      · exact Or.inl (neg_inj.1 h')
      · exact Or.inr (Or.inr (Or.inr (by rw [Set.mem_singleton_iff, ← h', neg_neg])))
  · rintro ⟨j, hj, hj', hX⟩
    obtain ⟨p, hp, h⟩ := (hspin _).2 hX
    rcases hj' with rfl | rfl | rfl | rfl
    · exact Or.inr (FurtherNotions.NahmPole.exists_blockPole_eq htr hj (Or.inl rfl) hp h)
    · exact Or.inl (FurtherNotions.NahmPole.exists_blockPole_eq htr hj (Or.inl rfl) hp h)
    · exact Or.inl (FurtherNotions.NahmPole.exists_blockPole_eq htr hj (Or.inr rfl) hp h)
    · exact Or.inr (FurtherNotions.NahmPole.exists_blockPole_eq htr hj (Or.inr (neg_neg _)) hp h)

/-- The indicial roots at a Nahm pole are symmetric about zero. -/
theorem isIndicialRoot_neg_iff (hG : IsCompactUnitaryGroup G) (hpole : IsNahmPole g o t F)
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x (-lam) ↔
      IsIndicialRoot P o (scaledLinearization g F) x lam := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl', hskew, htr⟩ :=
    exists_triple_model hG hpole.1.1 hpole.1.2
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  rw [isIndicialRoot_iff hpole hinc hproj hlie hcl' hx, isIndicialRoot_iff hpole hinc hproj hlie
    hcl' hx, FurtherNotions.NahmPole.exists_smul_add_poleMap_iff,
    FurtherNotions.NahmPole.exists_smul_add_poleMap_iff, neg_neg, or_comm]

end Table

open HalfSpace LinearisationSanity
open _root_.NahmPole (blockPole blockPole_sq casimir blockEquiv blockEquiv_poleMap)

/-- The only indicial root of `y ∂₃ - c` is `c`. -/
theorem isIndicialRoot_sub_smul_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} [Nontrivial (fieldValues G)] {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half)
    {J : fieldValues G →L[ℝ] Target 𝔸} (hJ : Function.Injective J) (c lam : ℝ) :
    IsIndicialRoot (bundle G) HalfSpace.orientation
      (fun _ _ u z => J (z 3 • fderiv ℝ u z (Pi.single 3 1) - c • u z)) x lam ↔ lam = c := by
  have key : ∀ p, lam • J p + (-c • J) p = (lam - c) • J p := fun p => by
    rw [sub_eq_add_neg, add_smul]
    rfl
  constructor
  · rintro ⟨φ, i, a, b, -, hab, p, hp, h⟩
    obtain ⟨rfl, rfl⟩ := isNormalOperator_unique hab
      (isNormalOperator_sub_smul J c hab.1.1 hab.1.2)
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((key p).symm.trans h)).resolve_right fun h0 =>
      hp (hJ (h0.trans (map_zero J).symm)))
  · rintro rfl
    have hy₀ := coords_three_of_mem_boundary hx
    obtain ⟨p, hp⟩ := exists_ne (0 : fieldValues G)
    exact ⟨chart, PUnit.unit, _, _, ⟨isOrientedChart_chart, mem_source_chart x, subset_univ _⟩,
      isNormalOperator_sub_smul J _ (mem_domain_chart.2 hy₀.ge) hy₀, p, hp,
        (key p).trans (by rw [sub_self, zero_smul])⟩

/-- **The indicial roots belong to the point**: at a boundary point the only one of `y ∂₃ - x⁰` is
the coordinate `x⁰` of that point. -/
theorem isIndicialRoot_sub_coord_smul_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} [Nontrivial (fieldValues G)] {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half)
    {J : fieldValues G →L[ℝ] Target 𝔸} (hJ : Function.Injective J) (lam : ℝ) :
    IsIndicialRoot (bundle G) HalfSpace.orientation (fun φ _ u z =>
      J (z 3 • fderiv ℝ u z (Pi.single 3 1) - coords chart (param φ z) 0 • u z)) x lam ↔
        lam = coords chart x 0 := by
  have hnormal : ∀ φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4),
      IsOrientedChart HalfSpace.orientation φ → x ∈ φ.source → coords φ x 3 = 0 →
      IsNormalOperator φ (fun u z =>
        J (z 3 • fderiv ℝ u z (Pi.single 3 1) - coords chart (param φ z) 0 • u z)) (coords φ x)
        (fun μ => if μ = 3 then J else 0) (-coords chart x 0 • J) := fun φ hφ hxφ hy => by
    have hz₀ := coords_mem_domain hxφ
    have hc := ((contDiffOn_coords_param hφ.1 chart_mem_maximalAtlas).continuousOn _
      ⟨hz₀, mem_source_chart (param φ (coords φ x))⟩).mono
        (inter_subset_inter_right (domain φ) fun z (_ : 0 < z 3) => mem_source_chart (param φ z))
    have hc' := ((continuous_apply 0).tendsto _).comp hc.tendsto
    rw [Function.comp_apply, param_coords hxφ] at hc'
    refine ⟨⟨hz₀, hy⟩, fun μ _ => if μ = 3 then J else 0,
      fun z => -coords chart (param φ z) 0 • J, fun μ => tendsto_const_nhds,
      hc'.neg.smul_const J, fun u z _ _ _ => ?_⟩
    rw [Fintype.sum_eq_single 3 fun μ hμ => by simp [hμ]]
    simp [sub_eq_add_neg]
  have key : ∀ p, lam • J p + (-coords chart x 0 • J) p = (lam - coords chart x 0) • J p :=
    fun p => by
      rw [sub_eq_add_neg, add_smul]
      rfl
  constructor
  · rintro ⟨φ, i, a, b, ⟨hφ, hxφ, -⟩, hab, p, hp, h⟩
    obtain ⟨rfl, rfl⟩ := isNormalOperator_unique hab (hnormal φ hφ hxφ hab.1.2)
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((key p).symm.trans h)).resolve_right fun h0 =>
      hp (hJ (h0.trans (map_zero J).symm)))
  · rintro rfl
    obtain ⟨p, hp⟩ := exists_ne (0 : fieldValues G)
    exact ⟨chart, PUnit.unit, _, _, ⟨isOrientedChart_chart, mem_source_chart x, subset_univ _⟩,
      hnormal chart isOrientedChart_chart (mem_source_chart x) (coords_three_of_mem_boundary hx),
      p, hp, (key p).trans (by rw [sub_self, zero_smul])⟩

/-- The pair `a = 0`, `ϕ = t₁ dx⁰ - t₂ dx¹`. -/
def tracelessHiggs : fieldValues group :=
  ⟨(0, tracelessPattern), fun ν => ⟨zero_mem _, (tracelessPair.2 ν).1⟩⟩

/-- The value of `L₀` at the pole on `s^λ p`. -/
theorem scaledLinearization_pole_rpow (lam : ℝ) (p : fieldValues group) {z : Coord} (hy : 0 < z 3) :
    scaledLinearization metric poleFields chart PUnit.unit (fun w => w 3 ^ lam • p) z =
      z 3 • linearization metric poleFields chart PUnit.unit z
        ((z 3 ^ lam • p.1.1, Pi.single 3 ((lam * z 3 ^ (lam - 1)) • p.1.1)),
          (z 3 ^ lam • p.1.2, Pi.single 3 ((lam * z 3 ^ (lam - 1)) • p.1.2))) := by
  refine (FurtherTheory.scaledLinearization_of_pos _ hy).trans ?_
  have h1 : ∀ μ : Fin 4, (fderiv ℝ (fun w : Coord => w 3 ^ lam • p) z (Pi.single μ 1)).1 =
      if μ = 3 then (lam * z 3 ^ (lam - 1)) • p.1 else 0 := fun μ => by
    refine (congrArg Subtype.val ((fderiv_rpow_smul lam p hy).2 μ)).trans ?_
    split_ifs <;> rfl
  refine congrArg (fun j => z 3 • linearization metric poleFields chart PUnit.unit z j)
    (Prod.ext (Prod.ext rfl (funext fun μ => ?_)) (Prod.ext rfl (funext fun μ => ?_)))
  · refine (congrArg Prod.fst (h1 μ)).trans ?_
    by_cases hμ : μ = 3
    · subst hμ; simp
    · simp [hμ]
  · refine (congrArg Prod.snd (h1 μ)).trans ?_
    by_cases hμ : μ = 3
    · subst hμ; simp
    · simp [hμ]

/-- At the Nahm pole of `SU(2)` on the half-space `-1` and `1` are indicial roots at every boundary
point, with the solutions `a = s⁻¹ (t₁ dx⁰ - t₂ dx¹)` and `ϕ = s (t₁ dx⁰ - t₂ dx¹)`. -/
theorem isIndicialRoot_pole {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) :
    IsIndicialRoot (bundle group) HalfSpace.orientation (scaledLinearization metric poleFields) x
        (-1) ∧
      IsIndicialRoot (bundle group) HalfSpace.orientation (scaledLinearization metric poleFields) x
        1 := by
  have hy₀ := coords_three_of_mem_boundary hx
  obtain ⟨a, b, hab, -⟩ := exists_isNormalOperator_bundle isEllipticUniformlyDegenerate_poleFields
    isOrientedChart_chart (i := PUnit.unit) (subset_univ _) (z₀ := coords chart x)
    (mem_domain_chart.2 hy₀.ge) hy₀
  have hne : tracelessPattern ≠ 0 := fun h => triple_one_ne_zero
    (neg_eq_zero.1 (congrFun h 1))
  have h0 : IsOrientedChart HalfSpace.orientation chart ∧ x ∈ chart.source ∧
      chart.source ⊆ (bundle group).baseSet PUnit.unit :=
    ⟨isOrientedChart_chart, mem_source_chart x, subset_univ _⟩
  refine ⟨⟨chart, PUnit.unit, a, b, h0, hab, tracelessPair, fun h => hne ?_,
    smul_add_eq_zero_of_solution hab fun z hz hy => ?_⟩, ⟨chart, PUnit.unit, a, b, h0, hab,
      tracelessHiggs, fun h => hne ?_, smul_add_eq_zero_of_solution hab fun z hz hy => ?_⟩⟩
  · exact congrArg (fun p : fieldValues group => p.1.1) h
  · refine (scaledLinearization_pole_rpow (-1) tracelessPair hy).trans ?_
    have h1 := linearizationAt_pole_root_neg_one hy
    have e : -1 * z 3 ^ (-1 - 1 : ℝ) = -((z 3)⁻¹ * (z 3)⁻¹) := by
      rw [neg_one_mul, Real.rpow_sub_one hy.ne', Real.rpow_neg_one, div_eq_mul_inv]
    simp only [tracelessPair, e, Real.rpow_neg_one, smul_zero, Pi.single_zero]
    rw [h1, smul_zero]
  · exact congrArg (fun p : fieldValues group => p.1.2) h
  · refine (scaledLinearization_pole_rpow 1 tracelessHiggs hy).trans ?_
    have h1 := linearizationAt_pole_root_one hy
    simp only [tracelessHiggs, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_smul,
      smul_zero, Pi.single_zero]
    rw [h1, smul_zero]

/-- The components of the zero fields in every chart. -/
theorem component_zeroFields (φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4))
    (i : (bundle group).ι) :
    zeroFields.connectionIn φ i = 0 ∧ zeroFields.higgsIn φ i = 0 := by
  constructor
  · funext z μ
    simp only [Fields.connectionIn, component, Pi.zero_apply]
    split_ifs <;> rfl
  · funext z μ
    show component φ (zeroFields.higgs.1 i) z μ = 0
    rw [component]
    split_ifs with h
    · exact (oneForm_apply (fun _ => (0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)) _ _).trans
        (Finset.sum_eq_zero fun ν _ => smul_zero _)
    · rfl

/-- At the zero fields the only indicial root is `0`. -/
theorem isIndicialRoot_zeroFields_iff {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) {lam : ℝ} :
    IsIndicialRoot (bundle group) HalfSpace.orientation (scaledLinearization metric zeroFields) x
      lam ↔ lam = 0 := by
  -- the zero order coefficient of the normal operator vanishes in every chart
  have key : ∀ {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)} {i : (bundle group).ι}
      {z₀ : Coord} {a : Fin 4 → fieldValues group →L[ℝ] Target (Matrix (Fin 2) (Fin 2) ℂ)}
      {b : fieldValues group →L[ℝ] Target (Matrix (Fin 2) (Fin 2) ℂ)},
      IsOrientedChart HalfSpace.orientation φ →
      IsNormalOperator φ (scaledLinearization metric zeroFields φ i) z₀ a b → ∀ p, b p = 0 := by
    intro φ i z₀ a b hφ h p
    obtain ⟨⟨hz₀, hy₀⟩, A, B, -, hB, heq⟩ := h
    have := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz₀
    have hc : ∀ ν, Tendsto (fun z => z 3 * divCoeff (gram metric φ) (domain φ) z ν)
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0) := fun ν => by
      have h1 := ((continuous_apply 3).continuousOn.mul
        (continuousOn_divCoeff metric hφ ν) z₀ hz₀).tendsto
      simp only [Pi.mul_apply, hy₀, zero_mul] at h1
      exact h1.mono_left (nhdsWithin_mono _ inter_subset_left)
    have hv : Tendsto (fun z => ((0 : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
        ∑ ν, (z 3 * divCoeff (gram metric φ) (domain φ) z ν) • p.1.2 ν,
        -∑ ν, (z 3 * divCoeff (gram metric φ) (domain φ) z ν) • p.1.1 ν))
          (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0) := by
      refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
      · simpa using tendsto_finsetSum Finset.univ fun ν _ => (hc ν).smul_const (p.1.2 ν)
      · simpa using (tendsto_finsetSum Finset.univ fun ν _ => (hc ν).smul_const (p.1.1 ν)).neg
    refine tendsto_nhds_unique
      (((ContinuousLinearMap.apply ℝ _ p).continuous.tendsto _).comp hB) (hv.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have e := heq (fun _ => p) z hz.1 hz.2 (differentiableAt_const p)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add] at e
    refine Eq.trans ?_ e
    refine ((FurtherTheory.scaledLinearization_of_pos _ hz.2).trans ?_).symm
    simp only [linearization, component_zeroFields, fderiv_fun_const]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext μ ν
      simp [jetLinearization, starTwo]
    · simp [jetLinearization, divergence, Finset.smul_sum, smul_smul]
    · simp [jetLinearization, divergence, Finset.smul_sum, smul_smul]
  constructor
  · rintro ⟨φ, i, a, b, ⟨hφ, -, hi⟩, hab, p, hp, h⟩
    obtain ⟨a', b', hab', hinj⟩ := exists_isNormalOperator_bundle
      isEllipticUniformlyDegenerate_zeroFields hφ hi hab.1.1 hab.1.2
    obtain rfl := (isNormalOperator_unique hab hab').1
    have h1 : lam • a 3 p = 0 :=
      ((add_zero _).symm.trans (congrArg (fun v => lam • a 3 p + v) (key hφ hab p)).symm).trans h
    refine (smul_eq_zero.1 h1).resolve_right fun h0 => hp ?_
    refine hinj (Pi.single 3 1) (by simp) ?_
    simp [h0]
  · rintro rfl
    have hy₀ := coords_three_of_mem_boundary hx
    obtain ⟨a, b, hab, -⟩ := exists_isNormalOperator_bundle
      isEllipticUniformlyDegenerate_zeroFields isOrientedChart_chart (i := PUnit.unit)
      (subset_univ _) (z₀ := coords chart x) (mem_domain_chart.2 hy₀.ge) hy₀
    refine ⟨chart, PUnit.unit, a, b, ⟨isOrientedChart_chart, mem_source_chart x, subset_univ _⟩,
      hab, constantPair, fun h => triple_one_ne_zero ?_, ?_⟩
    · simpa [constantPair] using congrArg (fun p : fieldValues group => p.1.2 0) h
    · exact (congrArg₂ (· + ·) (zero_smul ℝ _) (key isOrientedChart_chart hab _)).trans (add_zero 0)

/-- At the Nahm pole of `SU(2)` on the half-space the weights `-1` and `1` are not elliptic. -/
theorem not_isEllipticWeight_pole :
    ¬ IsEllipticWeight (bundle group) HalfSpace.orientation (scaledLinearization metric poleFields)
        (-1) ∧
      ¬ IsEllipticWeight (bundle group) HalfSpace.orientation
        (scaledLinearization metric poleFields) 1 :=
  ⟨not_isEllipticWeight_of_isIndicialRoot param_zero_mem_boundary
      (isIndicialRoot_pole param_zero_mem_boundary).1,
    not_isEllipticWeight_of_isIndicialRoot param_zero_mem_boundary
      (isIndicialRoot_pole param_zero_mem_boundary).2⟩

/-- At the zero fields the weight `0` is not elliptic. -/
theorem not_isEllipticWeight_zeroFields :
    ¬ IsEllipticWeight (bundle group) HalfSpace.orientation (scaledLinearization metric zeroFields)
      0 :=
  not_isEllipticWeight_of_isIndicialRoot param_zero_mem_boundary
    ((isIndicialRoot_zeroFields_iff param_zero_mem_boundary).2 rfl)

/-- The operator `J ∂₃` with `J ≠ 0` has no normal operator, so no weight is elliptic for it. -/
theorem not_isEllipticWeight_fderiv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} {J : fieldValues G →L[ℝ] Target 𝔸} (hJ : J ≠ 0) (lam : ℝ) :
    ¬ IsEllipticWeight (bundle G) HalfSpace.orientation
      (fun _ _ u z => J (fderiv ℝ u z (Pi.single 3 1))) lam := by
  intro h
  obtain ⟨a, b, ⟨⟨hz₀, hy⟩, A, B, hA, -, h⟩, -⟩ := h _ param_zero_mem_boundary chart
    isOrientedChart_chart (mem_source_chart _) PUnit.unit (subset_univ _)
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := chart) hz₀
  refine hJ (ContinuousLinearMap.ext fun p => tendsto_nhds_unique (f := fun _ : Coord => J p)
    (l := 𝓝[domain chart ∩ {z | 0 < z 3}] (coords chart (param chart 0))) tendsto_const_nhds ?_)
  have h1 := ((continuous_apply 3).tendsto _ |>.mono_left nhdsWithin_le_nhds).smul
    (((ContinuousLinearMap.apply ℝ (Target 𝔸) p).continuous.tendsto _).comp (hA 3))
  rw [hy, zero_smul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hd := fun ν => fderiv_sub_smul 3 ν z p
  have e := h _ z hz.1 hz.2 (hd 0).1
  simp only [(hd _).2, sub_self, zero_smul, map_zero, add_zero] at e
  rw [Fintype.sum_eq_single 3 fun ν hν => by rw [if_neg hν, smul_zero, map_zero], if_pos rfl,
    if_pos trivial, map_smul] at e
  exact e.symm

/-- Only zero commutes with the triple in the Lie algebra of `SU(2)`. -/
theorem eq_zero_of_commute_triple {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ Gauge.lieAlgebra group)
    (h : ∀ a, triple a * X = X * triple a) : X = 0 := by
  have htr := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff X).1 hX).2
  have h0 := congrFun₂ (h 0)
  have h1 := congrFun₂ (h 1) 0 1
  have h01 := h0 0 1
  have h10 := h0 1 0
  simp only [triple, SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
    at h01 h10 h1 htr
  simp at h01 h10 h1
  have e01 : X 0 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : Complex.I * X 0 1 = 0)).resolve_left Complex.I_ne_zero
    linear_combination h01
  have e10 : X 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : Complex.I * X 1 0 = 0)).resolve_left Complex.I_ne_zero
    linear_combination -h10
  have e11 : X 1 1 = 0 := by linear_combination htr / 2 + h1
  have e00 : X 0 0 = 0 := by linear_combination htr - e11
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- **The elliptic weights of the source's operator**: at the Nahm pole of `SU(2)` on the half-space
they are those between `-1` and `1`. -/
theorem isEllipticWeight_pole_iff {lam : ℝ} :
    IsEllipticWeight (bundle group) HalfSpace.orientation (scaledLinearization metric poleFields)
      lam ↔ |lam| < 1 := by
  let _ := Gauge.frobeniusInner (Fin 2)
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel
    Gauge.isCompact_specialUnitaryGroup.isClosed
    (fun g hg => (Matrix.mem_specialUnitaryGroup_iff.1 hg).1)
    (fun a => (Gauge.mem_span_lieAlgebra_iff Gauge.isCompact_specialUnitaryGroup.isClosed).1
      (triple_mem a)) triple_relations fun X hX => eq_zero_of_commute_triple hX
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra group))
  exact ⟨abs_lt_of_isEllipticWeight isNahmPole_poleFields
    (fun h => triple_one_ne_zero (congrFun h 1)) hinc hproj hlie hcl hskew htr hC
      param_zero_mem_boundary, isEllipticWeight_of_model isNahmPole_poleFields hinc hproj hlie hcl
        hskew htr hC⟩

/-- The pair `a = 0`, `ϕ = t₁ dx⁰ + t₂ dx¹ + t₃ dx²`. -/
def poleHiggs : fieldValues group :=
  ⟨(0, ![triple 0, triple 1, triple 2, 0]), fun ν => ⟨zero_mem _, by
    fin_cases ν
    exacts [triple_mem 0, triple_mem 1, triple_mem 2, zero_mem _]⟩⟩

/-- The root `-2`: at the pole `ϕ = y⁻¹ (t₁ dx⁰ + t₂ dx¹ + t₃ dx²)` the operator kills the multiple
`y⁻² (t₁ dx⁰ + t₂ dx¹ + t₃ dx²)` of its derivative along `y`. -/
theorem scaledLinearization_pole_neg_two {z : Coord} (hy : 0 < z 3) :
    scaledLinearization metric poleFields chart PUnit.unit (fun w => w 3 ^ (-2 : ℝ) • poleHiggs) z =
      0 := by
  refine (scaledLinearization_pole_rpow (-2) poleHiggs hy).trans ?_
  obtain ⟨r01, r12, r20⟩ := triple_relations
  have h : z 3 ≠ 0 := hy.ne'
  have e2 : z 3 ^ (-2 : ℝ) = (z 3)⁻¹ * (z 3)⁻¹ := by
    rw [Real.rpow_neg hy.le, Real.rpow_two, sq, mul_inv]
  have e3 : -2 * z 3 ^ (-2 - 1 : ℝ) = -2 * ((z 3)⁻¹ * (z 3)⁻¹ * (z 3)⁻¹) := by
    rw [Real.rpow_sub_one h, e2, div_eq_mul_inv]
  rw [e2, e3]
  simp only [poleHiggs, smul_zero, Pi.single_zero]
  refine smul_eq_zero_of_right _ ?_
  simp only [linearization, poleFields]
  rw [higgsIn_fields hy, connectionIn_fields, gram_chart hy.le, divCoeff_chart hy.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [jetLinearization]
    refine twoForm_eq_zero (fun μ ν => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [starTwo_swap 1 _ μ ν]; abel
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.2]
      simp [Fin.snoc, Fin.castLT, smul_smul]
      linear_combination (norm := module) (-2 * ((z 3)⁻¹ * (z 3)⁻¹ * (z 3)⁻¹)) • r01
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.1]
      simp [Fin.snoc, Fin.castLT, smul_smul]
      linear_combination (norm := module) (-2 * ((z 3)⁻¹ * (z 3)⁻¹ * (z 3)⁻¹)) • r12
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.1]
      simp [Fin.snoc, Fin.castLT, smul_smul]
      linear_combination (norm := module) (-2 * ((z 3)⁻¹ * (z 3)⁻¹ * (z 3)⁻¹)) • r20
    · rw [(starTwo_one_values fun μ ν => by abel).1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.1]
      simp [Fin.snoc, Fin.castLT]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply,
      Fin.snoc, Fin.castLT, smul_smul]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply,
      Fin.snoc, Fin.castLT, smul_smul]
    module

/-- The Casimir of the triple is two on the Lie algebra of `SU(2)`. -/
theorem casimir_triple {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ Gauge.lieAlgebra group) :
    -∑ a, (triple a * (triple a * X - X * triple a) - (triple a * X - X * triple a) * triple a) =
      (2 : ℝ) • X := by
  have htr := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff X).1 hX).2
  rw [Matrix.trace_fin_two, add_eq_zero_iff_eq_neg] at htr
  rw [Matrix.eta_fin_two X, htr]
  have hI := Complex.I_mul_I
  simp only [triple, SU2Rep.su2Mat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

/-- **The indicial roots of the source's operator**: at the Nahm pole of `SU(2)` on the half-space
they are `-2`, `-1`, `1` and `2`. -/
theorem isIndicialRoot_pole_iff {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) {lam : ℝ} :
    IsIndicialRoot (bundle group) HalfSpace.orientation (scaledLinearization metric poleFields) x
      lam ↔ lam ∈ ({-2, -1, 1, 2} : Set ℝ) := by
  by_cases h0 : lam = 0
  · subst h0
    refine iff_of_false (fun h => not_isEllipticWeight_of_isIndicialRoot hx h
      (isEllipticWeight_pole_iff.2 (by simp))) (by norm_num)
  rw [isIndicialRoot_iff_spin ⟨fun g hg => (Matrix.mem_specialUnitaryGroup_iff.1 hg).1,
    Gauge.isCompact_specialUnitaryGroup.isClosed⟩ isNahmPole_poleFields hx h0]
  constructor
  · rintro ⟨j, hj, hlam, X, hX, hX0, h⟩
    have h1 : j = 1 := by
      have h2 : ((j * (j + 1)) - 2) • X = 0 := by rw [sub_smul, ← h, casimir_triple hX, sub_self]
      have h3 := (smul_eq_zero.1 h2).resolve_right hX0
      nlinarith
    subst h1
    rcases hlam with h | h | h | h <;> rw [h] <;> norm_num
  · intro h
    refine ⟨1, one_pos, ?_, triple 1,
      (Gauge.mem_span_lieAlgebra_iff Gauge.isCompact_specialUnitaryGroup.isClosed).1 (triple_mem 1),
      triple_one_ne_zero, ?_⟩
    · rcases h with h | h | h | h <;> rw [h] <;> norm_num
    · rw [casimir_triple ((Gauge.mem_span_lieAlgebra_iff
        Gauge.isCompact_specialUnitaryGroup.isClosed).1 (triple_mem 1))]
      norm_num

end

end FurtherTheorems.NahmPole.EllipticWeightSanity
