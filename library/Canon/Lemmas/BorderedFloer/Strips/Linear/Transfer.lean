/-
Transfers of sections between strip coordinates of a covered surface.
-/
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMeasure
import Canon.Lemmas.FloerAnalysis.TRI.StripTransfer
import Canon.Lemmas.FloerAnalysis.TRI.WeightedSubstitution

/-!
# Transfers between strip coordinates

Two charts of a surface over the strip differ by a biholomorphism `T` between open sets of the
plane that preserves the open and the closed strip, and sections change by a smooth field `g` of
linear maps times a cut-off.  So a section `η` moves to `g · (η ∘ T)`.  When `g` and its
derivative are bounded, and `T'` is bounded above and below on the support of `g`, this is a
bounded operator on `L^p` and on the sections of class `W^{1,p}` with real values on the edges.

## Main definitions

* `BorderedFloer.Strips.Linear.Transfer`: the data.
* `BorderedFloer.Strips.Linear.Transfer.pullValue`,
  `BorderedFloer.Strips.Linear.Transfer.pullSection`: the operators.

## Main results

* `BorderedFloer.Strips.Linear.Transfer.coeFn_pullValue`,
  `BorderedFloer.Strips.Linear.Transfer.rep_pullSection`: their values.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Function FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A holomorphic change between open sets of the plane that preserves the open and the closed
strip, with a field of linear maps that is supported in its source and real on the edges, both
with the bounds that make the transfer bounded. -/
structure Transfer (d : ℕ) where
  /-- The change of coordinates. -/
  map : OpenPartialHomeomorph ℂ ℂ
  /-- It is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ map map.source
  /-- So is its inverse. -/
  differentiableOn_symm : DifferentiableOn ℂ map.symm map.target
  /-- It preserves the open strip. -/
  mem_open_iff : ∀ z ∈ map.source, map z ∈ complexStrip ↔ z ∈ complexStrip
  /-- It preserves the closed strip. -/
  mem_closed_iff : ∀ z ∈ map.source, (map z).re ∈ Icc (0 : ℝ) 1 ↔ z.re ∈ Icc (0 : ℝ) 1
  /-- The field. -/
  mult : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ mult
  /-- It is supported where the change is defined. -/
  support_subset : ∀ x ∈ tsupport mult ∩ strip, toC x ∈ map.source
  /-- On the edges it takes real vectors to real ones. -/
  real : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 →
    ∀ v ∈ CR.realSubspace d, mult x v ∈ CR.realSubspace d
  /-- The bound. -/
  bound : ℝ
  /-- The field and its derivative are bounded, and so are the derivative of the change and its
  inverse on the support. -/
  bounded : ∀ x ∈ tsupport mult ∩ strip, ‖mult x‖ ≤ bound ∧ ‖fderiv ℝ mult x‖ ≤ bound ∧
    ‖deriv map (toC x)‖ < bound ∧ 1 < bound * ‖deriv map (toC x)‖

namespace Transfer

variable {d : ℕ} (τ : Transfer d)

/-- The points of the open strip at which the derivative of the change is within the bounds. -/
def region : Set (ℝ × ℝ) :=
  interior strip ∩ (fun x : ℝ × ℝ => toC x) ⁻¹' (τ.map.source ∩
    {z | ‖deriv τ.map z‖ < τ.bound ∧ 1 < τ.bound * ‖deriv τ.map z‖})

/-- The region is open. -/
theorem isOpen_region : IsOpen τ.region :=
  isOpen_interior.inter (((continuous_norm.comp_continuousOn
      (τ.differentiableOn.deriv τ.map.open_source).continuousOn).isOpen_inter_preimage
        τ.map.open_source ((isOpen_Iio (a := τ.bound)).inter
          (isOpen_lt continuous_const (continuous_const.mul continuous_id)))).preimage
    Complex.equivRealProdCLM.symm.continuous)

/-- The region lies in the strip. -/
theorem region_subset : τ.region ⊆ strip := fun _ hx => interior_subset hx.1

/-- An inner point of the support lies in the region. -/
theorem mem_region {x : ℝ × ℝ} (hx : x ∈ interior strip) (hg : x ∈ tsupport τ.mult) :
    x ∈ τ.region :=
  have h := τ.bounded x ⟨hg, interior_subset hx⟩
  ⟨hx, τ.support_subset x ⟨hg, interior_subset hx⟩, h.2.2⟩

/-- The change on the region, read in pairs. -/
theorem hasFDerivAt_map {x : ℝ × ℝ} (hx : x ∈ τ.region) :
    HasFDerivAt (holoMap τ.map) (planeMul (deriv τ.map (toC x))) x :=
  hasFDerivAt_holoMap
    (((τ.differentiableOn _ hx.2.1).differentiableAt
      (τ.map.open_source.mem_nhds hx.2.1)).hasDerivAt)

/-- The change maps the region into the open strip. -/
theorem mapsTo_region : MapsTo (holoMap τ.map) τ.region (interior strip) := fun x hx => by
  rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  exact (τ.mem_open_iff _ hx.2.1).2 (mem_interior_strip_iff.1 hx.1)

/-- The change is injective on the region. -/
theorem injOn_region : InjOn (holoMap τ.map) τ.region := fun x hx y hy h => by
  refine (Complex.equivRealProdCLM.symm).injective (τ.map.injOn hx.2.1 hy.2.1 ?_)
  exact Complex.equivRealProdCLM.injective h

/-- The bound is positive on the region. -/
theorem bound_pos {x : ℝ × ℝ} (hx : x ∈ τ.region) : 0 < τ.bound :=
  (norm_nonneg _).trans_lt hx.2.2.1

/-- The Jacobian is bounded below on the region. -/
theorem one_le_det {x : ℝ × ℝ} (hx : x ∈ τ.region) :
    1 ≤ τ.bound ^ 2 * |(planeMul (deriv τ.map (toC x))).det| := by
  rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact one_le_pow₀ hx.2.2.2.le

/-- The field and its derivative are bounded on the strip. -/
theorem norm_mult_le {x : ℝ × ℝ} (hx : x ∈ strip) :
    ‖τ.mult x‖ ≤ max τ.bound 0 ∧ ‖fderiv ℝ τ.mult x‖ ≤ max τ.bound 0 := by
  by_cases hg : x ∈ tsupport τ.mult
  · exact ⟨(τ.bounded x ⟨hg, hx⟩).1.trans (le_max_left _ _),
      (τ.bounded x ⟨hg, hx⟩).2.1.trans (le_max_left _ _)⟩
  · rw [image_eq_zero_of_notMem_tsupport hg, fderiv_of_notMem_tsupport ℝ hg]
    exact ⟨norm_zero.trans_le (le_max_right _ _),
      (norm_zero (E := ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] Fin d → ℂ)).trans_le (le_max_right _ _)⟩

/-- A bounded field composed with the change is a bounded operator on `L^p`. -/
theorem exists_pull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {M : ℝ × ℝ → E →L[ℝ] F} (hM : ContinuousOn M τ.region) {C : ℝ}
    (hC : ∀ x ∈ τ.region, ‖M x‖ ≤ C) :
    ∃ T : Lp E p (volume.restrict strip) →L[ℝ] Lp F p (volume.restrict strip),
      ∀ η, T η =ᵐ[volume.restrict strip]
        τ.region.indicator fun x => M x (η (holoMap τ.map x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine exists_substitution_of_pow_le_det (τ' := fun x => planeMul (deriv τ.map (toC x))) hp
    τ.isOpen_region.measurableSet τ.region_subset
    (fun x hx => (τ.hasFDerivAt_map hx).hasFDerivWithinAt) τ.injOn_region
    (fun x hx => interior_subset (τ.mapsTo_region hx)) (fun x hx h => ?_)
    (hM.aestronglyMeasurable τ.isOpen_region.measurableSet)
    (C := max C 0 ^ p.toReal * τ.bound ^ 2) fun x hx => ?_
  · have := τ.one_le_det hx
    rw [h] at this
    norm_num at this
  · rw [mul_assoc]
    calc ‖M x‖ ^ p.toReal ≤ max C 0 ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) ((hC x hx).trans (le_max_left _ _))
            ENNReal.toReal_nonneg
      _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg (le_max_right _ _) _) (τ.one_le_det hx)

/-- The action on jets `(v, a, b)` of the change followed by the field. -/
def jetField (x : ℝ × ℝ) : TR.Jet d →L[ℝ] TR.Jet d :=
  let c := deriv τ.map (toC x)
  let v := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let a := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let b := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  ((τ.mult x).comp v).prod (((τ.mult x).comp (c.re • a + c.im • b) +
      (fderiv ℝ τ.mult x (1, 0)).comp v).prod
    ((τ.mult x).comp ((-c.im) • a + c.re • b) + (fderiv ℝ τ.mult x (0, 1)).comp v))

/-- The value of the action on jets. -/
theorem jetField_apply (x : ℝ × ℝ) (j : TR.Jet d) :
    τ.jetField x j = (τ.mult x j.1,
      τ.mult x ((deriv τ.map (toC x)).re • j.2.1 + (deriv τ.map (toC x)).im • j.2.2) +
        fderiv ℝ τ.mult x (1, 0) j.1,
      τ.mult x ((-(deriv τ.map (toC x)).im) • j.2.1 + (deriv τ.map (toC x)).re • j.2.2) +
        fderiv ℝ τ.mult x (0, 1) j.1) := rfl

/-- The action on jets is bounded on the region. -/
theorem norm_jetField_le {x : ℝ × ℝ} (hx : x ∈ τ.region) :
    ‖τ.jetField x‖ ≤ τ.bound * (2 * τ.bound + 2) := by
  have hB := (τ.bound_pos hx).le
  obtain ⟨hg, hd⟩ := τ.norm_mult_le (τ.region_subset hx)
  rw [max_eq_left hB] at hg hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  have hv : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have ha : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have hb : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  set c := deriv τ.map (toC x)
  have key : ∀ r s : ℝ, |r| ≤ τ.bound → |s| ≤ τ.bound → ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 →
      ‖τ.mult x (r • j.2.1 + s • j.2.2) + fderiv ℝ τ.mult x e j.1‖ ≤
        τ.bound * (2 * τ.bound + 2) * ‖j‖ := fun r s hr hs e he => by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖τ.mult x (r • j.2.1 + s • j.2.2)‖ ≤ τ.bound * (2 * τ.bound * ‖j‖) := by
      refine ((τ.mult x).le_opNorm _).trans (mul_le_mul hg ?_ (norm_nonneg _) hB)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul hr ha (norm_nonneg _) hB, mul_le_mul hs hb (norm_nonneg _) hB]
    have h2 : ‖fderiv ℝ τ.mult x e j.1‖ ≤ τ.bound * ‖j‖ :=
      ((fderiv ℝ τ.mult x e).le_opNorm _).trans (mul_le_mul
        (((fderiv ℝ τ.mult x).unit_le_opNorm e he).trans hd) hv (norm_nonneg _) hB)
    nlinarith [mul_nonneg hB (norm_nonneg j)]
  have hre := (Complex.abs_re_le_norm c).trans hx.2.2.1.le
  have him := (Complex.abs_im_le_norm c).trans hx.2.2.1.le
  rw [jetField_apply]
  refine max_le ?_ (max_le (key _ _ hre him _ (by simp [Prod.norm_def]))
    (key _ _ (by rwa [abs_neg]) hre _ (by simp [Prod.norm_def])))
  refine ((τ.mult x).le_opNorm _).trans ((mul_le_mul hg hv (norm_nonneg _) hB).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hB hB) (norm_nonneg j), mul_nonneg hB (norm_nonneg j)]

/-- The action on jets is continuous on the region. -/
theorem continuousOn_jetField : ContinuousOn τ.jetField τ.region := by
  have hc : ContinuousOn (fun x : ℝ × ℝ => deriv τ.map (toC x)) τ.region :=
    (τ.differentiableOn.deriv τ.map.open_source).continuousOn.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => hx.2.1
  have hg := τ.smooth.continuous.continuousOn (s := τ.region)
  have hd := fun e : ℝ × ℝ => ((τ.smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := e))).continuousOn (s := τ.region)
  refine continuousOn_clm_apply.2 fun j => ?_
  simp only [jetField_apply]
  exact (hg.clm_apply continuousOn_const).prodMk
    (((hg.clm_apply ((Complex.continuous_re.comp_continuousOn hc).smul continuousOn_const |>.add
      ((Complex.continuous_im.comp_continuousOn hc).smul continuousOn_const))).add
        ((hd _).clm_apply continuousOn_const)).prodMk
      ((hg.clm_apply (((Complex.continuous_im.comp_continuousOn hc).neg.smul
        continuousOn_const).add ((Complex.continuous_re.comp_continuousOn hc).smul
          continuousOn_const))).add ((hd _).clm_apply continuousOn_const)))

/-- The composite with the change has the weak derivatives of the chain rule on the region. -/
theorem hasWeakPartial_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f g₁ g₂ : ℝ × ℝ → Fin d → ℂ}
    (hf : MemLp f p (volume.restrict strip)) (hg₁ : MemLp g₁ p (volume.restrict strip))
    (hg₂ : MemLp g₂ p (volume.restrict strip)) (h₁ : HasWeakPartial strip (1, 0) f g₁)
    (h₂ : HasWeakPartial strip (0, 1) f g₂) (v : ℝ × ℝ) :
    MemLp (fun x => f (holoMap τ.map x)) p (volume.restrict τ.region) ∧
      HasWeakPartial τ.region v (fun x => f (holoMap τ.map x)) fun x =>
        (toC v * deriv τ.map (toC x)).re • g₁ (holoMap τ.map x) +
          (toC v * deriv τ.map (toC x)).im • g₂ (holoMap τ.map x) := by
  set e := Complex.equivRealProdCLM
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set μA := (volume : Measure (ℝ × ℝ)).restrict τ.region
  set μS := (volume : Measure (ℝ × ℝ)).restrict strip
  have hr : μS.restrict τ.region = μA := Measure.restrict_restrict_of_subset τ.region_subset
  have hmem : ∀ {h : ℝ × ℝ → Fin d → ℂ}, MemLp h p μS →
      MemLp (fun x => h (holoMap τ.map x)) p μA := by
    intro h hh
    obtain ⟨T, hT⟩ := τ.exists_pull (p := p) hp (M := fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ))
      continuousOn_const (C := 1) fun _ _ => ContinuousLinearMap.norm_id_le
    refine ((Lp.memLp (T (hh.toLp h))).mono_measure
      (Measure.restrict_mono τ.region_subset le_rfl)).ae_eq ?_
    have h1 := ae_restrict_of_ae (s := τ.region) (hT (hh.toLp h))
    rw [hr] at h1
    have h2 := ae_eq_comp_of_det_ne_zero (μ := volume)
      (τ' := fun x => planeMul (deriv τ.map (toC x))) τ.isOpen_region.measurableSet
      (fun x hx => (τ.hasFDerivAt_map hx).hasFDerivWithinAt) τ.injOn_region
      (fun x hx => interior_subset (τ.mapsTo_region hx))
      (fun x hx h0 => by have := τ.one_le_det hx; rw [h0] at this; norm_num at this)
      hh.coeFn_toLp
    filter_upwards [h1, h2, ae_restrict_mem τ.isOpen_region.measurableSet] with x hx hx' hxr
    rw [hx, indicator_of_mem hxr]
    exact hx'
  have hu := hmem hf
  have hg : MemLp (fun x => (toC v * deriv τ.map (toC x)).re • g₁ (holoMap τ.map x) +
      (toC v * deriv τ.map (toC x)).im • g₂ (holoMap τ.map x)) p μA := by
    have hc : ContinuousOn (fun x : ℝ × ℝ => toC v * deriv τ.map (toC x)) τ.region :=
      continuousOn_const.mul ((τ.differentiableOn.deriv τ.map.open_source).continuousOn.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => hx.2.1)
    have hb : ∀ᵐ x ∂μA, ‖toC v * deriv τ.map (toC x)‖ ≤ ‖toC v‖ * τ.bound :=
      (ae_restrict_mem τ.isOpen_region.measurableSet).mono fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hx.2.2.1.le (norm_nonneg _)
    refine MemLp.add ?_ ?_
    · refine (hmem hg₁).of_le_mul (c := ‖toC v‖ * τ.bound)
        ((Complex.continuous_re.comp_continuousOn hc).aestronglyMeasurable
          τ.isOpen_region.measurableSet |>.smul (hmem hg₁).1) (hb.mono fun x hx => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hx) (norm_nonneg _)
    · refine (hmem hg₂).of_le_mul (c := ‖toC v‖ * τ.bound)
        ((Complex.continuous_im.comp_continuousOn hc).aestronglyMeasurable
          τ.isOpen_region.measurableSet |>.smul (hmem hg₂).1) (hb.mono fun x hx => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans hx) (norm_nonneg _)
  refine ⟨hu, hasWeakPartial_of_memLp hu hg fun w hw hc hs => ?_⟩
  rw [τ.isOpen_region.interior_eq] at hs
  set φ : ℂ → ℝ := fun z => w (e z)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph e.toHomeomorph
  have hφU : tsupport φ ⊆ τ.map.source ∩ complexStrip := fun z hz => by
    have h := hs (tsupport_comp_subset_preimage w e.continuous hz)
    have h' := mem_interior_strip_iff.1 h.1
    have h'' : e.symm (e z) ∈ τ.map.source := h.2.1
    rw [e.symm_apply_apply] at h' h''
    exact ⟨h'', h'⟩
  have hsub : τ.map.target ∩ complexStrip ⊆ complexStrip := inter_subset_right
  have hi₁ := integral_fderiv_smul_eq_neg h₁
  have hi₂ := integral_fderiv_smul_eq_neg h₂
  simp only [show toC (1, 0) = (1 : ℂ) by simp [Complex.equivRealProdCLM_symm_apply],
    show toC (0, 1) = Complex.I by simp [Complex.equivRealProdCLM_symm_apply]] at hi₁ hi₂
  have key := weakPartial_comp_holomorphic (τ.map.open_source.inter isOpen_complexStrip)
    (τ.map.open_target.inter isOpen_complexStrip) (τ.differentiableOn.mono inter_subset_left)
    (τ.differentiableOn_symm.mono inter_subset_left)
    (fun z hz => ⟨τ.map.map_source hz.1, (τ.mem_open_iff z hz.1).2 hz.2⟩)
    (fun z hz => ⟨τ.map.map_target hz.1, by
      have h := τ.mem_open_iff _ (τ.map.map_target hz.1)
      rw [τ.map.right_inv hz.1] at h
      exact h.1 hz.2⟩)
    (fun z hz => τ.map.left_inv hz.1) (fun z hz => τ.map.right_inv hz.1)
    ((locallyIntegrableOn_complexStrip hf).mono_set hsub)
    ((locallyIntegrableOn_complexStrip hg₁).mono_set hsub)
    ((locallyIntegrableOn_complexStrip hg₂).mono_set hsub)
    (fun ψ h hc' hs' => hi₁ ψ h hc' (hs'.trans hsub))
    (fun ψ h hc' hs' => hi₂ ψ h hc' (hs'.trans hsub)) (e.symm v)
    (hw.comp e.contDiff) hφc hφU
  have ht : ∀ F : ℝ × ℝ → Fin d → ℂ, ∫ q : ℂ, F (e q) = ∫ x, F x := fun F =>
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding F
  have hd : ∀ z, fderiv ℝ φ z (e.symm v) = fderiv ℝ w (e z) v := fun z => by
    rw [show fderiv ℝ φ z = _ from ((hw.differentiable (by simp) _).hasFDerivAt.comp z
      e.toContinuousLinearMap.hasFDerivAt).fderiv]
    simp
  have hz : ∀ x ∉ τ.region, w x = 0 ∧ fderiv ℝ w x v = 0 := fun x hx => by
    have hx' : x ∉ tsupport w := fun h => hx (hs h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx', by simp [fderiv_of_notMem_tsupport ℝ hx']⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hz x hx).1],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hz x hx).2],
    ← ht, ← ht, eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  simp only [Function.comp_def] at key
  simp only [φ] at hd
  simpa only [hd, holoMap, e, ContinuousLinearEquiv.symm_apply_apply] using key

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The transfer on `L^p`, zero for infinite `p`. -/
def pullValue (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  if hp : p ≠ ⊤ then
    (τ.exists_pull hp (M := τ.mult) τ.smooth.continuous.continuousOn
      fun _ hx => (τ.norm_mult_le (τ.region_subset hx)).1).choose
  else 0

/-- The values of the transfer on `L^p`. -/
theorem coeFn_pullValue (hp : p ≠ ⊤) (η : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    τ.pullValue p η =ᵐ[volume.restrict strip] fun x => τ.mult x (η (holoMap τ.map x)) := by
  rw [pullValue, dif_pos hp]
  filter_upwards [(τ.exists_pull hp (M := τ.mult) τ.smooth.continuous.continuousOn
    fun x hx => (τ.norm_mult_le (τ.region_subset hx)).1).choose_spec η,
    ae_restrict_mem_interior] with x hx hxi
  rw [hx]
  by_cases hr : x ∈ τ.region
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr,
      image_eq_zero_of_notMem_tsupport fun hg => hr (τ.mem_region hxi hg)]
    rfl

/-- The transferred representative is continuous on the closed strip. -/
theorem continuousOn_mult_rep (ξ : TR.StripSections d p) :
    ContinuousOn (fun x => τ.mult x (CR.rep ξ (holoMap τ.map x))) strip := by
  intro x hx
  set O : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => toC x) ⁻¹' τ.map.source
  have hO : IsOpen O := τ.map.open_source.preimage Complex.equivRealProdCLM.symm.continuous
  by_cases hxO : toC x ∈ τ.map.source
  · have hmaps : MapsTo (holoMap τ.map) (strip ∩ O) strip := fun y hy =>
      ⟨by simpa [holoMap] using (τ.mem_closed_iff _ hy.2).2 (by
        simpa [Complex.equivRealProdCLM_symm_apply] using hy.1.1), trivial⟩
    exact (τ.smooth.continuous.continuousWithinAt.clm_apply
      ((CR.continuousOn_rep ξ _ (hmaps ⟨hx, hxO⟩)).comp
        (Complex.equivRealProdCLM.continuous.continuousAt.comp_continuousWithinAt
          ((τ.map.continuousAt hxO).comp_continuousWithinAt
            Complex.equivRealProdCLM.symm.continuous.continuousWithinAt)) hmaps)
      ).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin strip (hO.mem_nhds hxO))
  · have h0 : τ.mult =ᶠ[𝓝 x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hxO (τ.support_subset x ⟨h, hx⟩)
    refine (continuousWithinAt_const (b := (0 : Fin d → ℂ))).congr_of_eventuallyEq
      ((h0.filter_mono nhdsWithin_le_nhds).mono fun y hy => ?_) ?_
    · simp [hy]
    · simp [h0.eq_of_nhds]

/-- The transferred jets of a section form a section. -/
theorem mem_of_jets (hp : p ≠ ⊤) (ξ : TR.StripSections d p)
    {ζ : Lp (TR.Jet d) p (volume.restrict strip)}
    (hζ : ⇑ζ =ᵐ[volume.restrict strip]
      τ.region.indicator fun x => τ.jetField x (CR.jet ξ (holoMap τ.map x))) :
    ζ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p := by
  classical
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set j := CR.jet ξ
  have hm : ∀ L : TR.Jet d →L[ℝ] (Fin d → ℂ), MemLp (fun x => L (j x)) p
      (volume.restrict strip) := fun L => L.comp_memLp' (Lp.memLp j)
  set P₀ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  set P₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  set P₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have hjet : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      ζ x = τ.jetField x (j (holoMap τ.map x)) := by
    filter_upwards [hζ, ae_restrict_mem_interior] with x hx hxi
    rw [hx]
    by_cases hr : x ∈ τ.region
    · rw [indicator_of_mem hr]
    · have hg : x ∉ tsupport τ.mult := fun hg => hr (τ.mem_region hxi hg)
      rw [indicator_of_notMem hr, jetField_apply, image_eq_zero_of_notMem_tsupport hg,
        fderiv_of_notMem_tsupport ℝ hg]
      simp only [zero_apply, add_zero]
      rfl
  have key : ∀ v : ℝ × ℝ, HasWeakPartial strip v
      (fun x => τ.mult x ((j (holoMap τ.map x)).1))
      (fun x => τ.mult x ((toC v * deriv τ.map (toC x)).re • (j (holoMap τ.map x)).2.1 +
        (toC v * deriv τ.map (toC x)).im • (j (holoMap τ.map x)).2.2) +
        fderiv ℝ τ.mult x v (j (holoMap τ.map x)).1) := fun v => by
    obtain ⟨hu, hw⟩ := τ.hasWeakPartial_comp hp (hm P₀) (hm P₁) (hm P₂) ξ.2.1.1 ξ.2.1.2 v
    exact LP.hasWeakPartial_clm_apply CR.measurableSet_strip τ.region_subset
      (isClosed_tsupport τ.mult) (fun x hx => by
        rw [τ.isOpen_region.interior_eq]; exact τ.mem_region hx.2 hx.1)
      τ.smooth (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      (hu.locallyIntegrable Fact.out) hw
  refine ⟨⟨(key (1, 0)).congr ?_ ?_, (key (0, 1)).congr ?_ ?_⟩,
    (strip ∩ (fun x : ℝ × ℝ => toC x) ⁻¹' τ.map.source).indicator
      (fun x => τ.mult x (CR.rep ξ (holoMap τ.map x))), ?_, ?_, fun t => ?_⟩
  · exact hjet.mono fun x hx => ((congrArg Prod.fst hx).trans
      (congrArg Prod.fst (τ.jetField_apply x _))).symm
  · exact hjet.mono fun x hx => by
      have h := congrArg (fun z : TR.Jet d => z.2.1) (hx.trans (τ.jetField_apply x _))
      simp [Complex.equivRealProdCLM_symm_apply] at h ⊢
      exact h.symm
  · exact hjet.mono fun x hx => ((congrArg Prod.fst hx).trans
      (congrArg Prod.fst (τ.jetField_apply x _))).symm
  · exact hjet.mono fun x hx => by
      have h := congrArg (fun z : TR.Jet d => z.2.2) (hx.trans (τ.jetField_apply x _))
      simp [Complex.equivRealProdCLM_symm_apply] at h ⊢
      exact h.symm
  · exact (τ.continuousOn_mult_rep ξ).congr fun y hy => by
      by_cases hy' : toC y ∈ τ.map.source
      · exact indicator_of_mem (s := strip ∩ _) ⟨hy, hy'⟩ _
      · simp [hy', image_eq_zero_of_notMem_tsupport fun h =>
          hy' (τ.support_subset y ⟨h, hy⟩)]
  · have hcomp := ae_eq_comp_of_det_ne_zero (μ := volume)
      (τ' := fun x => planeMul (deriv τ.map (toC x))) τ.isOpen_region.measurableSet
      (fun x hx => (τ.hasFDerivAt_map hx).hasFDerivWithinAt) τ.injOn_region
      (fun x hx => interior_subset (τ.mapsTo_region hx))
      (fun x hx h0 => by have := τ.one_le_det hx; rw [h0] at this; norm_num at this)
      (CR.rep_ae_eq ξ)
    rw [← Measure.restrict_restrict_of_subset τ.region_subset] at hcomp
    filter_upwards [hjet, (ae_restrict_iff' τ.isOpen_region.measurableSet).1 hcomp,
      ae_restrict_mem_interior] with x hx hx' hxi
    refine (congrArg Prod.fst (hx.trans (τ.jetField_apply x _))).trans ?_
    by_cases hg : x ∈ tsupport τ.mult
    · have hr := τ.mem_region hxi hg
      rw [indicator_of_mem (s := strip ∩ _) ⟨τ.region_subset hr, hr.2.1⟩]
      exact congrArg (τ.mult x) (hx' hr)
    · simp [indicator_apply, image_eq_zero_of_notMem_tsupport hg]
  · have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 → (strip ∩ (fun x : ℝ × ℝ => toC x) ⁻¹'
        τ.map.source).indicator (fun x => τ.mult x (CR.rep ξ (holoMap τ.map x))) (a, t) ∈
          CR.realSubspace d := fun a ha => by
      by_cases hm : (a, t) ∈ strip ∩ (fun x : ℝ × ℝ => toC x) ⁻¹' τ.map.source
      · rw [indicator_of_mem hm]
        refine τ.real _ hm.1 ha _ ?_
        set y := holoMap τ.map (a, t)
        have hy : y.1 ∈ Icc (0 : ℝ) 1 := by
          simpa [y, holoMap] using (τ.mem_closed_iff _ hm.2).2 (by
            simpa [Complex.equivRealProdCLM_symm_apply] using hm.1.1)
        have hy' : y.1 ∉ Ioo (0 : ℝ) 1 := fun h => by
          have h2 := (τ.mem_open_iff _ hm.2).1 (by simpa [y, holoMap, complexStrip] using h)
          rcases ha with rfl | rfl <;>
            simp [complexStrip, Complex.equivRealProdCLM_symm_apply] at h2
        rcases lt_or_eq_of_le hy.1 with h | h
        · rcases lt_or_eq_of_le hy.2 with h' | h'
          · exact absurd ⟨h, h'⟩ hy'
          · rw [show y = (1, y.2) from Prod.ext h' rfl]
            exact CR.rep_mem_right ξ _
        · rw [show y = (0, y.2) from Prod.ext h.symm rfl]
          exact CR.rep_mem_left ξ _
      · rw [indicator_of_notMem hm]
        exact zero_mem _
    exact ⟨hedge 0 (Or.inl rfl), hedge 1 (Or.inr rfl)⟩

/-- The transfer of sections, zero for infinite `p`. -/
def pullSection (p : ℝ≥0∞) [Fact (1 ≤ p)] : TR.StripSections d p →L[ℝ] TR.StripSections d p :=
  if hp : p ≠ ⊤ then
    ((τ.exists_pull hp τ.continuousOn_jetField fun _ hx => τ.norm_jetField_le hx).choose.comp
      (stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
        p).subtypeL).codRestrict _ fun ξ => τ.mem_of_jets hp ξ
          ((τ.exists_pull hp τ.continuousOn_jetField
            fun _ hx => τ.norm_jetField_le hx).choose_spec _)
  else 0

/-- The jets of a transferred section. -/
theorem jet_pullSection (hp : p ≠ ⊤) (ξ : TR.StripSections d p) :
    CR.jet (τ.pullSection p ξ) =ᵐ[volume.restrict strip]
      fun x => τ.jetField x (CR.jet ξ (holoMap τ.map x)) := by
  simp only [pullSection, hp, ne_eq, not_false_eq_true, ↓reduceDIte]
  filter_upwards [(τ.exists_pull hp τ.continuousOn_jetField
    fun _ hx => τ.norm_jetField_le hx).choose_spec (CR.jet ξ), ae_restrict_mem_interior]
    with x hx hxi
  refine hx.trans ?_
  by_cases hr : x ∈ τ.region
  · rw [indicator_of_mem hr]
    rfl
  · have hg : x ∉ tsupport τ.mult := fun hg => hr (τ.mem_region hxi hg)
    rw [indicator_of_notMem hr, jetField_apply, image_eq_zero_of_notMem_tsupport hg,
      fderiv_of_notMem_tsupport ℝ hg]
    simp only [zero_apply, add_zero]
    rfl

/-- The representative of a transferred section. -/
theorem rep_pullSection (hp : p ≠ ⊤) (ξ : TR.StripSections d p) {x : ℝ × ℝ} (hx : x ∈ strip) :
    CR.rep (τ.pullSection p ξ) x = τ.mult x (CR.rep ξ (holoMap τ.map x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hc : ContinuousOn (fun x => τ.mult x (CR.rep ξ (holoMap τ.map x))) strip :=
    τ.continuousOn_mult_rep ξ
  refine CR.rep_eqOn _ hc ?_ hx
  have hcomp := ae_eq_comp_of_det_ne_zero (μ := volume)
    (τ' := fun x => planeMul (deriv τ.map (toC x))) τ.isOpen_region.measurableSet
    (fun x hx => (τ.hasFDerivAt_map hx).hasFDerivWithinAt) τ.injOn_region
    (fun x hx => interior_subset (τ.mapsTo_region hx))
    (fun x hx h0 => by have := τ.one_le_det hx; rw [h0] at this; norm_num at this)
    (CR.rep_ae_eq ξ)
  rw [← Measure.restrict_restrict_of_subset τ.region_subset] at hcomp
  filter_upwards [τ.jet_pullSection hp ξ, (ae_restrict_iff' τ.isOpen_region.measurableSet).1 hcomp,
    ae_restrict_mem_interior] with y hy hy' hyi
  refine (congrArg Prod.fst (hy.trans (τ.jetField_apply y _))).trans ?_
  by_cases hg : y ∈ tsupport τ.mult
  · exact congrArg (τ.mult y) (hy' (τ.mem_region hyi hg))
  · simp [image_eq_zero_of_notMem_tsupport hg]

end Transfer

end BorderedFloer.Strips.Linear
