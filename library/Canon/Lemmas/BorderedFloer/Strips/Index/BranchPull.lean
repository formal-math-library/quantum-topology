/-
Pulling sections back along a holomorphic map with critical points, cut off in the open strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.Transfer
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Pulls along branched maps

Let `v` be holomorphic near a compact set of the open strip, injective on each of finitely many
measurable pieces that cover it up to a null set, and let `g` be a field supported there.  Although
`v'` may vanish, `x ↦ g x (η (v x))` is a bounded operator on sections of class `W^{1,p}`, `2 < p`:
the values are bounded by the norm, and the derivatives carry the weight `v'`, whose `p`th power is
a bounded multiple of the Jacobian.  The same weight makes fields bounded by `|v'|` act on `L^p`.

## Main definitions and results

* `BorderedFloer.Strips.Index.BranchPull`: the data.
* `BorderedFloer.Strips.Index.BranchPull.exists_weightedPull`: the operators on `L^p`.
* `BorderedFloer.Strips.Index.BranchPull.exists_sectionPull`: the operator on sections.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Function FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Index

open Complex (equivRealProdCLM)

/-- A holomorphic map near a compact set of the open strip, injective on finitely many pieces
that cover the set up to a null set and avoid its critical points, with a field supported there. -/
structure BranchPull (d e : ℕ) where
  /-- The map. -/
  map : ℂ → ℂ
  /-- Where it is holomorphic. -/
  source : Set ℂ
  /-- The source is open. -/
  isOpen_source : IsOpen source
  /-- The source lies in the open strip. -/
  source_subset : source ⊆ complexStrip
  /-- The map is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ map source
  /-- Its values are in the closed strip. -/
  mapsTo : ∀ z ∈ source, (map z).re ∈ Icc (0 : ℝ) 1
  /-- The field. -/
  mult : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ mult
  /-- Its support is compact. -/
  compact : HasCompactSupport mult
  /-- Its support is in the source. -/
  support_subset : ∀ x ∈ tsupport mult, equivRealProdCLM.symm x ∈ source
  /-- The number of pieces. -/
  count : ℕ
  /-- The pieces. -/
  piece : Fin count → Set (ℝ × ℝ)
  /-- They are measurable. -/
  measurable : ∀ l, MeasurableSet (piece l)
  /-- They are disjoint. -/
  disjoint : Pairwise (Disjoint on piece)
  /-- They lie in the source, off the critical points. -/
  piece_subset : ∀ l, ∀ x ∈ piece l,
    equivRealProdCLM.symm x ∈ source ∧ deriv map (equivRealProdCLM.symm x) ≠ 0
  /-- The map is injective on each. -/
  injOn : ∀ l, InjOn (holoMap map) (piece l)
  /-- They cover the support up to a null set. -/
  cover : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ tsupport mult → ∃ l, x ∈ piece l

/-- Three bounded maps to `L^p` are the components of one to jets. -/
theorem exists_jetMap {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A B C : W →L[ℝ] Lp (Fin n → ℂ) p μ) :
    ∃ T : W →L[ℝ] Lp (TR.Jet n) p μ, ∀ w, T w =ᵐ[μ] fun x => (A w x, B w x, C w x) := by
  let ι₁ : (Fin n → ℂ) →L[ℝ] TR.Jet n := ContinuousLinearMap.inl ℝ _ _
  let ι₂ : (Fin n → ℂ) →L[ℝ] TR.Jet n :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
  let ι₃ : (Fin n → ℂ) →L[ℝ] TR.Jet n :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
  refine ⟨(ι₁.compLpL p μ).comp A + (ι₂.compLpL p μ).comp B + (ι₃.compLpL p μ).comp C,
    fun w => ?_⟩
  have h := Lp.coeFn_add (ι₁.compLpL p μ (A w) + ι₂.compLpL p μ (B w)) (ι₃.compLpL p μ (C w))
  have h' := Lp.coeFn_add (ι₁.compLpL p μ (A w)) (ι₂.compLpL p μ (B w))
  filter_upwards [h, h', ι₁.coeFn_compLpL (A w), ι₂.coeFn_compLpL (B w), ι₃.coeFn_compLpL (C w)]
    with x hx hx' a₁ a₂ a₃
  refine hx.trans ?_
  rw [Pi.add_apply, hx', Pi.add_apply, a₁, a₂, a₃]
  simp [ι₁, ι₂, ι₃]

/-- A smooth map of compact support with edge values in the subspaces gives a section. -/
theorem exists_section_of_compactSupport {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F₀ F₁ : ℝ → Submodule ℝ (Fin n → ℂ)} {u : ℝ × ℝ → Fin n → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hb : ∀ t : ℝ, u (0, t) ∈ F₀ t ∧ u (1, t) ∈ F₁ t) :
    ∃ ξ : stripBoundarySpace F₀ F₁ p,
      CR.jet ξ =ᵐ[volume.restrict strip]
        fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1)) := by
  have he : Continuous fun x : ℝ × ℝ => Real.exp |x.2| :=
    Real.continuous_exp.comp continuous_snd.abs
  set F : ℝ × ℝ → ℝ := fun x => Real.exp |x.2| * (‖u x‖ + ‖fderiv ℝ u x‖)
  have hF : Continuous F :=
    he.mul (hu.continuous.norm.add (hu.continuous_fderiv one_ne_zero).norm)
  have hFc : HasCompactSupport F := (hc.norm.add (hc.fderiv ℝ).norm).mul_left
  obtain ⟨A, hA⟩ := hF.bounded_above_of_compact_support hFc
  have key : ∀ (w : ℝ) (x : ℝ × ℝ), Real.exp |x.2| * w ≤ ‖F x‖ →
      w ≤ A * Real.exp (-1 * |x.2|) := fun w x h => by
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h.trans (hA x)
  refine exists_section_of_decay hu one_pos (C := A)
    (fun x _ => ⟨key _ x ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (Real.exp_pos _).le).trans (Real.le_norm_self _)),
      key _ x ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (Real.exp_pos _).le).trans (Real.le_norm_self _))⟩) hb

namespace BranchPull

variable {d e : ℕ} (σ : BranchPull d e)

/-- The source, in pairs, lies in the interior of the strip. -/
theorem mem_interior {x : ℝ × ℝ} (hx : equivRealProdCLM.symm x ∈ σ.source) : x ∈ interior strip :=
  mem_interior_strip_iff.2 (σ.source_subset hx)

/-- The values of the map, in pairs, lie in the strip. -/
theorem holoMap_mem {x : ℝ × ℝ} (hx : equivRealProdCLM.symm x ∈ σ.source) :
    holoMap σ.map x ∈ strip :=
  ⟨by simpa [holoMap] using σ.mapsTo _ hx, trivial⟩

/-- The map in pairs is smooth at the points of the source. -/
theorem contDiffAt_holoMap {x : ℝ × ℝ} (hx : equivRealProdCLM.symm x ∈ σ.source) :
    ContDiffAt ℝ ∞ (holoMap σ.map) x :=
  Complex.equivRealProdCLM.contDiff.contDiffAt.comp x
    (((σ.differentiableOn.analyticAt (σ.isOpen_source.mem_nhds hx)).contDiffAt.restrict_scalars
      ℝ).comp x Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

/-- The derivative of the map in pairs. -/
theorem hasFDerivAt_map {x : ℝ × ℝ} (hx : equivRealProdCLM.symm x ∈ σ.source) :
    HasFDerivAt (holoMap σ.map) (planeMul (deriv σ.map (equivRealProdCLM.symm x))) x :=
  hasFDerivAt_holoMap
    ((σ.differentiableOn.differentiableAt (σ.isOpen_source.mem_nhds hx)).hasDerivAt)

/-- The derivative is continuous in the coordinates. -/
theorem continuousOn_deriv :
    ContinuousOn (fun x : ℝ × ℝ => deriv σ.map (equivRealProdCLM.symm x))
      {x | equivRealProdCLM.symm x ∈ σ.source} :=
  (σ.differentiableOn.deriv σ.isOpen_source).continuousOn.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hx => hx

/-- The derivative is bounded on the support. -/
theorem exists_norm_deriv_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport σ.mult, ‖deriv σ.map (equivRealProdCLM.symm x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := σ.compact.exists_bound_of_continuousOn
    (σ.continuousOn_deriv.mono fun x hx => σ.support_subset x hx)
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

/-- **The weighted pull.**  A field on the source, vanishing off the support and bounded by the
derivative of the map, gives a bounded operator on `L^p`, `2 ≤ p`. -/
theorem exists_weightedPull {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ⊤) {M : ℝ × ℝ → F →L[ℝ] G}
    (hM : ContinuousOn M {x | equivRealProdCLM.symm x ∈ σ.source})
    (hM0 : ∀ x ∉ tsupport σ.mult, M x = 0) {C : ℝ}
    (hC : ∀ x ∈ tsupport σ.mult, ‖M x‖ ≤ C * ‖deriv σ.map (equivRealProdCLM.symm x)‖) :
    ∃ T : Lp F p (volume.restrict strip) →L[ℝ] Lp G p (volume.restrict strip),
      ∀ η, T η =ᵐ[volume.restrict strip] fun x => M x (η (holoMap σ.map x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hp2 : (2 : ℝ) ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp' hp
  obtain ⟨B, hB0, hB⟩ := σ.exists_norm_deriv_le
  have hK : IsClosed (tsupport σ.mult) := isClosed_tsupport _
  have key : ∀ l, ∃ T : Lp F p (volume.restrict strip) →L[ℝ] Lp G p (volume.restrict strip),
      ∀ η, T η =ᵐ[volume.restrict strip] (σ.piece l ∩ tsupport σ.mult).indicator
        fun x => M x (η (holoMap σ.map x)) := fun l => by
    refine exists_substitution_of_pow_le_det
      (τ' := fun x => planeMul (deriv σ.map (equivRealProdCLM.symm x))) hp'
      ((σ.measurable l).inter hK.measurableSet)
      (fun x hx => interior_subset (σ.mem_interior (σ.piece_subset l x hx.1).1))
      (fun x hx => (σ.hasFDerivAt_map (σ.piece_subset l x hx.1).1).hasFDerivWithinAt)
      ((σ.injOn l).mono inter_subset_left)
      (fun x hx => σ.holoMap_mem (σ.piece_subset l x hx.1).1)
      (fun x hx => by rw [det_planeMul]; exact pow_ne_zero _ (norm_ne_zero_iff.2
        (σ.piece_subset l x hx.1).2))
      ((hM.mono fun x hx => (σ.piece_subset l x hx.1).1).aestronglyMeasurable
        ((σ.measurable l).inter hK.measurableSet))
      (C := max C 0 ^ p.toReal * B ^ (p.toReal - 2)) fun x hx => ?_
    set c := ‖deriv σ.map (equivRealProdCLM.symm x)‖ with hcdef
    have hc : 0 < c := norm_pos_iff.2 (σ.piece_subset l x hx.1).2
    rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← hcdef]
    calc ‖M x‖ ^ p.toReal ≤ (max C 0 * c) ^ p.toReal := by
          refine Real.rpow_le_rpow (norm_nonneg _) ((hC x hx.2).trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le
      _ = max C 0 ^ p.toReal * (c ^ (p.toReal - 2) * c ^ 2) := by
          rw [Real.mul_rpow (le_max_right _ _) hc.le, ← Real.rpow_natCast c 2,
            ← Real.rpow_add hc]
          norm_num
      _ ≤ max C 0 ^ p.toReal * (B ^ (p.toReal - 2) * c ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            (Real.rpow_nonneg (le_max_right _ _) _)
          exact Real.rpow_le_rpow hc.le (hB x hx.2) (by linarith)
      _ = _ := by ring
  choose T hT using key
  refine ⟨∑ l, T l, fun η => ?_⟩
  have hsum : (∑ l, T l) η =ᵐ[volume.restrict strip] fun x => ∑ l, (T l η : ℝ × ℝ → G) x := by
    rw [sum_apply]
    refine (Lp.coeFn_finsetSum Finset.univ fun l => T l η).trans (.of_forall fun x => ?_)
    simp
  filter_upwards [hsum, ae_all_iff.2 fun l => hT l η, ae_restrict_of_ae σ.cover]
    with x hx hl hcov
  rw [hx, Finset.sum_congr rfl fun l _ => hl l]
  by_cases hxK : x ∈ tsupport σ.mult
  · obtain ⟨l, hxl⟩ := hcov hxK
    rw [Finset.sum_eq_single l (fun j _ hj => indicator_of_notMem
      (fun h => disjoint_left.1 (σ.disjoint hj) h.1 hxl) _) (by simp),
      indicator_of_mem (show x ∈ σ.piece l ∩ tsupport σ.mult from ⟨hxl, hxK⟩)]
  · rw [hM0 x hxK, Finset.sum_eq_zero fun l _ => indicator_of_notMem (fun h => hxK h.2) _]
    rfl

/-- The values at the images, under the field, form a bounded map of sections to `L^p`. -/
theorem exists_valuePull {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] G} (hM : Continuous M)
    (hM0 : ∀ x ∉ tsupport σ.mult, M x = 0) :
    ∃ T : TR.StripSections d p →L[ℝ] Lp G p (volume.restrict strip), ∀ ξ,
      T ξ =ᵐ[volume.restrict strip] fun x => M x (CR.rep ξ (holoMap σ.map x)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := TR.exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  obtain ⟨B, hB⟩ := σ.compact.exists_bound_of_continuousOn hM.continuousOn
  set K := tsupport σ.mult
  have hcont : ∀ ξ : TR.StripSections d p,
      ContinuousOn (fun x => M x (CR.rep ξ (holoMap σ.map x))) K := fun ξ =>
    hM.continuousOn.clm_apply ((CR.continuousOn_rep ξ).comp
      (fun x hx => (σ.contDiffAt_holoMap (σ.support_subset x hx)).continuousAt.continuousWithinAt)
      fun x hx => σ.holoMap_mem (σ.support_subset x hx))
  have hind : ∀ ξ : TR.StripSections d p, (fun x => M x (CR.rep ξ (holoMap σ.map x))) =
      K.indicator fun x => M x (CR.rep ξ (holoMap σ.map x)) := fun ξ => by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hM0 x hx]
      rfl
  have hmeas : volume.restrict strip K ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt σ.compact.measure_lt_top).ne
  refine exists_continuousLinearMap_toLp (μ := volume.restrict strip) (p := p)
    (fun ξ : TR.StripSections d p => fun x => M x (CR.rep ξ (holoMap σ.map x)))
    (fun ξ η => .of_forall fun x => by simp [map_add])
    (fun r ξ => .of_forall fun x => by simp [map_smul])
    (C := max B 0 * C₀ * ((volume.restrict strip) K).toReal ^ (1 / p.toReal))
    (by positivity) (fun ξ => ?_) fun ξ => ?_
  · rw [hind ξ]
    exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport _).measurableSet).2
      ((hcont ξ).aestronglyMeasurable (isClosed_tsupport _).measurableSet |>.mono_measure
        (Measure.restrict_mono_measure Measure.restrict_le_self _))
  · have hle : ∀ x, ‖M x (CR.rep ξ (holoMap σ.map x))‖ ≤
        ‖K.indicator (fun _ => max B 0 * C₀ * ‖ξ‖) x‖ := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact ((M x).le_opNorm _).trans (mul_le_mul ((hB x hx).trans (le_max_left _ _))
          (hbd ξ _ (σ.holoMap_mem (σ.support_subset x hx))) (norm_nonneg _) (le_max_right _ _))
      · simp [hM0 x hx]
    refine (eLpNorm_mono hle).trans ((eLpNorm_indicator_const_le _ _).trans (le_of_eq ?_))
    rw [Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_toReal hmeas,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring_nf

/-- The pulled map of a smooth map is smooth. -/
theorem contDiff_pulled {a : ℝ × ℝ → Fin d → ℂ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x => σ.mult x (a (holoMap σ.map x)) := contDiff_iff_contDiffAt.2 fun x => by
  by_cases hx : equivRealProdCLM.symm x ∈ σ.source
  · exact σ.smooth.contDiffAt.clm_apply (ha.contDiffAt.comp x (σ.contDiffAt_holoMap hx))
  · refine (contDiffAt_const (c := (0 : Fin e → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport σ.mult).isOpen_compl.mem_nhds
      fun h => hx (σ.support_subset x h)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    rfl

/-- The derivative of the pulled map of a smooth map. -/
theorem fderiv_pulled {a : ℝ × ℝ → Fin d → ℂ} (ha : ContDiff ℝ ∞ a) (x v : ℝ × ℝ) :
    fderiv ℝ (fun x => σ.mult x (a (holoMap σ.map x))) x v =
      σ.mult x ((equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).re •
            fderiv ℝ a (holoMap σ.map x) (1, 0) +
          (equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).im •
            fderiv ℝ a (holoMap σ.map x) (0, 1)) +
        fderiv ℝ σ.mult x v (a (holoMap σ.map x)) := by
  by_cases hx : x ∈ tsupport σ.mult
  · have h1 := ((ha.differentiable (by simp) _).hasFDerivAt.comp x
      (σ.hasFDerivAt_map (σ.support_subset x hx)))
    have h2 := ((σ.smooth.differentiable (by simp) x).hasFDerivAt).clm_apply h1
    rw [show (fun x => σ.mult x (a (holoMap σ.map x))) = fun x => σ.mult x ((a ∘ holoMap σ.map) x)
      from rfl, h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Function.comp_apply]
    congr 2
    rw [show planeMul (deriv σ.map (equivRealProdCLM.symm x)) v =
        (equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).re • ((1 : ℝ), (0 : ℝ))
        + (equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).im •
          ((0 : ℝ), (1 : ℝ)) by
      simp [planeMul, mul_comm], map_add, map_smul, map_smul]
  · have h0 : (fun x => σ.mult x (a (holoMap σ.map x))) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport σ.mult).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy]
      rfl
    rw [h0.fderiv_eq, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
    simp

/-- The substitution preserves almost everywhere equality on the support. -/
theorem ae_comp_eq {G : Type*} {f g : ℝ × ℝ → G} (h : f =ᵐ[volume.restrict strip] g) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      x ∈ tsupport σ.mult → f (holoMap σ.map x) = g (holoMap σ.map x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have key : ∀ l, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ σ.piece l →
      f (holoMap σ.map x) = g (holoMap σ.map x) := fun l =>
    (ae_restrict_iff' (σ.measurable l)).1 (ae_eq_comp_of_det_ne_zero (μ := volume)
      (τ' := fun x => planeMul (deriv σ.map (equivRealProdCLM.symm x))) (σ.measurable l)
      (fun x hx => (σ.hasFDerivAt_map (σ.piece_subset l x hx).1).hasFDerivWithinAt) (σ.injOn l)
      (fun x hx => σ.holoMap_mem (σ.piece_subset l x hx).1)
      (fun x hx => by rw [det_planeMul]; exact pow_ne_zero _ (norm_ne_zero_iff.2
        (σ.piece_subset l x hx).2)) h)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 key), ae_restrict_of_ae σ.cover] with x hx hc hK
  obtain ⟨l, hl⟩ := hc hK
  exact hx l hl

/-- The action on jets `(value, derivatives)` in one direction. -/
def derivField (v x : ℝ × ℝ) : TR.Jet d →L[ℝ] (Fin e → ℂ) :=
  (σ.mult x).comp ((equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).re •
      (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) +
    (equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x)).im •
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))

/-- The jet that a section is pulled to. -/
def pulledJet {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : TR.StripSections d p) (x : ℝ × ℝ) : TR.Jet e :=
  (σ.mult x (CR.rep ξ (holoMap σ.map x)),
    σ.derivField (1, 0) x (CR.jet ξ (holoMap σ.map x)) +
      fderiv ℝ σ.mult x (1, 0) (CR.rep ξ (holoMap σ.map x)),
    σ.derivField (0, 1) x (CR.jet ξ (holoMap σ.map x)) +
      fderiv ℝ σ.mult x (0, 1) (CR.rep ξ (holoMap σ.map x)))

/-- The derivative part of the pull, as an operator on `L^p`. -/
theorem exists_derivPull {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (v : ℝ × ℝ) :
    ∃ T : Lp (TR.Jet d) p (volume.restrict strip) →L[ℝ] Lp (Fin e → ℂ) p (volume.restrict strip),
      ∀ η, T η =ᵐ[volume.restrict strip] fun x => σ.derivField v x (η (holoMap σ.map x)) := by
  obtain ⟨Bm, hBm⟩ := σ.compact.exists_bound_of_continuousOn σ.smooth.continuous.continuousOn
  refine σ.exists_weightedPull hp.le hp' ?_
    (fun x hx => ContinuousLinearMap.ext fun j => by
      simp [derivField, image_eq_zero_of_notMem_tsupport hx])
    (C := Bm * (2 * ‖equivRealProdCLM.symm v‖)) fun x hx => ?_
  · have hc := continuousOn_const (c := equivRealProdCLM.symm v) |>.mul σ.continuousOn_deriv
    exact σ.smooth.continuous.continuousOn.clm_comp
      (((Complex.continuous_re.comp_continuousOn hc).smul continuousOn_const).add
        ((Complex.continuous_im.comp_continuousOn hc).smul continuousOn_const))
  · have hBm0 : 0 ≤ Bm := (norm_nonneg _).trans (hBm x hx)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
    set c := equivRealProdCLM.symm v * deriv σ.map (equivRealProdCLM.symm x) with hcdef
    have ha : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
    have hb : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
    calc ‖σ.derivField v x j‖ = ‖σ.mult x (c.re • j.2.1 + c.im • j.2.2)‖ := rfl
      _ ≤ Bm * (‖c‖ * ‖j‖ + ‖c‖ * ‖j‖) := by
        refine ((σ.mult x).le_opNorm _).trans (mul_le_mul (hBm x hx) ?_ (norm_nonneg _) hBm0)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul (Complex.abs_re_le_norm c) ha (norm_nonneg _) (norm_nonneg _)
        · exact mul_le_mul (Complex.abs_im_le_norm c) hb (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [hcdef, norm_mul]; ring

/-- The pulled jets form a bounded operator from sections to `L^p`. -/
theorem exists_jetPull {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ T : TR.StripSections d p →L[ℝ] Lp (TR.Jet e) p (volume.restrict strip),
      ∀ ξ, T ξ =ᵐ[volume.restrict strip] σ.pulledJet ξ := by
  set S := stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p
  have hdcont : ∀ v, Continuous fun x => fderiv ℝ σ.mult x v := fun v =>
    (σ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨V, hV⟩ := σ.exists_valuePull (p := p) hp hp' σ.smooth.continuous
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨W₁, hW₁⟩ := σ.exists_valuePull (p := p) hp hp' (hdcont (1, 0))
    fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  obtain ⟨W₂, hW₂⟩ := σ.exists_valuePull (p := p) hp hp' (hdcont (0, 1))
    fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  obtain ⟨D₁, hD₁⟩ := σ.exists_derivPull (p := p) hp hp' (1, 0)
  obtain ⟨D₂, hD₂⟩ := σ.exists_derivPull (p := p) hp hp' (0, 1)
  obtain ⟨T, hT⟩ := exists_jetMap V (D₁.comp S.subtypeL + W₁) (D₂.comp S.subtypeL + W₂)
  refine ⟨T, fun ξ => ?_⟩
  have h1 := (Lp.coeFn_add (D₁ (CR.jet ξ)) (W₁ ξ)).trans ((hD₁ (CR.jet ξ)).add (hW₁ ξ))
  have h2 := (Lp.coeFn_add (D₂ (CR.jet ξ)) (W₂ ξ)).trans ((hD₂ (CR.jet ξ)).add (hW₂ ξ))
  filter_upwards [hT ξ, hV ξ, h1, h2] with x hx a₁ a₂ a₃
  exact hx.trans (Prod.ext a₁ (Prod.ext a₂ a₃))

/-- A smooth section is pulled to a section. -/
theorem exists_pulled_of_smooth {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℝ × ℝ → Fin d → ℂ}
    (ha : ContDiff ℝ ∞ a) {s : TR.StripSections d p}
    (hs : CR.jet s =ᵐ[volume.restrict strip]
      fun x => (a x, fderiv ℝ a x (1, 0), fderiv ℝ a x (0, 1))) :
    ∃ t : TR.StripSections e p, CR.jet t =ᵐ[volume.restrict strip] σ.pulledJet s := by
  have hrep : EqOn (CR.rep s) a strip :=
    CR.rep_eqOn s ha.continuous.continuousOn (hs.mono fun x hx => congrArg Prod.fst hx)
  have hcs : HasCompactSupport fun x => σ.mult x (a (holoMap σ.map x)) :=
    σ.compact.mono' fun x hx => by
      by_contra h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  have hz : ∀ y : ℝ × ℝ, y.1 = 0 ∨ y.1 = 1 → σ.mult y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := σ.source_subset (σ.support_subset y h)
      rcases hy with hy | hy <;>
        simp [complexStrip, Complex.equivRealProdCLM_symm_apply, hy] at this
  obtain ⟨t, ht⟩ := exists_section_of_compactSupport ((σ.contDiff_pulled ha).of_le (by simp)) hcs
    (F₀ := fun _ => CR.realSubspace e) (F₁ := fun _ => CR.realSubspace e) (p := p) fun t =>
      ⟨by simp [hz (0, t) (.inl rfl)], by simp [hz (1, t) (.inr rfl)]⟩
  refine ⟨t, ?_⟩
  filter_upwards [ht, σ.ae_comp_eq hs] with x htx hcomp
  rw [htx, σ.fderiv_pulled ha, σ.fderiv_pulled ha, pulledJet]
  by_cases hK : x ∈ tsupport σ.mult
  · rw [hrep (σ.holoMap_mem (σ.support_subset x hK)), hcomp hK]
    rfl
  · simp [derivField, image_eq_zero_of_notMem_tsupport hK, fderiv_of_notMem_tsupport ℝ hK]

/-- **The pull of sections.**  The field applied to the composite with the map is a bounded
operator on sections; it is real on the edges as it vanishes there. -/
theorem exists_sectionPull {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ P : TR.StripSections d p →L[ℝ] TR.StripSections e p,
      (∀ ξ, ∀ x ∈ strip, CR.rep (P ξ) x = σ.mult x (CR.rep ξ (holoMap σ.map x))) ∧
      ∀ ξ, CR.jet (P ξ) =ᵐ[volume.restrict strip] σ.pulledJet ξ := by
  obtain ⟨T, hT⟩ := σ.exists_jetPull (p := p) hp hp'
  set S : Submodule ℝ (Lp (TR.Jet e) p (volume.restrict strip)) :=
    stripBoundarySpace (fun _ => CR.realSubspace e) (fun _ => CR.realSubspace e) p
  have hclosed : IsClosed (S : Set (Lp (TR.Jet e) p (volume.restrict strip))) :=
    FloerAnalysis.isClosed_stripBoundarySpace hp hp'
      (fun _ => Submodule.closed_of_finiteDimensional _)
      fun _ => Submodule.closed_of_finiteDimensional _
  have hmem : ∀ ξ, T ξ ∈ S := fun ξ => by
    obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ξ
    choose s hs using fun n => exists_section_of_compactSupport
      ((ha n).1.of_le (by simp)) (ha n).2.1
      (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
      fun t => ⟨fun k => ((ha n).2.2 t k).1, fun k => ((ha n).2.2 t k).2⟩
    have hs' : Tendsto s atTop (𝓝 ξ) := by
      rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact hlim.congr fun n => eLpNorm_congr_ae ((hs n).symm.sub (EventuallyEq.refl _ _))
    refine hclosed.mem_of_tendsto ((T.continuous.tendsto ξ).comp hs') (.of_forall fun n => ?_)
    obtain ⟨t, ht⟩ := σ.exists_pulled_of_smooth (p := p) (ha n).1 (hs n)
    show T (s n) ∈ S
    rw [show T (s n) = CR.jet t from Lp.ext ((hT (s n)).trans ht.symm)]
    exact t.2
  let P : TR.StripSections d p →L[ℝ] TR.StripSections e p := T.codRestrict S hmem
  have hP : ∀ ξ, CR.jet (P ξ) =ᵐ[volume.restrict strip] σ.pulledJet ξ := fun ξ => hT ξ
  refine ⟨P, fun ξ x hx => ?_, hP⟩
  refine CR.rep_eqOn (u := fun x => σ.mult x (CR.rep ξ (holoMap σ.map x))) (P ξ) ?_
    ((hP ξ).mono fun y hy => ?_) hx
  · intro y _
    by_cases hy : equivRealProdCLM.symm y ∈ σ.source
    · have h1 : ContinuousWithinAt (fun y => CR.rep ξ (holoMap σ.map y))
          (strip ∩ {y | equivRealProdCLM.symm y ∈ σ.source}) y :=
        ((CR.continuousOn_rep ξ) _ (σ.holoMap_mem hy)).comp
          (σ.contDiffAt_holoMap hy).continuousAt.continuousWithinAt fun z hz => σ.holoMap_mem hz.2
      exact (σ.smooth.continuous.continuousWithinAt.clm_apply h1).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((σ.isOpen_source.preimage
          Complex.equivRealProdCLM.symm.continuous).mem_nhds hy))
    · refine ((continuousAt_const (y := (0 : Fin e → ℂ))).congr ?_).continuousWithinAt
      filter_upwards [(isClosed_tsupport σ.mult).isOpen_compl.mem_nhds
        fun h => hy (σ.support_subset y h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  · exact (congrArg Prod.fst hy : _)

end BranchPull

end BorderedFloer.Strips.Index
