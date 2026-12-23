import Canon.FloerAnalysis.SobolevStrip
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Basic properties of weak partial derivatives and of the Sobolev space of order one

Weak partial derivatives of `L^p` maps pass to limits, are unique, restrict to smaller domains,
commute with continuous linear maps and extend the classical ones; so the Sobolev space is a
closed subspace of `L^p`, hence complete.
-/

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Filter

namespace FloerAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U U' : Set (ℝ × ℝ)} {v : ℝ × ℝ} {p : ℝ≥0∞}

/-- A continuous weight of compact support times an `L^p` map is integrable. -/
theorem integrableOn_smul_of_memLp [Fact (1 ≤ p)] {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) {f : ℝ × ℝ → V} (hf : MemLp f p (volume.restrict U)) :
    IntegrableOn (fun x => w x • f x) U :=
  memLp_one_iff_integrable.1
    (hf.smul (r := 1) ((hw.memLp_of_hasCompactSupport hc) : MemLp w p.conjExponent _))

/-- Pairing with a continuous weight of compact support is continuous for `L^p` convergence. -/
theorem tendsto_setIntegral_smul_of_tendsto_eLpNorm [Fact (1 ≤ p)] {w : ℝ × ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) {ι : Type*} {l : Filter ι}
    {f : ι → ℝ × ℝ → V} {g : ℝ × ℝ → V} (hf : ∀ i, MemLp (f i) p (volume.restrict U))
    (hg : MemLp g p (volume.restrict U))
    (h : Tendsto (fun i => eLpNorm (f i - g) p (volume.restrict U)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in U, w x • f i x) l (𝓝 (∫ x in U, w x • g x)) := by
  have hm : MemLp w p.conjExponent (volume.restrict U) := hw.memLp_of_hasCompactSupport hc
  refine tendsto_integral_of_L1' _ (integrableOn_smul_of_memLp hw hc hg).aestronglyMeasurable
    (Eventually.of_forall fun i => integrableOn_smul_of_memLp hw hc (hf i)) ?_
  have hb : ∀ i, eLpNorm ((fun x => w x • f i x) - fun x => w x • g x) 1 (volume.restrict U) ≤
      eLpNorm w p.conjExponent (volume.restrict U) * eLpNorm (f i - g) p (volume.restrict U) :=
    fun i => by
      refine le_of_eq_of_le (congrArg (eLpNorm · 1 _) ?_)
        (eLpNorm_smul_le_mul_eLpNorm ((hf i).sub hg).1 hm.1)
      ext x
      simp [smul_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun i => zero_le) hb
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hm.eLpNorm_ne_top)

variable [CompleteSpace V] [CompleteSpace W]

/-- For `L^p` maps the integration by parts identity alone makes a weak derivative. -/
theorem hasWeakPartial_of_memLp [Fact (1 ≤ p)] {f g : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict U)) (hg : MemLp g p (volume.restrict U))
    (h : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior U →
      ∫ x in U, w x • g x = -∫ x in U, fderiv ℝ w x v • f x) :
    HasWeakPartial U v f g := fun w hw hc hs =>
  ⟨integrableOn_smul_of_memLp hw.continuous hc hg,
    integrableOn_smul_of_memLp ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply (𝕜 := ℝ) v) hf,
    h w hw hc hs⟩

/-- Weak derivatives pass to limits in `L^p`. -/
theorem HasWeakPartial.of_tendsto [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → ℝ × ℝ → V} {f' g' : ℝ × ℝ → V} (h : ∀ i, HasWeakPartial U v (f i) (g i))
    (hf : ∀ i, MemLp (f i) p (volume.restrict U)) (hg : ∀ i, MemLp (g i) p (volume.restrict U))
    (hf' : MemLp f' p (volume.restrict U)) (hg' : MemLp g' p (volume.restrict U))
    (hlf : Tendsto (fun i => eLpNorm (f i - f') p (volume.restrict U)) l (𝓝 0))
    (hlg : Tendsto (fun i => eLpNorm (g i - g') p (volume.restrict U)) l (𝓝 0)) :
    HasWeakPartial U v f' g' := by
  refine hasWeakPartial_of_memLp hf' hg' fun w hw hc hs => ?_
  refine tendsto_nhds_unique
    (tendsto_setIntegral_smul_of_tendsto_eLpNorm hw.continuous hc hg hg' hlg) ?_
  exact ((tendsto_setIntegral_smul_of_tendsto_eLpNorm
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply (𝕜 := ℝ) v) hf hf' hlf).neg).congr fun i => ((h i w hw hc hs).2.2).symm

omit [CompleteSpace V] in
/-- A function supported in `U'` has the same integral over `U'` and over a larger set. -/
theorem setIntegral_eq_of_tsupport_subset {F : ℝ × ℝ → V} {A : Set (ℝ × ℝ)} (hF : tsupport F ⊆ A)
    (hA : A ⊆ U) : ∫ x in U, F x = ∫ x in A, F x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hA (hF h)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hF h)]

omit [CompleteSpace V] in
/-- The support of a product with a derivative of the weight lies in the support of the weight. -/
theorem tsupport_fderiv_apply_smul_subset (w : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V) (v : ℝ × ℝ) :
    tsupport (fun x => fderiv ℝ w x v • f x) ⊆ tsupport w :=
  (tsupport_smul_subset_left _ _).trans
    ((tsupport_fderiv_apply_subset ℝ v).trans subset_rfl)

/-- A weak derivative on a domain is one on every smaller domain. -/
theorem HasWeakPartial.mono {f g : ℝ × ℝ → V} (h : HasWeakPartial U v f g) (hU : U' ⊆ U) :
    HasWeakPartial U' v f g := by
  intro w hw hc hs
  obtain ⟨h₁, h₂, he⟩ := h w hw hc (hs.trans (interior_mono hU))
  refine ⟨h₁.mono_set hU, h₂.mono_set hU, ?_⟩
  have hs' : tsupport w ⊆ U' := hs.trans interior_subset
  rw [← setIntegral_eq_of_tsupport_subset ((tsupport_smul_subset_left w g).trans hs') hU,
    ← setIntegral_eq_of_tsupport_subset ((tsupport_fderiv_apply_smul_subset w f v).trans hs') hU]
  exact he

/-- Weak derivatives commute with continuous linear maps. -/
theorem HasWeakPartial.clm_comp {f g : ℝ × ℝ → V} (h : HasWeakPartial U v f g) (L : V →L[ℝ] W) :
    HasWeakPartial U v (fun x => L (f x)) fun x => L (g x) := by
  intro w hw hc hs
  obtain ⟨h₁, h₂, he⟩ := h w hw hc hs
  simp only [← map_smul]
  refine ⟨L.integrable_comp h₁, L.integrable_comp h₂, ?_⟩
  rw [L.integral_comp_comm h₁, L.integral_comp_comm h₂, he, map_neg]

/-- Two weak derivatives in `L^p` of one map agree almost everywhere on the interior. -/
theorem HasWeakPartial.ae_eq [Fact (1 ≤ p)] {f g g' : ℝ × ℝ → V} (h : HasWeakPartial U v f g)
    (h' : HasWeakPartial U v f g') (hg : MemLp g p (volume.restrict U))
    (hg' : MemLp g' p (volume.restrict U)) :
    g =ᵐ[volume.restrict (interior U)] g' := by
  have hli : LocallyIntegrableOn (g - g') (interior U) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((((hg.sub hg').mono_measure (Measure.restrict_mono interior_subset le_rfl))).locallyIntegrable
        Fact.out)
  have key := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun w hw hc hs => by
    obtain ⟨h₁, -, he⟩ := h w hw hc hs
    obtain ⟨h₁', -, he'⟩ := h' w hw hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (interior_subset (hs hm))]]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub h₁ h₁', he, he', sub_self]
  refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
  filter_upwards [key] with x hx hm
  exact sub_eq_zero.1 (hx hm)

/-- A map of class `C^1` on the interior has its classical derivatives as weak derivatives. -/
theorem hasWeakPartial_fderiv {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f (interior U)) :
    HasWeakPartial U v f fun x => fderiv ℝ f x v := by
  intro w hw hc hs
  have hdf : ∀ x ∈ tsupport w, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds (hs hx))
  have hcf : ∀ x ∈ tsupport w, ContinuousAt f x := fun x hx => (hdf x hx).continuousAt
  have hcd : ∀ x ∈ tsupport w, ContinuousAt (fun x => fderiv ℝ f x v) x := fun x hx =>
    (((hf.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).clm_apply continuousOn_const)
      |>.continuousAt (isOpen_interior.mem_nhds (hs hx)))
  have hint : ∀ {u : ℝ × ℝ → ℝ} {F : ℝ × ℝ → V}, Continuous u → tsupport u ⊆ tsupport w →
      (∀ x ∈ tsupport w, ContinuousAt F x) → Integrable fun x => u x • F x := fun hu hsu hF =>
    (continuous_of_tsupport fun x hx => hu.continuousAt.smul
      (hF x (hsu (tsupport_smul_subset_left _ _ hx)))).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_smul_subset_left _ _).trans hsu))
  have hdw : Continuous fun x => fderiv ℝ w x v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsw : tsupport (fun x => fderiv ℝ w x v) ⊆ tsupport w := tsupport_fderiv_apply_subset ℝ v
  have i₁ := hint hdw hsw hcf
  have i₂ := hint hw.continuous subset_rfl hcd
  have i₃ := hint hw.continuous subset_rfl hcf
  refine ⟨i₂.integrableOn, i₁.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (interior_subset (hs hm))],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport
        fun hm => hx (interior_subset (hs (hsw hm)))]]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable i₁ i₂ i₃
    (fun x _ => (hw.differentiable (by simp)).differentiableAt) hdf

/-- The Sobolev space is closed in `L^p`. -/
theorem isClosed_sobolevSpace (U : Set (ℝ × ℝ)) [Fact (1 ≤ p)] :
    IsClosed (sobolevSpace V U p : Set (Lp (V × V × V) p (volume.restrict U))) := by
  refine IsSeqClosed.isClosed fun ξ η hξ hlim => ?_
  have hlim' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' ξ η).1 hlim
  have hL : ∀ (L : V × V × V →L[ℝ] V), Tendsto (fun n =>
      eLpNorm ((fun x => L (ξ n x)) - fun x => L (η x)) p (volume.restrict U)) atTop (𝓝 0) := by
    intro L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le)
      fun n => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖L‖₊) (g := ⇑(ξ n) - ⇑η)
        (Eventually.of_forall fun x => ?_) p
    · simpa [ENNReal.smul_def] using
        ENNReal.Tendsto.const_mul hlim' (Or.inr ENNReal.coe_ne_top) (a := (‖L‖₊ : ℝ≥0∞))
    · simp only [Pi.sub_apply, ← map_sub]
      exact L.le_opNNNorm _
  have hm : ∀ (L : V × V × V →L[ℝ] V) (ζ : Lp (V × V × V) p (volume.restrict U)),
      MemLp (fun x => L (ζ x)) p (volume.restrict U) := fun L ζ => L.comp_memLp' (Lp.memLp ζ)
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  exact ⟨HasWeakPartial.of_tendsto (fun n => (hξ n).1) (fun n => hm P₀ _) (fun n => hm P₁ _)
      (hm P₀ η) (hm P₁ η) (hL P₀) (hL P₁),
    HasWeakPartial.of_tendsto (fun n => (hξ n).2) (fun n => hm P₀ _) (fun n => hm P₂ _)
      (hm P₀ η) (hm P₂ η) (hL P₀) (hL P₂)⟩

/-- The Sobolev space is complete. -/
theorem completeSpace_sobolevSpace (U : Set (ℝ × ℝ)) [Fact (1 ≤ p)] :
    CompleteSpace (sobolevSpace V U p) :=
  (isClosed_sobolevSpace U).completeSpace_coe

end FloerAnalysis
