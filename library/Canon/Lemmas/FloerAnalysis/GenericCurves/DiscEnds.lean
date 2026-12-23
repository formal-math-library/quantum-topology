/-
The points of a regular disc at its ends.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscRep
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.TR.GaugeLimits

/-!
# The ends of a regular disc

At each end a regular disc tends to a constant disc. The points of its tuples come to rest there,
and their velocities in a frame that has a limit tend to those of the constant disc.

## Main results

* `FloerAnalysis.GenericCurves.RegularDisc.tendsto_stripForm`: the limits of the tuples.
* `FloerAnalysis.GenericCurves.RegularDisc.tendsto_fderiv_coordinate`: the points come to rest.
* `FloerAnalysis.GenericCurves.RegularDisc.tendsto_pointVelocity`: the velocities in a frame.
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer Metric Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

section Strip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {a : ℝ → F} {ς : ℤˣ}
  {l : Filter ℂ} (hl : ∀ᶠ ζ in l, ζ ∈ verticalStrip 0 1)
  (hl' : Tendsto (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) l atTop)
include hl hl'

/-- The derivatives of functions that converge at an end of the strip. -/
private theorem tendsto_iteratedFDerivWithin (h : ConvergesAtEnd f a ς) (n : ℕ) :
    Tendsto (fun ζ => ‖iteratedFDerivWithin ℝ n (fun q => f q - a q.1) strip (ζ.re, ζ.im)‖) l
      (𝓝 0) := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  have h1 (ζ : ℂ) : ((ς : ℤ) : ℝ) * ζ.im ≤ |ζ.im| := by
    rcases Int.units_eq_one_or ς with rfl | rfl
    · simpa using le_abs_self ζ.im
    · simpa using neg_le_abs ζ.im
  have h2 : Tendsto (fun ζ : ℂ => C * Real.exp (-δ * |ζ.im|)) l (𝓝 0) := by
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_mono h1 hl').const_mul_atTop hδ)).const_mul C
    simpa [Function.comp_def] using h3
  refine squeeze_zero' (.of_forall fun ζ => norm_nonneg _) ?_ h2
  filter_upwards [hl, hl'.eventually_ge_atTop R] with ζ h3 h4
  exact hC (ζ.re, ζ.im) ⟨⟨h3.1.le, h3.2.le⟩, mem_univ _⟩ h4

/-- The values of a function that converges at an end of the strip. -/
private theorem tendsto_value (h : ConvergesAtEnd f a ς) {s : ℝ} (ha : ContinuousAt a s)
    (hs : Tendsto re l (𝓝 s)) : Tendsto (fun ζ => f (ζ.re, ζ.im)) l (𝓝 (a s)) := by
  have h1 := tendsto_iteratedFDerivWithin hl hl' h 0
  simp only [norm_iteratedFDerivWithin_zero] at h1
  simpa using (tendsto_zero_iff_norm_tendsto_zero.2 h1).add (ha.tendsto.comp hs)

/-- The derivative of a function that comes to rest at an end of the strip. -/
private theorem tendsto_fderiv_one {a : F} (h : ConvergesAtEnd f (fun _ => a) ς) :
    Tendsto (fun ζ : ℂ => fderiv ℝ (fun ζ : ℂ => f (ζ.re, ζ.im)) ζ 1) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_iteratedFDerivWithin hl hl' h 1)
  filter_upwards [hl] with ζ hζ
  have h1 : strip ∈ 𝓝 (ζ.re, ζ.im) := prod_mem_nhds (Icc_mem_nhds hζ.1 hζ.2) univ_mem
  have h2 : fderiv ℝ (fun ζ : ℂ => f (ζ.re, ζ.im)) ζ 1 = fderiv ℝ f (ζ.re, ζ.im) (1, 0) := by
    refine (DFunLike.congr_fun (equivRealProdCLM.comp_right_fderiv (f := f) (x := ζ)) 1).trans ?_
    simp [equivRealProdCLM_apply]
  rw [h2, norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds h1),
    fderivWithin_of_mem_nhds h1, fderiv_sub_const]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  simp

end Strip

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : Fin g → Circle → S} {s : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {n : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

/-- The coordinate of a point is a smooth function in the charts of the tuples. -/
private theorem contDiffAt_coordinate_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {z : SymmetricProductSpace S g} (hz : z ∈ onePoint φ c r g) :
    ContDiffAt ℝ ∞ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
      (extChartAt 𝓘(ℝ, Fin g → ℂ) z z) := by
  have h1 := (contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) ∞ (coordinate φ c r) z :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have h3 : ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) ∞
      (extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin g → ℂ) z z) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt (extChartAt_target_mem_nhds z)
  exact (ContMDiffAt.comp _ (by rwa [extChartAt_to_inv]) h3).contDiffAt

/-- The velocity of a point is that of the tuple, in a chart of the tuples. -/
private theorem pointVelocity_eq_comp {Tα Tβ : Set (SymmetricProductSpace S g)}
    {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : EndomorphismPath 𝓘(ℝ, Fin g → ℂ) (SymmetricProductSpace S g)} {ξ : ℝ × ℝ → Fin g → ℂ}
    {q : ℝ × ℝ} (hq : (q, ξ q) ∈ V) {z : SymmetricProductSpace S g}
    (hz : Φ (q, ξ q) ∈ (extChartAt 𝓘(ℝ, Fin g → ℂ) z).source) (hK : DifferentiableAt ℝ
      (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z (Φ (q, ξ q)))) :
    pointVelocity Φ φ c r (q, ξ q) =
      (fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z (Φ (q, ξ q)))).comp
          ((Transverse.chartRep Φ J ξ).frameInChart z q) := by
  rw [extChartAt_source] at hz
  obtain ⟨hU, hg⟩ := Transverse.contDiffOn_chart_comp h z
  have h1 : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, Fin g → ℂ) z ∘ Φ) (q, ξ q) :=
    (hg.contDiffAt (hU.mem_nhds ⟨hq, hz⟩)).differentiableAt (by simp)
  rw [Transverse.frameInChart_chartRep h hq hz]
  refine HasFDerivAt.fderiv ((hK.hasFDerivAt.comp (ξ q) (h1.hasFDerivAt.comp (ξ q)
    (hasFDerivAt_prodMk_right q (ξ q)))).congr_of_eventuallyEq ?_)
  have h2 : ContinuousAt (fun v : Fin g → ℂ => (q, v)) (ξ q) := by fun_prop
  filter_upwards [h2.eventually (hU.mem_nhds ⟨hq, hz⟩)] with v hv
  exact congrArg (coordinate φ c r) (((extChartAt 𝓘(ℝ, Fin g → ℂ) z).left_inv
    (by simpa using hv.2)).symm)

namespace RegularDisc

variable (D : RegularDisc p a b s x y u n) {ς : ℤˣ} {z : SymmetricProductSpace S g}
  (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x)
include D hz

/-- The disc in a chart at one of its limits. -/
private theorem exists_convergesAtEnd : ∃ T : ℝ,
    (∀ q ∈ strip, T ≤ ((ς : ℤ) : ℝ) * q.2 →
      stripForm u q ∈ (extChartAt 𝓘(ℝ, Fin g → ℂ) z).source) ∧
    ConvergesAtEnd (fun q => extChartAt 𝓘(ℝ, Fin g → ℂ) z (stripForm u q))
      (fun _ => extChartAt 𝓘(ℝ, Fin g → ℂ) z z) ς := by
  obtain ⟨-, -, -, -, ⟨T, hT⟩, h, -⟩ : (Transverse.chartRep D.chart (complexStructurePath _)
      (CR.rep D.curve)).HasEnd z ς := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hz
    · exact D.isOver_chartRep.2.2.2.2.2.2
    · exact D.isOver_chartRep.2.2.2.2.2.1
  refine ⟨T, fun q hq hqT => D.isSectionOf.2 q hq ▸ hT q hq hqT, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun q hq hqR => ?_⟩
  rw [iteratedFDerivWithin_congr (fun q hq => congrArg (fun a => extChartAt 𝓘(ℝ, Fin g → ℂ) z a -
    extChartAt 𝓘(ℝ, Fin g → ℂ) z z) (D.isSectionOf.2 q hq)) hq]
  exact hC q hq hqR

variable {l : Filter ℂ} (hl : ∀ᶠ ζ in l, ζ ∈ verticalStrip 0 1)
  (hl' : Tendsto (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) l atTop)
include hl hl'

/-- The tuples near an end are in a chart at the limit. -/
private theorem tendsto_extChartAt : (∀ᶠ ζ : ℂ in l, ∀ᶠ ζ' : ℂ in 𝓝 ζ,
      stripForm u (ζ'.re, ζ'.im) ∈ (extChartAt 𝓘(ℝ, Fin g → ℂ) z).source) ∧
    Tendsto (fun ζ : ℂ => extChartAt 𝓘(ℝ, Fin g → ℂ) z (stripForm u (ζ.re, ζ.im))) l
      (𝓝 (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)) := by
  obtain ⟨T, hT, h⟩ := D.exists_convergesAtEnd hz
  refine ⟨?_, ?_⟩
  · filter_upwards [hl, hl'.eventually_gt_atTop T] with ζ h1 h2
    have h3 : Continuous fun ζ : ℂ => ((ς : ℤ) : ℝ) * ζ.im := by fun_prop
    filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds h1,
      (isOpen_lt continuous_const h3).mem_nhds h2] with ζ' h4 h5
    exact hT (ζ'.re, ζ'.im) ⟨⟨h4.1.le, h4.2.le⟩, mem_univ _⟩ h5.le
  · have h1 := tendsto_iteratedFDerivWithin hl hl' h 0
    simp only [norm_iteratedFDerivWithin_zero] at h1
    exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2 h1)

/-- **The limits of the tuples.** -/
theorem tendsto_stripForm : Tendsto (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) l (𝓝 z) := by
  obtain ⟨h1, h2⟩ := D.tendsto_extChartAt hz hl hl'
  have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin g → ℂ)) z).tendsto.comp h2
  rw [extChartAt_to_inv] at h3
  exact h3.congr' (h1.mono fun ζ h => (extChartAt 𝓘(ℝ, Fin g → ℂ) z).left_inv h.self_of_nhds)

variable (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
  (hzφ : z ∈ onePoint φ c r g)
include hφ hc hzφ

/-- **The points of the tuples come to rest.** -/
theorem tendsto_fderiv_coordinate :
    let v (ζ : ℂ) : ℂ := c + coordinate φ c r (stripForm u (ζ.re, ζ.im))
    (∀ᶠ ζ in l, DifferentiableAt ℝ v ζ) ∧ Tendsto v l (𝓝 (c + coordinate φ c r z)) ∧
      Tendsto (fun ζ => fderiv ℝ v ζ 1) l (𝓝 0) := by
  intro v
  obtain ⟨h1, h2⟩ := D.tendsto_extChartAt hz hl hl'
  have h3 := D.tendsto_stripForm hz hl hl'
  set e := extChartAt 𝓘(ℝ, Fin g → ℂ) z with he
  let K (x : Fin g → ℂ) : ℂ := coordinate φ c r (e.symm x)
  have hK : ContDiffAt ℝ ∞ K (e z) := contDiffAt_coordinate_symm hφ hc hzφ
  have hK' : ∀ᶠ x in 𝓝 (e z), DifferentiableAt ℝ K x :=
    ((hK.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have h4 : ∀ᶠ ζ : ℂ in l, HasFDerivAt v ((fderiv ℝ K (e (stripForm u (ζ.re, ζ.im)))).comp
      (fderiv ℝ (fun ζ : ℂ => e (stripForm u (ζ.re, ζ.im))) ζ)) ζ := by
    filter_upwards [hl, h1, h2.eventually hK'] with ζ h5 h6 h7
    have h8 : stripForm u (ζ.re, ζ.im) ∈ (chartAt (Fin g → ℂ) z).source := by
      simpa [he] using h6.self_of_nhds
    replace h8 := (contMDiffAt_extChartAt' (I := 𝓘(ℂ, Fin g → ℂ)) (n := ω) h8).comp ζ
      (contMDiffAt_stripForm D.isHolomorphicDisk h5)
    refine ((h7.hasFDerivAt.comp ζ ((h8.contDiffAt.differentiableAt
      (by simp)).restrictScalars ℝ).hasFDerivAt).const_add c).congr_of_eventuallyEq ?_
    exact h6.mono fun ζ' h => congrArg (c + coordinate φ c r ·) (e.left_inv h).symm
  refine ⟨h4.mono fun ζ h => h.differentiableAt, tendsto_const_nhds.add (((contMDiffOn_coordinate hφ
    hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hzφ)).continuousAt.tendsto.comp h3), ?_⟩
  obtain ⟨T, -, h5⟩ := D.exists_convergesAtEnd hz
  have h6 := (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp
    (((hK.fderiv_right (m := ∞) le_rfl).continuousAt.tendsto.comp h2).prodMk_nhds
      (tendsto_fderiv_one hl hl' h5))
  rw [map_zero] at h6
  exact h6.congr' (h4.mono fun ζ h => congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h.fderiv.symm)

/-- **The velocities of the points** in a frame `G` with the limit `Λ` tend to those of the constant
disc. -/
theorem tendsto_pointVelocity {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {Λ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ConvergesAtEnd (fun q => ((Transverse.chartRep D.chart (complexStructurePath _)
      (CR.rep D.curve)).frameInChart z q).comp (G q)) Λ ς) {t : ℝ} (hΛ : ContinuousAt Λ t)
    (ht : Tendsto re l (𝓝 t)) :
    Tendsto (fun ζ : ℂ => (pointVelocity D.chart φ c r
      ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))).comp (G (ζ.re, ζ.im))) l
        (𝓝 ((fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
          (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp (Λ t))) := by
  obtain ⟨h1, h2⟩ := D.tendsto_extChartAt hz hl hl'
  have hK := contDiffAt_coordinate_symm hφ hc hzφ
  refine Tendsto.congr' ?_ (Gauge.tendsto_clm_comp ((hK.fderiv_right (m := ∞)
    le_rfl).continuousAt.tendsto.comp h2) (tendsto_value hl hl' hG hΛ ht))
  filter_upwards [hl, h1, h2.eventually ((hK.of_le (m := 1) (by simp)).eventually (by simp))] with
    ζ h3 h4 h5
  have h6 : (ζ.re, ζ.im) ∈ strip := ⟨⟨h3.1.le, h3.2.le⟩, mem_univ _⟩
  obtain ⟨⟨ρ, h7, h8⟩, h9⟩ := D.isSectionOf
  have h10 := h4.self_of_nhds
  rw [h9 _ h6] at h5 h10
  rw [Function.comp_apply, h9 _ h6]
  rw [pointVelocity_eq_comp D.isDiscChart (Transverse.mk_mem_source D.isDiscChart h6
    ((h8 _).trans_lt h7)) h10 (h5.differentiableAt (by simp))]
  rfl

end RegularDisc

end FloerAnalysis.GenericCurves
