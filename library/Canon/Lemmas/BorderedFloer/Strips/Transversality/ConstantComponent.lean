/-
The cokernel of a model over a component on which the curve is constant.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.EndDecay
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ConstantSection
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCokernel

/-!
# The cokernel along a constant component

Along a part of the source on which the surface projection is constant the derivative of the
equation on the section of a map `w` of the strip is, in every chart, the value `∂_s w + J ∂_t w`
at the coordinate of the strip carried by the frame and the derivative of that coordinate.  The
images of these maps are dense in `L^p` of the strip.  So a functional that kills the derivative
on sections kills the test maps over such a component, and no direction of perturbation is needed.

## Main definitions

* `BorderedFloer.Strips.pointStructure`: a path at a point in a chart.
* `BorderedFloer.Strips.CurveModel.componentOperator`: the factor of the values.

## Main results

* `BorderedFloer.Strips.CurveModel.ae_fderiv_component`: the derivative on these sections.
* `BorderedFloer.Strips.CurveModel.eq_zero_of_constant_part`: the functional vanishes.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A product with a factor that vanishes needs the other one to be continuous only. -/
private theorem hasDerivAt_apply_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → E →L[ℝ] F} {B : ℝ → E} {b : E}
    (hA : ContinuousAt A 0) (hB : HasDerivAt B b 0) (h0 : B 0 = 0) :
    HasDerivAt (fun τ => A τ (B τ)) (A 0 b) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hB ⊢
  refine (((continuous_fst.clm_apply continuous_snd).tendsto (A 0, b)).comp
    ((hA.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hB)).congr' ?_
  filter_upwards with τ
  simp [slope, h0]

/-- Differentiation along a family of graphs commutes with that along the graph. -/
private theorem hasDerivAt_fderiv_graph {W W' Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : W × W' → Y} {x : W} {ξ σ : W → W'} (hΦ : ContDiffAt ℝ 2 Φ (x, ξ x))
    (hξ : DifferentiableAt ℝ ξ x) (hσ : DifferentiableAt ℝ σ x) (e : W) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ Φ (x, ξ x + τ • σ x) (e, fderiv ℝ ξ x e + τ • fderiv ℝ σ x e))
      (fderiv ℝ (fun y => fderiv ℝ Φ (y, ξ y) (0, σ y)) x e) 0 := by
  have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, ξ x)) (x, ξ x) :=
    ((hΦ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := hΦ.isSymmSndFDerivAt (by simp)
  have hl : ∀ {Y' : Type _} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (c d : Y'),
      HasDerivAt (fun τ : ℝ => c + τ • d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add c
  have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ Φ (x, ξ x + τ • σ x))
      (fderiv ℝ (fderiv ℝ Φ) (x, ξ x) (0, σ x)) 0 :=
    hD.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) x).prodMk (hl (ξ x) (σ x)))
      (by simp)
  have h2 := h1.clm_apply ((hasDerivAt_const (0 : ℝ) e).prodMk
    (hl (fderiv ℝ ξ x e) (fderiv ℝ σ x e)))
  have h3 : HasFDerivAt (fun y => fderiv ℝ Φ (y, ξ y) (0, σ y)) _ x :=
    (hD.comp x ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)).clm_apply
      ((hasFDerivAt_const (0 : W) x).prodMk hσ.hasFDerivAt)
  refine h2.congr_deriv ?_
  rw [h3.fderiv]
  simp [hsymm.eq, add_comm]

/-- **The linearisation along a graph of constant value.**  If `G τ (e τ)` is the equation
`∂Φ + A τ ∂Φ` along a line of graphs through one of constant value, then at zero `G` carries the
derivative of `e` to the equation of the derivative in the fibre. -/
private theorem fderiv_linearised {W Y Q R : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {Φ : (ℝ × ℝ) × W → Y} {x : ℝ × ℝ}
    {ξ σ : ℝ × ℝ → W} (hΦ : ContDiffAt ℝ 2 Φ (x, ξ x)) (hξ : DifferentiableAt ℝ ξ x)
    (hσ : DifferentiableAt ℝ σ x) {y₀ : Y} (hU : (fun y => Φ (y, ξ y)) =ᶠ[𝓝 x] fun _ => y₀)
    {g : ℝ × ℝ → Y} (hg : (fun y => fderiv ℝ Φ (y, ξ y) (0, σ y)) =ᶠ[𝓝 x] g)
    {G : ℝ → R →L[ℝ] Y} {A : ℝ → Y →L[ℝ] Y} (hG : ContinuousAt G 0) (hA : ContinuousAt A 0)
    {Ψ : Q × (W × W × W) → R} {c : Q}
    (hΨ : DifferentiableAt ℝ Ψ (c, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))))
    (hinj : Function.Injective (G 0))
    (heq : ∀ᶠ τ in 𝓝 (0 : ℝ), G τ (Ψ (c, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)) +
        τ • (σ x, fderiv ℝ σ x (1, 0), fderiv ℝ σ x (0, 1)))) =
      fderiv ℝ Φ (x, ξ x + τ • σ x) ((1, 0), fderiv ℝ ξ x (1, 0) + τ • fderiv ℝ σ x (1, 0)) +
        A τ (fderiv ℝ Φ (x, ξ x + τ • σ x)
          ((0, 1), fderiv ℝ ξ x (0, 1) + τ • fderiv ℝ σ x (0, 1)))) :
    G 0 (fderiv ℝ Ψ (c, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))
        (0, (σ x, fderiv ℝ σ x (1, 0), fderiv ℝ σ x (0, 1)))) =
      fderiv ℝ g x (1, 0) + A 0 (fderiv ℝ g x (0, 1)) := by
  set jξ : W × W × W := (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))
  set jσ : W × W × W := (σ x, fderiv ℝ σ x (1, 0), fderiv ℝ σ x (0, 1))
  have hB : ∀ d, HasDerivAt
      (fun τ : ℝ => fderiv ℝ Φ (x, ξ x + τ • σ x) (d, fderiv ℝ ξ x d + τ • fderiv ℝ σ x d))
      (fderiv ℝ g x d) 0 ∧
      fderiv ℝ Φ (x, ξ x + (0 : ℝ) • σ x) (d, fderiv ℝ ξ x d + (0 : ℝ) • fderiv ℝ σ x d) = 0 :=
    fun d => by
    refine ⟨hg.fderiv_eq (𝕜 := ℝ) ▸ hasDerivAt_fderiv_graph hΦ hξ hσ d, ?_⟩
    have h1 := ((hΦ.differentiableAt two_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)).fderiv
    have h2 := DFunLike.congr_fun (h1.symm.trans hU.fderiv_eq) d
    simpa using h2
  have hd : HasDerivAt (fun τ : ℝ => (c, jξ + τ • jσ)) ((0 : Q), jσ) 0 := by
    refine (hasDerivAt_const (0 : ℝ) c).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const jσ).const_add jξ
  have he := hΨ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd (by simp)
  have he0 : Ψ (c, jξ + (0 : ℝ) • jσ) = 0 := by
    have h0 := heq.self_of_nhds
    rw [(hB (1, 0)).2, (hB (0, 1)).2, map_zero, add_zero] at h0
    exact hinj (h0.trans (map_zero _).symm)
  exact ((hasDerivAt_apply_of_eq_zero hG he he0).congr_of_eventuallyEq
    (heq.mono fun τ hτ => hτ.symm)).unique
    ((hB (1, 0)).1.add (hasDerivAt_apply_of_eq_zero hA (hB (0, 1)).1 (hB (0, 1)).2))

/-- The equation of a map in a coordinate of derivative `c` is that of the map under the factor of
`c`. -/
private theorem chain_planeMul {J₀ : ℂ →L[ℝ] ℂ} {d : ℝ × ℝ →L[ℝ] ℂ} {c : ℂ}
    (hsq : J₀ (J₀ (d (0, 1))) = -d (0, 1)) :
    d (planeMul c (1, 0)) + J₀ (d (planeMul c (0, 1))) =
      (c.re • ContinuousLinearMap.id ℝ ℂ - c.im • J₀) (d (1, 0) + J₀ (d (0, 1))) := by
  have hpm : ∀ z : ℝ × ℝ, d z = z.1 • d (1, 0) + z.2 • d (0, 1) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [hpm (planeMul c (1, 0)), hpm (planeMul c (0, 1))]
  simp only [planeMul_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
    map_smul, hsq]
  simp
  module

/-- The class of a function cut off by a measurable set. -/
private theorem exists_indicator {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ≥0∞} (e : Lp F p μ) {A : Set α} (hA : MeasurableSet A) :
    ∃ e' : Lp F p μ, e' =ᵐ[μ] A.indicator e :=
  ⟨((Lp.memLp e).indicator hA).toLp _, MemLp.coeFn_toLp _⟩

/-- A class is small when a function equal to it is. -/
private theorem norm_le_of_eLpNorm_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ≥0∞} {e : Lp F p μ} {φ : α → F} (h : e =ᵐ[μ] φ) {c : ℝ} (hc : 0 ≤ c)
    (hφ : eLpNorm φ p μ ≤ ENNReal.ofReal c) : ‖e‖ ≤ c := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hc ((eLpNorm_congr_ae h).trans_le hφ)

/-- A class that is cut off by a set and minus one vanishing outside differs from the difference
cut off by the set. -/
private theorem sub_ae_indicator {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ≥0∞} {e F₁ F₂ : Lp F p μ} {A : Set α} {D f : α → F}
    (h₁ : F₁ =ᵐ[μ] A.indicator e) (h₂ : F₂ =ᵐ[μ] f) (hf : ∀ᵐ x ∂μ, x ∉ A → f x = 0)
    (he : ∀ᵐ x ∂μ, x ∈ A → e x = D x) :
    (F₁ - F₂ : Lp F p μ) =ᵐ[μ] A.indicator fun x => D x - f x := by
  filter_upwards [Lp.coeFn_sub F₁ F₂, h₁, h₂, hf, he] with x h h₁ h₂ hf he
  rw [h, Pi.sub_apply, h₁, h₂]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem hx, he hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, hf hx, sub_zero]

/-- Two complementary cut-offs sum to the class on the set they fill. -/
private theorem add_ae_indicator {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ≥0∞} {e e₁ e₂ : Lp F p μ} {W A : Set α}
    (h₁ : e₁ =ᵐ[μ] A.indicator e) (h₂ : e₂ =ᵐ[μ] (W \ A).indicator e) :
    ∀ᵐ x ∂μ, x ∈ W → e x = (e₁ + e₂ : Lp F p μ) x := by
  filter_upwards [Lp.coeFn_add e₁ e₂, h₁, h₂] with x h h₁ h₂ hx
  rw [h, Pi.add_apply, h₁, h₂]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, indicator_of_notMem fun hh => hh.2 hxA, add_zero]
  · rw [indicator_of_notMem hxA, indicator_of_mem (show x ∈ W \ A from ⟨hx, hxA⟩), zero_add]

/-- Cut-offs of functions that agree almost everywhere agree almost everywhere. -/
private theorem indicator_ae_congr {α F : Type*} [MeasurableSpace α] [Zero F] {μ : Measure α}
    {A : Set α} {f g : α → F} (h : f =ᵐ[μ] g) : A.indicator f =ᵐ[μ] A.indicator g :=
  h.mono fun x hx => by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, hx]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]

/-- The cut-off by the rest of a set is that by its part off the set removed. -/
private theorem indicator_diff_eq {α F : Type*} [Zero F] {W Q Q' : Set α} {f g : α → F} {x : α}
    (hQ : x ∈ Q' ↔ x ∉ Q) (h : x ∈ W → f x = g x) :
    (W \ (W ∩ Q)).indicator f x = (W ∩ Q').indicator g x := by
  by_cases hx : x ∈ W ∧ x ∉ Q
  · rw [indicator_of_mem (show x ∈ W \ (W ∩ Q) from ⟨hx.1, fun hh => hx.2 hh.2⟩),
      indicator_of_mem (show x ∈ W ∩ Q' from ⟨hx.1, hQ.2 hx.2⟩), h hx.1]
  · rw [indicator_of_notMem fun hh => hx ⟨hh.1, fun hq => hh.2 ⟨hh.1, hq⟩⟩,
      indicator_of_notMem fun hh => hx ⟨hh.1, hQ.1 hh.2⟩]

/-- The share of a positive number in a bound is no more than that number. -/
private theorem mul_div_succ_le {a C ε : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    a * (C * (ε / (a * C + 1))) ≤ ε := by
  rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- A functional at a value split into a part seen by another one and small ones is small. -/
private theorem abs_le_of_split {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {ι : Type*}
    [Fintype ι] (G : (ι → L) →L[ℝ] ℝ) (T : L →L[ℝ] ℝ) {e' E : ι → L} {F v : L}
    (h0 : G (e' + E) = 0) (hglue : G e' = T F) {c : ℝ} (hc : 0 ≤ c) (hE : ∀ l, ‖E l‖ ≤ c)
    (hF : ‖F - v‖ ≤ c) : |T v| ≤ (‖T‖ + ‖G‖) * c := by
  rw [map_add, hglue] at h0
  have hval : T v = -(T (F - v)) - G E := by
    rw [map_sub]
    linarith
  rw [hval, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, ← Real.norm_eq_abs]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    exact (G.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hc).2 hE) (norm_nonneg _))

/-- The value of a path of structures at a point, read in a chart. -/
def pointStructure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (J : EndomorphismPath 𝓘(ℝ, ℂ) S) (b : OpenPartialHomeomorph S ℂ) (a : S) (s : ℝ) :
    ℂ →L[ℝ] ℂ :=
  chartCoeff b (fun _ => J s) (0, b a)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- It is a smooth path of complex structures that turn one upwards in an oriented chart. -/
theorem pointStructure_facts (J : H.structuresSplitOver V)
    {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) {a : H.Surface}
    (hab : a ∈ b.source) (hdet : 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b a)) :
    ContDiffOn ℝ ∞ (pointStructure J.1 b a) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, pointStructure J.1 b a s (pointStructure J.1 b a s z) = -z) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < (pointStructure J.1 b a s 1).im := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hbm := b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm
  have hba := b.map_source hab
  refine ⟨(CurveBootstrap.contDiffOn_chartPath hbm J.2.1).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, hba⟩,
    fun s hs z => chartCoeff_sq hbm hba (fun e => J.2.1.1 s hs _ e) z, fun s hs => ?_⟩
  have hhol : wirtingerBar ((fun (_ : Unit) (_ : ℂ) => (s : ℂ)) ())
      (Complex.equivRealProdCLM.symm (0, 0)) = 0 :=
    (wirtinger_of_differentiableAt (differentiableAt_const (s : ℂ))).2
  have h := deformedCoeff_pos (F := fun (_ : Unit) (_ : ℂ) => (s : ℂ)) (b := ()) (x := (0, 0))
    hbm J hhol (show ((s : ℂ)).re ∈ Icc (0 : ℝ) 1 by simpa using hs)
    (v := scalarEquiv.symm (b a)) (by simpa using hba)
    (by rw [scalarEquiv.apply_symm_apply, b.left_inv hab]; exact hdet)
  rw [deformedCoeff_of_holomorphic b J.1 hhol] at h
  simpa [pointStructure, scalarEquiv_apply, scalarEquiv_symm_apply] using h

namespace CurveModel

open Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The differential of a reading chart in `b` carries that of `b` to that of the chart. -/
theorem tangentChange_mfderiv {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b)
    {a : H.Surface} (hab : a ∈ b.source) {l : Fin M.cover.size}
    (hal : a ∈ (M.cover.readingChart l).source) (w : ℂ) :
    M.tangentChange b a l (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b a w) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart l) a w : ℂ) := by
  set c := M.cover.readingChart l
  have hbd : b.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hb.smooth.mdifferentiableOn (by simp), hb.smooth_symm.mdifferentiableOn (by simp)⟩
  have hcd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c a :=
    ((M.cover.contMDiffOn_readingChart l).1.contMDiffAt
      (c.open_source.mem_nhds hal)).mdifferentiableAt (by simp)
  have hev : (c : H.Surface → ℂ) =ᶠ[𝓝 a] ((c : H.Surface → ℂ) ∘ b.symm) ∘ b := by
    filter_upwards [b.open_source.mem_nhds hab] with q hq
    simp [b.left_inv hq]
  have htd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((c : H.Surface → ℂ) ∘ b.symm) (b a) :=
    MDifferentiableAt.comp (b a) (by rw [b.left_inv hab]; exact hcd)
      (hbd.mdifferentiableAt_symm (b.map_source hab))
  rw [hev.mfderiv_eq, mfderiv_comp a htd (hbd.mdifferentiableAt hab), tangentChange,
    ← mfderiv_eq_fderiv]
  rfl

/-- The differential of a reading chart in `b` carries the path at the point. -/
theorem tangentChange_structure (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) {a : H.Surface}
    (hab : a ∈ b.source) {l : Fin M.cover.size} (hal : a ∈ (M.cover.readingChart l).source)
    (s : ℝ) (z : ℂ) :
    pointStructure K (M.cover.readingChart l) a s (M.tangentChange b a l z) =
      M.tangentChange b a l (pointStructure K b a s z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hbd : b.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hb.smooth.mdifferentiableOn (by simp), hb.smooth_symm.mdifferentiableOn (by simp)⟩
  have hkey := M.tangentChange_mfderiv hb hab hal
  obtain ⟨w, rfl⟩ := hbd.mfderiv_surjective hab z
  rw [pointStructure, pointStructure]
  refine (congrArg _ (hkey w)).trans ((chartCoeff_mfderiv
    ((M.cover.readingChart l).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart l).1
      (M.cover.contMDiffOn_readingChart l).2) hal (K s) 0 w).trans ?_)
  exact (hkey _).symm.trans (congrArg _ (chartCoeff_mfderiv
    (b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm) hab (K s) 0 w).symm)

/-- The differential of a reading chart in `b` is invertible. -/
theorem isInvertible_tangentChange {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b)
    {a : H.Surface} (hab : a ∈ b.source) {l : Fin M.cover.size}
    (hal : a ∈ (M.cover.readingChart l).source) : (M.tangentChange b a l).IsInvertible := by
  set c := M.cover.readingChart l
  have hcd : c.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(M.cover.contMDiffOn_readingChart l).1.mdifferentiableOn (by simp),
      (M.cover.contMDiffOn_readingChart l).2.mdifferentiableOn (by simp)⟩
  have hsurj : Function.Surjective (M.tangentChange b a l).toLinearMap := fun z => by
    obtain ⟨w, hw⟩ := hcd.mfderiv_surjective hal z
    exact ⟨_, (M.tangentChange_mfderiv hb hab hal w).trans hw⟩
  exact ⟨(LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.2 hsurj,
    hsurj⟩).toContinuousLinearEquiv, by ext; rfl⟩

variable [BorderedRiemannSurface X] [CompactSpace X] {S : Set X} {a : H.Surface}
  {b : OpenPartialHomeomorph H.Surface ℂ}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}

variable (η b a) in
/-- The factor of the values: the frame after the derivative of the coordinate of the strip, which
acts through the structure at the point. -/
def componentOperator (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (l : Fin M.cover.size)
    (x : ℝ × ℝ) : ℂ →L[ℝ] (Fin 1 → ℂ) :=
  (M.componentFrame hv hbd η b a l x).comp
    ((M.componentSpeed l x).re • ContinuousLinearMap.id ℝ ℂ -
      (M.componentSpeed l x).im • pointStructure K b a (M.componentCoord l x).1)

variable (hS : IsClopen S) (hSv : BijOn v (S \ (Pm ∪ Pp)) closedStrip)
  (hu : EqOn u (fun _ => a) S) (hαa : a ∈ H.alphaSet) (hβa : a ∈ H.betaSet)
  (hb : IsFlatChart H b) (hab : a ∈ b.source)
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i))) (hp : 2 < p) (hp' : p ≠ ⊤)
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))
  (hSE : Disjoint S E) (hEb : E ⊆ (𝓡∂ 2).boundary X)

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hS in
/-- The points over the part at which the cut-off function is not zero form an open set. -/
theorem isOpen_weightPart_inter (l : Fin M.cover.size) :
    IsOpen (M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S) :=
  ((M.cover.chart l).continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hy =>
      M.mem_target (M.of_mem_offEast hy.1).1).isOpen_inter_preimage (M.isOpen_weightPart l)
        hS.isOpen

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The fibre coordinates are twice differentiable inside. -/
private theorem contDiffAt_fibre_two {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast l)
    {z : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) M.radius) :
    ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre l q.1 q.2) (x, z) := by
  have hopen : IsOpen (M.offEast l ×ˢ ball (0 : Fin 1 → ℂ) M.radius) :=
    (M.isOpen_offEast l).prod isOpen_ball
  have h : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre l q.1 q.2) (x, z) :=
    (M.fibre_facts l).1.contDiffAt (hopen.mem_nhds ⟨hx, hz⟩)
  exact contDiffAt_infty.1 h 2

include hδ hδr hsmall in
/-- The lines through a reading stay in the ball near zero, along them the fibre derivative is
continuous, and the equation is the fibre derivative of the pulled one. -/
private theorem reading_line_facts {l : Fin M.cover.size} (hl : Disjoint (M.cover.nbhd l) E)
    {x : ℝ × ℝ} (hx : x ∈ M.weightPart l) (jξ jσ : TR.Jet 1)
    (hj : jξ.1 = CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x) :
    let Φ := fun z : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre l z.1 z.2
    let jl := equationLead (M.cover.readingChart l) J (chartModel M.data M.disc M.scale l)
    ContinuousAt (fun τ : ℝ => fderiv ℝ (M.fibre l x) (jξ.1 + τ • jσ.1)) 0 ∧
      ContinuousAt (fun τ : ℝ => jl x (M.base, M.fibre l x (jξ.1 + τ • jσ.1))) 0 ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        fderiv ℝ (M.fibre l x) (jξ.1 + τ • jσ.1)
            (TR.jetExpr (M.lead l) (M.zero l) x (M.base, jξ + τ • jσ)) =
          fderiv ℝ Φ (x, jξ.1 + τ • jσ.1) ((1, 0), jξ.2.1 + τ • jσ.2.1) +
            jl x (M.base, M.fibre l x (jξ.1 + τ • jσ.1))
              (fderiv ℝ Φ (x, jξ.1 + τ • jσ.1) ((0, 1), jξ.2.2 + τ • jσ.2.2)) := by
  intro Φ jl
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hx.1
  have hopen : IsOpen {τ : ℝ | jξ.1 + τ • jσ.1 ∈ ball (0 : Fin 1 → ℂ) M.radius} :=
    isOpen_ball.preimage (by fun_prop)
  have hball : {τ : ℝ | jξ.1 + τ • jσ.1 ∈ ball (0 : Fin 1 → ℂ) M.radius} ∈ 𝓝 0 :=
    hopen.mem_nhds (by
      rw [mem_ofPred_eq, zero_smul, add_zero, hj]
      exact M.reading_mem_ball hv hbd hδ hδr hsmall l x)
  have hlin : ContinuousOn (fun τ : ℝ => (x, jξ.1 + τ • jσ.1))
      {τ : ℝ | jξ.1 + τ • jσ.1 ∈ ball (0 : Fin 1 → ℂ) M.radius} :=
    continuousOn_const.prodMk (Continuous.continuousOn (by fun_prop))
  have hmaps : MapsTo (fun τ : ℝ => (x, jξ.1 + τ • jσ.1))
      {τ : ℝ | jξ.1 + τ • jσ.1 ∈ ball (0 : Fin 1 → ℂ) M.radius}
      (M.offEast l ×ˢ ball (0 : Fin 1 → ℂ) M.radius) := fun τ hτ => ⟨hx.1, hτ⟩
  have hΦc := (M.fibre_facts l).1.continuousOn.comp hlin hmaps
  have hGc := ((TR.continuousOn_fibreDeriv (M.isOpen_offEast l).uniqueDiffOn isOpen_ball
    (M.fibre_facts l).1).1.comp hlin hmaps).continuousAt hball
  refine ⟨hGc, ?_, ?_⟩
  · refine (((M.flat_data l hl).contDiffOn_equationLead.continuousOn).comp
      (f := fun τ : ℝ => (x, (M.base, M.fibre l x (jξ.1 + τ • jσ.1))))
      (continuousOn_const.prodMk (continuousOn_const.prodMk hΦc)) fun τ hτ => ?_).continuousAt
      hball
    refine ⟨hxs, ⟨M.isOpen_params.2.1, M.isOpen_params.2.2.2⟩, ?_⟩
    rw [mem_preimage, M.scalarEquiv_fibre]
    exact (M.cover.readingChart l).map_source (M.point_mem hq (mem_ball_zero_iff.1 hτ))
  have hre : (M.data.deform (0 : M.data.Parameter) (chartPoint (M.cover.chart l) x)).re ∈
      Icc (0 : ℝ) 1 := by
    rw [DeformationData.deform_zero]
    exact hv.strip _ (disjoint_left.1 (M.cover.disjoint_source l) hq)
  filter_upwards [hball] with τ hτ
  obtain ⟨hl1, hz⟩ := M.lead_zero_eq (z := (M.base, jξ.1 + τ • jσ.1)) hx.1
    (M.cutoff_eq_one hxs hx.2).1 M.isOpen_domain.2 hre hτ
  have hexpr : TR.jetExpr (M.lead l) (M.zero l) x (M.base, jξ + τ • jσ) =
      TR.jetExpr (pullLead (M.fibre l) jl) (pullZero (M.offEast l) (M.fibre l) jl) x
        (M.base, jξ + τ • jσ) := by
    simp only [TR.jetExpr, jl, Prod.fst_add, Prod.smul_fst, hl1, hz]
  rw [hexpr]
  exact (fderiv_jetExpr (M.isOpen_offEast l) isOpen_ball (M.fibre_facts l).1
    (fun y hy w hw => ((M.fibre_facts l).2 y hy w hw).1) jl hx.1 (j := jξ + τ • jσ) hτ
    M.base).symm

include hu hS hβa hη hp' hδ hδr hsmall hcurve hSE hEb in
/-- Near a point over the part the reading stands for `a` and a section read by the frame from a
map is carried to that map. -/
private theorem fibre_near_const {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.weightPart l)
    (hxS : chartPoint (M.cover.chart l) x ∈ S) {σ : ℝ × ℝ → Fin 1 → ℂ} {w' : ℝ × ℝ → ℂ}
    (hσ : σ =ᶠ[𝓝 x] fun y => M.componentFrame hv hbd η b a l y (w' y)) :
    let ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
    let Φ := fun z : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre l z.1 z.2
    ((fun y => Φ (y, ξ y)) =ᶠ[𝓝 x] fun _ => scalarEquiv.symm (M.cover.readingChart l a)) ∧
      (fun y => fderiv ℝ Φ (y, ξ y) (0, σ y)) =ᶠ[𝓝 x]
        fun y => scalarEquiv.symm (M.tangentChange b a l (w' y)) := by
  intro ξ Φ
  have hN := (M.isOpen_weightPart_inter hS l).mem_nhds ⟨hx, hxS⟩
  have hcd : ∀ y ∈ M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S,
      y ∈ M.componentSet S l := fun y hy => ⟨⟨(M.of_mem_offEast hy.1.1).1, hy.2⟩, hy.1.2⟩
  refine ⟨eventuallyEq_of_mem hN fun y hy =>
    M.fibre_eq_const hu hβa hv hbd hη hp' hδ hδr hsmall hcurve hS hEb (hcd y hy), ?_⟩
  filter_upwards [hσ, hN] with y hy hyN
  have hball := M.reading_mem_ball hv hbd hδ hδr hsmall l y
  have hfd : fderiv ℝ Φ (y, ξ y) (0, σ y) = fderiv ℝ (M.fibre l y) (ξ y) (σ y) := by
    rw [((fibre_deriv_eq (M.isOpen_offEast l).uniqueDiffOn isOpen_ball (M.fibre_facts l).1
      hyN.1.1 hball).1).fderiv, fderivWithin_of_isOpen ((M.isOpen_offEast l).prod isOpen_ball)
        (show (y, ξ y) ∈ _ ×ˢ _ from ⟨hyN.1.1, hball⟩)]
    rfl
  rw [hfd, hy, componentFrame, ContinuousLinearMap.comp_apply]
  exact ((M.isInvertible_componentDomain hu hβa hv hbd hδ hδr hsmall hSE
    (hcd y hyN).1).2).self_apply_inverse _

include hu hS hβa hb hab hη hp' hδ hδr hsmall hcurve hSE hEb in
/-- **The linearised equation at a constant curve.**  On a section read by the frame from a map
`w'` the derivative of the equation is the frame of `∂_s w' + J ∂_t w'`. -/
theorem fderiv_jetExpr_constant [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.weightPart l)
    (hxS : chartPoint (M.cover.chart l) x ∈ S) {σ : ℝ × ℝ → Fin 1 → ℂ}
    (hσd : DifferentiableAt ℝ σ x) {w' : ℝ × ℝ → ℂ} (hw' : DifferentiableAt ℝ w' x)
    (hσ : σ =ᶠ[𝓝 x] fun y => M.componentFrame hv hbd η b a l y (w' y)) :
    let ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
    fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
        (M.base, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))
        (0, (σ x, fderiv ℝ σ x (1, 0), fderiv ℝ σ x (0, 1))) =
      M.componentFrame hv hbd η b a l x (fderiv ℝ w' x (1, 0) +
        pointStructure K.1 b a (M.componentCoord l x).1 (fderiv ℝ w' x (0, 1))) := by
  intro ξ
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  have hl := M.disjoint_east_of_const hu hβa (M.cover.mem_nbhd hq) hxS
  have hal := M.mem_readingSource hu (M.cover.mem_nbhd hq) hxS
  have hR := M.reading_mem_ball hv hbd hδ hδr hsmall l x
  have hξd : DifferentiableAt ℝ ξ x :=
    (((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth).contDiffAt
      (mem_interior_iff_mem_nhds.1 hx.1.1.1)).differentiableAt (by simp)
  have hΦ2 := M.contDiffAt_fibre_two hx.1 hR
  obtain ⟨hU, hg⟩ := M.fibre_near_const hv hbd hS hu hβa hη hp' hδ hδr hsmall hcurve hSE hEb hx
    hxS hσ
  obtain ⟨hGc, hAc, heq⟩ := M.reading_line_facts hv hbd hδ hδr hsmall hl hx
    (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))
    (σ x, fderiv ℝ σ x (1, 0), fderiv ℝ σ x (0, 1)) rfl
  obtain ⟨eG, heG⟩ := ((M.fibre_facts l).2 x hx.1 _ hR).1
  have key := fderiv_linearised (Ψ := TR.jetExpr (M.lead l) (M.zero l) x)
    (c := M.base) (ξ := ξ) (σ := σ) hΦ2 hξd hσd hU hg hGc hAc
    (differentiableAt_jetExpr (M.isSmoothStripCoeff l) hxs.1
      (q := (M.base, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))))
      ⟨M.isOpen_domain.2, hR⟩)
    (by rw [zero_smul, add_zero, ← heG]; exact eG.injective) heq
  rw [zero_smul, add_zero] at key
  have hderiv : ∀ d, fderiv ℝ (fun y => scalarEquiv.symm (M.tangentChange b a l (w' y))) x d =
      scalarEquiv.symm (M.tangentChange b a l (fderiv ℝ w' x d)) := fun d => by
    rw [show (fun y => scalarEquiv.symm (M.tangentChange b a l (w' y))) =
      (scalarEquiv.symm.toContinuousLinearMap.comp (M.tangentChange b a l)) ∘ w' from rfl,
      fderiv_comp x (ContinuousLinearMap.differentiableAt _) hw', ContinuousLinearMap.fderiv]
    rfl
  have hstr : ∀ z : ℂ, equationLead (M.cover.readingChart l) J
      (chartModel M.data M.disc M.scale l) x (M.base, M.fibre l x (ξ x))
        (scalarEquiv.symm z) =
      scalarEquiv.symm (pointStructure K.1 (M.cover.readingChart l) a
        (M.componentCoord l x).1 z) := fun z => by
    have hmod : chartModel M.data M.disc M.scale l (0 : M.data.Parameter) (toC x) =
        v (chartPoint (M.cover.chart l) x) := by
      rw [← (M.chartPoint_mem hxs).2, M.model_coord (0 : M.data.Parameter) hq,
        DeformationData.deform_zero]
    show deformedCoeff (M.cover.readingChart l) (J p₀) (chartModel M.data M.disc M.scale l) x
      ((0 : M.data.Parameter), M.fibre l x (ξ x)) _ = _
    rw [deformedCoeff_of_holomorphic (M.cover.readingChart l) (J p₀)
      ((M.flat_data l hl).holomorphic x hxs), hmod, show M.fibre l x (ξ x) = _ from hU.self_of_nhds]
    simp [pointStructure, componentCoord, hKp]
  rw [hderiv, hderiv, hstr, M.tangentChange_structure K.1 hb hab hal, ← map_add, ← map_add] at key
  rw [componentFrame, ContinuousLinearMap.comp_apply]
  exact (((M.fibre_facts l).2 x hx.1 _ hR).1.inverse_apply_eq.2 key.symm).symm

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hS in
/-- A linear map kills the jet of a function that is that of a map over the part and zero elsewhere
at the points off the part. -/
private theorem jet_off_part {Q Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Λ : Q × TR.Jet 1 →L[ℝ] Y) {l : Fin M.cover.size}
    {f g : ℝ × ℝ → Fin 1 → ℂ}
    (hf : ∀ y ∈ M.weightPart l, f y = (M.componentDomain S l).indicator g y) {x : ℝ × ℝ}
    (hx : x ∈ M.weightPart l) (hxS : chartPoint (M.cover.chart l) x ∉ S) :
    Λ (0, (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))) =
      (M.componentDomain S l).indicator (fun _ => (0 : Y)) x := by
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : Fin 1 → ℂ) := by
    filter_upwards [(((M.cover.chart l).continuousOn_invFun.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hy =>
          M.mem_target (M.of_mem_offEast hy.1).1).isOpen_inter_preimage (M.isOpen_weightPart l)
            hS.isClosed.isOpen_compl).mem_nhds ⟨hx, hxS⟩] with y hy
    rw [hf y hy.1, indicator_of_notMem fun h => hy.2 h.2]
  rw [indicator_of_notMem fun h => hxS h.2, hev.self_of_nhds, hev.fderiv_eq, fderiv_fun_const]
  exact map_zero Λ

include hv hS hSv in
/-- Over the part a function that is a map of the strip read by the frames is so near the point,
and the map composed with the coordinate has the derivative of the map after that of the
coordinate. -/
private theorem reading_on_part {l : Fin M.cover.size} {f : ℝ × ℝ → Fin 1 → ℂ}
    {g : ℝ × ℝ → ℂ →L[ℝ] (Fin 1 → ℂ)} {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hf : ∀ y ∈ M.weightPart l,
      f y = (M.componentDomain S l).indicator (fun y => g y (w (M.componentCoord l y))) y)
    {x : ℝ × ℝ} (hx : x ∈ M.weightPart l) (hxS : chartPoint (M.cover.chart l) x ∈ S) :
    (f =ᶠ[𝓝 x] fun y => g y (w (M.componentCoord l y))) ∧
      HasFDerivAt (fun y => w (M.componentCoord l y))
        ((fderiv ℝ w (M.componentCoord l x)).comp (planeMul (M.componentSpeed l x))) x := by
  refine ⟨?_, ((hw.differentiable (by simp)) _).hasFDerivAt.comp x (M.hasDerivAt_componentChange hv
    hS hSv l ⟨(M.of_mem_offEast hx.1).1, hxS⟩ hx.1.1.1).2⟩
  filter_upwards [(M.isOpen_weightPart_inter hS l).mem_nhds ⟨hx, hxS⟩] with y hy
  rw [hf y hy.1, indicator_of_mem (show y ∈ M.componentDomain S l from
    ⟨(M.of_mem_offEast hy.1.1).1, hy.2⟩)]

include hu hS hSv hβa hb hab hη hp' hδ hδr hsmall hcurve hSE hEb in
/-- At a point over the part the derivative on such a function is the factor of the equation of
the map. -/
private theorem fderiv_jetExpr_component [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {l : Fin M.cover.size}
    {x : ℝ × ℝ} (hx : x ∈ M.weightPart l) (hxS : chartPoint (M.cover.chart l) x ∈ S)
    {f : ℝ × ℝ → Fin 1 → ℂ} (hfd : DifferentiableAt ℝ f x)
    (hf : ∀ y ∈ M.weightPart l, f y = (M.componentDomain S l).indicator
      (fun y => M.componentFrame hv hbd η b a l y (w (M.componentCoord l y))) y) :
    let ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
    fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
        (M.base, (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))
        (0, (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))) =
      M.componentOperator a b hv hbd η K.1 l x
        (fderiv ℝ w (M.componentCoord l x) (1, 0) +
          pointStructure K.1 b a (M.componentCoord l x).1
            (fderiv ℝ w (M.componentCoord l x) (0, 1))) := by
  intro ξ
  obtain ⟨hev, hw'⟩ := M.reading_on_part hv hS hSv
    (g := M.componentFrame hv hbd η b a l) hw hf hx hxS
  refine (M.fderiv_jetExpr_constant hv hbd hS hu hβa hb hab hη hp' hδ hδr hsmall hcurve hSE hEb K
    hKp hx hxS hfd hw'.differentiableAt hev).trans ?_
  have hre : (M.componentCoord l x).1 ∈ Icc (0 : ℝ) 1 := by
    simpa [componentCoord] using
      hv.strip _ (disjoint_left.1 (M.cover.disjoint_source l) (M.of_mem_offEast hx.1).2.1)
  rw [hw'.fderiv]
  exact congrArg (M.componentFrame hv hbd η b a l x) (chain_planeMul (chartCoeff_sq
    (b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm) (b.map_source hab)
    (fun e => K.2.1.1 _ hre _ e) _))

include hu hS hSv hβa hb hab hη hp' hδ hδr hsmall hcurve hSE hEb in
/-- **The derivative on the sections of maps of the strip.** -/
theorem ae_fderiv_component [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {σ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hσ : ∀ l, ContDiffOn ℝ ∞
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l)) strip ∧
      ∀ x ∈ M.weightPart l,
        CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l) x =
          (M.componentDomain S l).indicator
            (fun x => M.componentFrame hv hbd η b a l x (w (M.componentCoord l x))) x)
    (l : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart l →
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l) x) =
        (M.componentDomain S l).indicator (fun x => M.componentOperator a b hv hbd η K.1 l x
          (fderiv ℝ w (M.componentCoord l x) (1, 0) +
            pointStructure K.1 b a (M.componentCoord l x).1
              (fderiv ℝ w (M.componentCoord l x) (0, 1)))) x := by
  have hξs := (M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth
  filter_upwards [TR.jet_ae_eq_fderiv ((hξs.of_le (by simp)).mono TR.openStrip_subset_strip),
    TR.jet_ae_eq_fderiv (((hσ l).1.of_le (by simp)).mono TR.openStrip_subset_strip)]
    with x hjη hjσ hx
  rw [hjη, hjσ]
  by_cases hxS : chartPoint (M.cover.chart l) x ∈ S
  · rw [indicator_of_mem (show x ∈ M.componentDomain S l from
      ⟨(M.of_mem_offEast hx.1).1, hxS⟩)]
    exact M.fderiv_jetExpr_component hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr hsmall hcurve hSE
      hEb K hKp hw hx hxS
      ((((hσ l).1).contDiffAt (mem_interior_iff_mem_nhds.1 hx.1.1.1)).differentiableAt (by simp))
      (hσ l).2
  · refine (M.jet_off_part hS _ (hσ l).2 hx hxS).trans ?_
    rw [indicator_of_notMem fun h => hxS h.2, indicator_of_notMem fun h => hxS h.2]

include hS hSv hu hβa hb hab hη hp' hδ hδr hsmall hSE in
/-- The factor is continuous and invertible over the part. -/
theorem componentOperator_facts (K : H.structuresSplitOver V) {l : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ M.weightPart l) (hxS : chartPoint (M.cover.chart l) x ∈ S) :
    ContinuousAt (M.componentOperator a b hv hbd η K.1 l) x ∧
      (M.componentOperator a b hv hbd η K.1 l x).IsInvertible := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  have hxd : x ∈ M.componentDomain S l := ⟨hxs, hxS⟩
  have hl := M.disjoint_east_of_const hu hβa (M.cover.mem_nbhd hq) hxS
  have hbm := b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm
  have hW := M.isOpen_weightPart_inter hS l
  have hcoord : ∀ y ∈ M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S,
      (M.componentCoord l y).1 ∈ Icc (0 : ℝ) 1 := fun y hy => by
    simpa [componentCoord] using hv.strip _
      (disjoint_left.1 (M.cover.disjoint_source l) (M.of_mem_offEast hy.1.1).2.1)
  have hch : ∀ y ∈ M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S,
      ContDiffAt ℝ ∞ (M.componentCoord l) y ∧
        M.componentSpeed l y = toC (fderiv ℝ (M.componentCoord l) y (1, 0)) := fun y hy => by
    obtain ⟨h1, h2⟩ := M.hasDerivAt_componentChange hv hS hSv l
      ⟨(M.of_mem_offEast hy.1.1).1, hy.2⟩ hy.1.1.1.1
    exact ⟨h1, by simp [h2.fderiv, planeMul_apply, Complex.equivRealProdCLM_symm_apply]⟩
  have hsp : ContinuousAt (M.componentSpeed l) x :=
    (toC.continuous.continuousAt.comp ((((hch x ⟨hx, hxS⟩).1).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const)).congr
      (eventuallyEq_of_mem (hW.mem_nhds ⟨hx, hxS⟩) fun y hy => (hch y hy).2.symm)
  have hJc : ContinuousAt (fun y => pointStructure K.1 b a (M.componentCoord l y).1) x := by
    have h0 : ContinuousWithinAt (pointStructure K.1 b a) (Icc 0 1) (M.componentCoord l x).1 :=
      ((CurveBootstrap.contDiffOn_chartPath hbm K.2.1).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨hs, b.map_source hab⟩) _ (hcoord x ⟨hx, hxS⟩)
    exact (ContinuousWithinAt.comp (f := fun y => (M.componentCoord l y).1) (x := x) h0
      (hch x ⟨hx, hxS⟩).1.continuousAt.fst.continuousWithinAt
      fun y hy => hcoord y hy).continuousAt (hW.mem_nhds ⟨hx, hxS⟩)
  have hΓ : ContinuousAt (M.componentFrame hv hbd η b a l) x :=
    (M.contDiffOn_componentFrame hv hbd hη hp' hδ hδr hsmall hl).continuousOn.continuousAt
      (inter_mem (mem_interior_iff_mem_nhds.1 hx.1.1.1) (((M.cover.chart l).open_region.preimage
        Complex.equivRealProdCLM.symm.continuous).mem_nhds hxs.2))
  refine ⟨hΓ.clm_comp (((Complex.continuous_re.continuousAt.comp hsp).smul continuousAt_const).sub
    ((Complex.continuous_im.continuousAt.comp hsp).smul hJc)), ?_⟩
  obtain ⟨eG, heG⟩ := (M.isInvertible_componentDomain hu hβa hv hbd hδ hδr hsmall hSE hxd).2
  obtain ⟨et, het⟩ := M.isInvertible_tangentChange hb hab
    (M.mem_readingSource hu (M.cover.mem_nbhd hq) hxS)
  set J₀ := pointStructure K.1 b a (M.componentCoord l x).1
  set c := M.componentSpeed l x
  have hc : Complex.normSq c ≠ 0 :=
    (Complex.normSq_pos.2 (M.componentSpeed_ne_zero hv hS hSv l hxd hx.1.1.1)).ne'
  have hsq : ∀ z, J₀ (J₀ z) = -z := fun z =>
    chartCoeff_sq hbm (b.map_source hab)
      (fun e => K.2.1.1 _ (hcoord x ⟨hx, hxS⟩) _ e) z
  have hM : (c.re • ContinuousLinearMap.id ℝ ℂ - c.im • J₀).IsInvertible := by
    have hAB : ∀ z, c.re • (c.re • z + c.im • J₀ z) - c.im • J₀ (c.re • z + c.im • J₀ z) =
        Complex.normSq c • z ∧
        c.re • (c.re • z - c.im • J₀ z) + c.im • J₀ (c.re • z - c.im • J₀ z) =
        Complex.normSq c • z := fun z => by
      simp only [Complex.normSq_apply, map_add, map_sub, map_smul, hsq]
      constructor <;> module
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (Complex.normSq c)⁻¹ • (c.re • ContinuousLinearMap.id ℝ ℂ + c.im • J₀))
      (ContinuousLinearMap.ext fun z => ?_) (ContinuousLinearMap.ext fun z => ?_)
    · simp only [ContinuousLinearMap.comp_smul, smul_apply,
        ContinuousLinearMap.comp_apply, add_apply,
        sub_apply, ContinuousLinearMap.id_apply]
      rw [(hAB z).1, inv_smul_smul₀ hc]
    · simp only [ContinuousLinearMap.smul_comp, smul_apply,
        ContinuousLinearMap.comp_apply, add_apply,
        sub_apply, ContinuousLinearMap.id_apply]
      rw [(hAB z).2, inv_smul_smul₀ hc]
  obtain ⟨eM, heM⟩ := hM
  refine ⟨eM.trans (et.trans (scalarEquiv.symm.trans eG.symm)), ?_⟩
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [componentOperator, componentFrame, ContinuousLinearMap.comp_apply, ← heG, ← het,
    ContinuousLinearMap.inverse_equiv]
  rw [← heM]
  rfl

include hS hSv hu hβa hb hab hη hp' hδ hδr hsmall hSE in
/-- **The preimage of a test map.**  A test map of a chart over the part is, through the factor of
that chart, a function of the strip, which vanishes at the points where the cut-off function of
the chart does. -/
private theorem exists_component_preimage (K : H.structuresSplitOver V) (j : Fin M.cover.size)
    {Ω : Set ℂ} (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j)
    (hΩS : Ω ⊆ (M.cover.chart j).invFun ⁻¹' S) (f : continuousTests (Fin 1 → ℂ) Ω) :
    ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∀ l, ∀ x ∈ M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S,
        M.cover.psi j (chartPoint (M.cover.chart l) x) = 0 → g (M.componentCoord l x) = 0) ∧
      ∀ x ∈ M.weightPart j ∩ chartPoint (M.cover.chart j) ⁻¹' S,
        M.componentOperator a b hv hbd η K.1 j x (g (M.componentCoord j x)) =
          (f : ℂ → Fin 1 → ℂ) (toC x) := by
  classical
  obtain ⟨T, hT, hT', -, hcoord, -⟩ := M.exists_componentChange hv hS hSv j
  set e := Complex.equivRealProdCLM
  have hte : ∀ z : ℂ, toC (e z) = z := fun z => ContinuousLinearEquiv.symm_apply_apply _ z
  set O := M.weightPart j ∩ chartPoint (M.cover.chart j) ⁻¹' S
  have hO : IsOpen O := M.isOpen_weightPart_inter hS j
  have hdom : ∀ x ∈ O, x ∈ M.componentDomain S j := fun x hx =>
    ⟨(M.of_mem_offEast hx.1.1).1, hx.2⟩
  have hΩO : ∀ z ∈ Ω, e z ∈ O := fun z hz => ⟨hΩ hz, by
    rw [mem_preimage, chartPoint, hte]
    exact hΩS hz⟩
  have hΩT : ∀ z ∈ Ω, z ∈ T.source := fun z hz =>
    hte z ▸ (hcoord _ (hdom _ (hΩO z hz))).1
  let F : ℝ × ℝ → ℂ := fun x =>
    (M.componentOperator a b hv hbd η K.1 j x).inverse ((f : ℂ → Fin 1 → ℂ) (toC x))
  have hF : ∀ x ∈ O, ContinuousAt F x := fun x hx => by
    obtain ⟨hc, eN, heN⟩ := M.componentOperator_facts hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr
      hsmall hSE K hx.1 hx.2
    have h0 : ContinuousAt (ContinuousLinearMap.inverse : (ℂ →L[ℝ] (Fin 1 → ℂ)) → _)
        (M.componentOperator a b hv hbd η K.1 j x) :=
      heN ▸ (contDiffAt_map_inverse (n := 0) eN).continuousAt
    exact (h0.comp hc).clm_apply (f.2.1.continuousAt.comp toC.continuous.continuousAt)
  let g : ℝ × ℝ → ℂ := fun y => if toC y ∈ T.target then F (e (T.symm (toC y))) else 0
  have hts : tsupport (f : ℂ → Fin 1 → ℂ) ⊆ Ω := f.2.2.2
  set C : Set (ℝ × ℝ) := e '' (T '' tsupport (f : ℂ → Fin 1 → ℂ))
  have hC : IsCompact C := (f.2.2.1.image_of_continuousOn
    (T.continuousOn.mono (hts.trans hΩT))).image e.continuous
  have hg0 : ∀ y, g y ≠ 0 → toC y ∈ T.target ∧
      T.symm (toC y) ∈ tsupport (f : ℂ → Fin 1 → ℂ) := fun y hy => by
    by_cases hyt : toC y ∈ T.target
    · refine ⟨hyt, by_contra fun h => hy ?_⟩
      simp only [g, if_pos hyt, F, hte, image_eq_zero_of_notMem_tsupport h, map_zero]
    · exact absurd (if_neg hyt) hy
  have hgC : ∀ y ∉ C, g y = 0 := fun y hy => by_contra fun h => by
    obtain ⟨hyt, hys⟩ := hg0 y h
    exact hy ⟨toC y, ⟨_, hys, T.right_inv hyt⟩, ContinuousLinearEquiv.apply_symm_apply _ _⟩
  refine ⟨g, continuous_iff_continuousAt.2 fun y => ?_, HasCompactSupport.intro hC hgC, ?_, ?_⟩
  · by_cases hy : y ∈ C
    · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
      have hzt : T z ∈ T.target := T.map_source (hΩT z (hts hz))
      have hzt' : toC (e (T z)) ∈ T.target := by rw [hte]; exact hzt
      refine ContinuousAt.congr (f := fun y => F (e (T.symm (toC y)))) ?_
        (eventuallyEq_of_mem ((T.open_target.preimage toC.continuous).mem_nhds hzt') fun y hy =>
          (if_pos hy).symm)
      refine ContinuousAt.comp (g := F) ?_ (e.continuous.continuousAt.comp
        ((T.continuousAt_symm hzt').comp toC.continuous.continuousAt))
      rw [hte, T.left_inv (hΩT z (hts hz))]
      exact hF _ (hΩO z (hts hz))
    · exact continuousAt_const.congr (f := fun _ => (0 : ℂ))
        (eventuallyEq_of_mem (hC.isClosed.isOpen_compl.mem_nhds hy) fun y hy => (hgC y hy).symm)
  · intro l x hx hψ
    by_contra h
    obtain ⟨hyt, hys⟩ := hg0 _ h
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Ω, T z = toC (M.componentCoord l x) :=
      ⟨_, hts hys, T.right_inv hyt⟩
    obtain ⟨hcs, hqj, -⟩ := M.of_mem_offEast (hΩO z hz).1.1
    obtain ⟨-, hql, -⟩ := M.of_mem_offEast hx.1.1
    have hv' : v (chartPoint (M.cover.chart j) (e z)) = v (chartPoint (M.cover.chart l) x) := by
      have h1 := (hcoord _ (hdom _ (hΩO z hz))).2
      rw [holoMap, hte, componentCoord] at h1
      rw [componentCoord, hte] at hzx
      exact (Complex.equivRealProdCLM.injective h1).symm.trans hzx
    have heq := hSv.injOn
      ⟨(hΩO z hz).2, fun hp => disjoint_left.1 (M.cover.disjoint_source j) hqj hp⟩
      ⟨hx.2, fun hp => disjoint_left.1 (M.cover.disjoint_source l) hql hp⟩ hv'
    exact (hΩO z hz).1.2 (by rw [heq]; exact hψ)
  · intro x hx
    obtain ⟨hxs, hxT⟩ := hcoord x (hdom x hx)
    have hTx : T (toC x) ∈ T.target := T.map_source hxs
    have hgx : g (M.componentCoord j x) = F x := by
      rw [← hxT, holoMap]
      show (if toC (e (T (toC x))) ∈ T.target then
        F (e (T.symm (toC (e (T (toC x)))))) else 0) = F x
      rw [hte, if_pos hTx, T.left_inv hxs]
      exact congrArg F (Complex.equivRealProdCLM.apply_symm_apply x)
    rw [hgx]
    exact (M.componentOperator_facts hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr hsmall hSE K hx.1
      hx.2).2.self_apply_inverse _

include hS hSv hu hβa hb hab hη hp' hδ hδr hsmall in
/-- The factor applied to functions of the strip is bounded in `L^p`. -/
private theorem exists_component_bound (K : H.structuresSplitOver V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin M.cover.size) (R : ℝ × ℝ → ℂ),
      AEStronglyMeasurable R (volume.restrict strip) →
      ∀ F : ℝ × ℝ → Fin 1 → ℂ, (∀ᵐ x ∂volume.restrict strip, ‖F x‖ ≤
        ‖(M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S).indicator
          (fun x => M.componentOperator a b hv hbd η K.1 l x (R (M.componentCoord l x))) x‖) →
      eLpNorm F p (volume.restrict strip) ≤
        ENNReal.ofReal C * eLpNorm R p (volume.restrict strip) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  choose Γ hΓ using fun l => M.exists_componentFrame_bound (b := b) (a := a) hu hβa hv hbd hη hp'
    hδ hδr hsmall hS l
  choose C hC hCf using fun l => M.exists_componentCoord_bound hv hS hSv hp' l
  obtain ⟨CJ, hCJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((CurveBootstrap.contDiffOn_chartPath
      (b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm) K.2.1).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, b.map_source hab⟩)
  let B : Fin M.cover.size → ℝ := fun l =>
    max (Γ l) 0 * (C l * (1 + max CJ 0)) * C l
  have hB : ∀ l, 0 ≤ B l := fun l => by positivity
  refine ⟨∑ l, B l, Finset.sum_nonneg fun l _ => hB l, fun l R hR F hF => ?_⟩
  set A : ℝ := max (Γ l) 0 * (C l * (1 + max CJ 0))
  have hpt : ∀ᵐ x ∂volume.restrict strip,
      ‖F x‖ ≤ A * ‖(M.componentSet S l).indicator (R ∘ M.componentCoord l) x‖ := by
    filter_upwards [hF] with x hx
    refine hx.trans ?_
    by_cases hmem : x ∈ M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S
    swap
    · rw [indicator_of_notMem hmem, norm_zero]
      positivity
    obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hmem.1.1
    have hset : x ∈ M.componentSet S l := ⟨⟨hxs, hmem.2⟩, hmem.1.2⟩
    rw [indicator_of_mem hmem, indicator_of_mem hset, componentOperator,
      ContinuousLinearMap.comp_apply, Function.comp_apply]
    set c := M.componentSpeed l x
    set z := R (M.componentCoord l x)
    have hre : (M.componentCoord l x).1 ∈ Icc (0 : ℝ) 1 := by
      simpa [componentCoord] using hv.strip _ (disjoint_left.1 (M.cover.disjoint_source l) hq)
    have hJz : ‖pointStructure K.1 b a (M.componentCoord l x).1 z‖ ≤ max CJ 0 * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hCJ _ hre).trans (le_max_left _ _)) (norm_nonneg _))
    have hM : ‖(c.re • ContinuousLinearMap.id ℝ ℂ -
        c.im • pointStructure K.1 b a (M.componentCoord l x).1) z‖ ≤
        C l * (1 + max CJ 0) * ‖z‖ := by
      have hc := hC l x hset hmem.1.1.1.1
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      calc ‖c.re • z - c.im • pointStructure K.1 b a (M.componentCoord l x).1 z‖
          ≤ ‖c.re • z‖ + ‖c.im • pointStructure K.1 b a (M.componentCoord l x).1 z‖ :=
            norm_sub_le _ _
        _ ≤ C l * ‖z‖ + C l * (max CJ 0 * ‖z‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
            · exact (Complex.abs_re_le_norm c).trans hc
            · exact (Complex.abs_im_le_norm c).trans hc
        _ = _ := by ring
    calc _ ≤ max (Γ l) 0 * (C l * (1 + max CJ 0) * ‖z‖) :=
          ((M.componentFrame hv hbd η b a l x).le_opNorm _).trans
            (mul_le_mul ((hΓ l x hset).trans (le_max_left _ _)) hM (norm_nonneg _)
              (le_max_right _ _))
      _ = A * ‖z‖ := by simp only [A]; ring
  calc eLpNorm F p (volume.restrict strip)
      ≤ ENNReal.ofReal A * eLpNorm ((M.componentSet S l).indicator (R ∘ M.componentCoord l)) p
          (volume.restrict strip) := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt p
    _ ≤ ENNReal.ofReal A * ((C l : ℝ≥0∞) * eLpNorm R p (volume.restrict strip)) := by
        gcongr
        exact hCf l R hR
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A)]
        gcongr
        exact Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ l)

variable {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η))
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v) (hJp : J p₀ = Js)
  (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))

include hEb hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve in
/-- Classes cut off where the cut-off function of a chart is not zero glue to the class of that of
the chart. -/
private theorem glue_cutoff [FiniteDimensional ℝ P] (j : Fin M.cover.size)
    {σ : Fin M.cover.size → TR.StripSections 1 p}
    {e e' : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)}
    (he : ∀ l, e l =ᵐ[volume.restrict strip] fun x =>
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
        (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
        (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ l) x))
    (he' : ∀ l, e' l =ᵐ[volume.restrict strip] (M.weightPart l ∩
      chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0}).indicator (e l))
    {F : Lp (Fin 1 → ℂ) p (volume.restrict strip)}
    (hF : F =ᵐ[volume.restrict strip] (M.weightPart j).indicator (e j)) :
    combineValue (M.cover.gluing hv hL') p e' =
      combineValue (M.cover.system hv hL').glue p (Pi.single j F) := by
  refine M.gluing_eq_single hv hbd hEb hp' hL' (fun l => (he' l).trans (indicator_ae_congr (he l)))
    j F ?_ ?_ (fun l => ?_) fun l hlj => ?_
  · filter_upwards [hF] with y hy hyw
    rw [hy, indicator_of_notMem hyw]
  · filter_upwards [hF, he j] with y hy hy' hyw
    rw [hy, indicator_of_mem hyw, indicator_of_mem (show y ∈ M.weightPart j ∩
      chartPoint (M.cover.chart j) ⁻¹' {q | M.cover.psi j q ≠ 0} from ⟨hyw, hyw.2⟩), hy']
  · exact Eventually.of_forall fun x _ hψ => indicator_of_notMem (fun hh => hh.2 hψ) _
  · filter_upwards [M.ae_fderiv_change hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve
      σ j l hlj, ae_restrict_mem_interior] with x hx hxi hxt hψ hψj hTw
    rw [indicator_of_mem (show x ∈ M.weightPart l ∩
        chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0} from
          ⟨M.mem_weightPart hEb hxi hxt hψ, hψj⟩),
      indicator_of_mem (show holoMap (M.cover.chartChange l j) x ∈ M.weightPart j ∩
        chartPoint (M.cover.chart j) ⁻¹' {q | M.cover.psi j q ≠ 0} from ⟨hTw, hTw.2⟩)]
    exact hx hxt hψ hψj hTw

include hEb hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve in
/-- **Values near those of a test map.**  If the derivatives on a section are over the part a
factor of a function and zero elsewhere, and off the part where the cut-off function of one chart
is not zero that factor and on it the difference to a test map are small, then the class of the
test map differs from the glued derivative by little. -/
private theorem glue_single_le [FiniteDimensional ℝ P]
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    {σ : Fin M.cover.size → TR.StripSections 1 p}
    (h0 : Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL')
      M.lead M.zero) (M.base, η) (0, σ)) = 0)
    {N : Fin M.cover.size → ℝ × ℝ → Fin 1 → ℂ}
    (hN : ∀ l, ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart l →
      fderiv ℝ (TR.jetExpr (M.lead l) (M.zero l) x)
          (M.base, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
          (0, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ l) x) = N l x)
    (j : Fin M.cover.size) {Ω : Set ℂ}
    (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j) (f : continuousTests (Fin 1 → ℂ) Ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hoff : ∀ l, eLpNorm ((M.weightPart l ∩ {x | M.cover.psi j
      (chartPoint (M.cover.chart l) x) = 0}).indicator (N l)) p (volume.restrict strip) ≤
      ENNReal.ofReal c)
    (hon : eLpNorm ((M.weightPart j).indicator fun x => N j x - (f : ℂ → Fin 1 → ℂ) (toC x)) p
      (volume.restrict strip) ≤ ENNReal.ofReal c) :
    |Λ (combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f)))| ≤
      (‖Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
          (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j))‖ +
        ‖Λ.comp (combineValue (M.cover.gluing hv hL') p)‖) * c := by
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  have h1 := (congrArg Λ (fderiv_gluedMap hp hp' (r := M.cover.reading hv (M.isFrame hbd hv))
    (G := M.cover.gluing hv hL') (fun l => M.isSmoothStripCoeff l) M.isOpen_domain.1 hz
    ((0 : P × M.data.Parameter), σ))).symm.trans h0
  let A : Fin M.cover.size → Set (ℝ × ℝ) := fun l =>
    M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' {q | M.cover.psi j q ≠ 0}
  have hA : ∀ l, IsOpen (A l) := fun l =>
    ((M.cover.chart l).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hy =>
        M.mem_target (M.of_mem_offEast hy.1).1).isOpen_inter_preimage (M.isOpen_weightPart l)
      (isOpen_ne_fun (M.cover.psi j).contMDiff.continuous continuous_const)
  have he := fun l => (M.isSmoothStripCoeff l).fderiv_stripMap_ae hp hp' (hz.2 l)
    (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ))
  choose e' he' using fun l => exists_indicator (fderiv ℝ (TR.stripMap (M.lead l) (M.zero l))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ)))
    (hA l).measurableSet
  choose E' hE' using fun l => exists_indicator (fderiv ℝ (TR.stripMap (M.lead l) (M.zero l))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) l ((0 : P × M.data.Parameter), σ)))
    ((M.isOpen_weightPart l).measurableSet.diff (hA l).measurableSet)
  obtain ⟨F, hF⟩ := exists_indicator (fderiv ℝ (TR.stripMap (M.lead j) (M.zero j))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (M.base, η))
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) j ((0 : P × M.data.Parameter), σ)))
    (M.isOpen_weightPart j).measurableSet
  have hsplit := M.cover.gluing_congr hv hL' hp' (e' := e' + E') fun l => by
    filter_upwards [add_ae_indicator (he' l) (hE' l), ae_restrict_mem_interior]
      with x hx hxi hxt hψ
    exact hx (M.mem_weightPart hEb hxi hxt hψ)
  have hglue := M.glue_cutoff hv hbd hη hp hp' hδ hδr hsmall hchange hcurve hEb hK hJ h hJp hL'
    j he he' hF
  refine abs_le_of_split (Λ.comp (combineValue (M.cover.gluing hv hL') p))
    (Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
      (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j)))
    (e' := e') (E := E') ((congrArg Λ hsplit).symm.trans h1) (congrArg Λ hglue) hc (fun l => ?_) ?_
  · refine norm_le_of_eLpNorm_le ?_ hc (hoff l)
    filter_upwards [hE' l, he l, hN l] with x h1 h2 h3
    exact h1.trans (indicator_diff_eq (by simp) (fun hxw => h2.trans (h3 hxw)))
  · refine norm_le_of_eLpNorm_le (sub_ae_indicator hF (coeFn_testValue f) ?_ ?_) hc hon
    · exact Eventually.of_forall fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hh => hx (by simpa using hΩ (f.2.2.2 hh))
    · filter_upwards [he j, hN j] with x h2 h3 hxw
      exact h2.trans (h3 hxw)

include hS hSv hu hαa hβa hb hab hK hJ h hJp hp hp' hη hδ hδr hsmall hchange hcurve hSE hEb in
/-- **Parts on which the curve is constant.**  A functional that kills the derivative of the glued
equation in the sections kills the test maps over a part that covers the strip once on which the
surface projection is constant. -/
theorem eq_zero_of_constant_part [FiniteDimensional ℝ P] (K : H.structuresSplitOver V)
    (hKp : K.1 = J p₀) (hdet : 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b a))
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    (hΛσ : ∀ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
        M.zero) (M.base, η) (0, σ.1)) = 0)
    (j : Fin M.cover.size) {Ω : Set ℂ}
    (hΩ : Ω ⊆ Complex.equivRealProdCLM ⁻¹' M.weightPart j)
    (hΩS : Ω ⊆ (M.cover.chart j).invFun ⁻¹' S) (f : continuousTests (Fin 1 → ℂ) Ω) :
    Λ (combineValue (M.cover.system hv hL').glue p (Pi.single j (testValue p Ω f))) = 0 := by
  obtain ⟨hJs, hJsq, hJpos⟩ := pointStructure_facts K hb hab hdet
  obtain ⟨g, hgc, hgs, hg0, hgf⟩ := M.exists_component_preimage hv hbd hS hSv hu hβa hb hab hη hp'
    hδ hδr hsmall hSE K j hΩ hΩS f
  obtain ⟨C, hC0, hC⟩ := M.exists_component_bound hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr hsmall K
  let T := Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
    (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j))
  let G := Λ.comp (combineValue (M.cover.gluing hv hL') p)
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => le_trans ?_ (zero_add ε).ge)
  let ε' := ε / ((‖T‖ + ‖G‖) * C + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨w, hw, hwc, hwb, hR⟩ := exists_approx_constantStrip hJs hJsq hJpos hp hp'
    ((hgc.memLp_of_hasCompactSupport hgs).restrict strip) hε'
  obtain ⟨σ, hσ⟩ := M.exists_section_component hv hS hSv hu hαa hβa hb hab hbd hη hp hp' hδ hδr
    hsmall hchange hcurve hSE hEb hw hwc hwb
  have hD := M.ae_fderiv_component hv hbd hS hSv hu hβa hb hab hη hp' hδ hδr hsmall hcurve hSE hEb
    K hKp hw hσ
  let R : ℝ × ℝ → ℂ := fun x =>
    fderiv ℝ w x (1, 0) + pointStructure K.1 b a x.1 (fderiv ℝ w x (0, 1)) - g x
  have hRm : AEStronglyMeasurable R (volume.restrict strip) := by
    refine ContinuousOn.aestronglyMeasurable ?_ CR.measurableSet_strip
    have h1 := (hw.continuous_fderiv (by simp))
    exact ((h1.clm_apply continuous_const).continuousOn.add ((hJs.continuousOn.comp
      continuous_fst.continuousOn fun x hx => hx.1).clm_apply
        (h1.clm_apply continuous_const).continuousOn)).sub hgc.continuousOn
  have hbound : ∀ l (φ : ℝ × ℝ → Fin 1 → ℂ), (∀ᵐ x ∂volume.restrict strip, ‖φ x‖ ≤
      ‖(M.weightPart l ∩ chartPoint (M.cover.chart l) ⁻¹' S).indicator
        (fun x => M.componentOperator a b hv hbd η K.1 l x (R (M.componentCoord l x))) x‖) →
      eLpNorm φ p (volume.restrict strip) ≤ ENNReal.ofReal (C * ε') := fun l φ hφ => by
    refine (hC l R hRm φ hφ).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    gcongr
  refine (M.glue_single_le hv hbd hη hp hp' hδ hδr hsmall hchange hcurve hEb hK hJ h hJp hL'
    Λ (hΛσ σ) hD j hΩ f (mul_nonneg hC0 hε'.le) (fun l => hbound l _ ?_) (hbound j _ ?_)).trans ?_
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ M.weightPart l ∧ M.cover.psi j (chartPoint (M.cover.chart l) x) = 0
    swap
    · rw [indicator_of_notMem (by exact hx), norm_zero]
      exact norm_nonneg _
    rw [indicator_of_mem (show x ∈ M.weightPart l ∩ _ from hx)]
    by_cases hxS : chartPoint (M.cover.chart l) x ∈ S
    · rw [indicator_of_mem (show x ∈ M.componentDomain S l from
        ⟨(M.of_mem_offEast hx.1.1).1, hxS⟩), indicator_of_mem
        (show x ∈ M.weightPart l ∩ _ from ⟨hx.1, hxS⟩)]
      simp only [R, hg0 l x ⟨hx.1, hxS⟩ hx.2, sub_zero]
      exact le_rfl
    · rw [indicator_of_notMem fun hh => hxS hh.2, norm_zero]
      exact norm_nonneg _
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ M.weightPart j
    swap
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
    rw [indicator_of_mem hx]
    by_cases hxS : chartPoint (M.cover.chart j) x ∈ S
    · rw [indicator_of_mem (show x ∈ M.componentDomain S j from
        ⟨(M.of_mem_offEast hx.1).1, hxS⟩), indicator_of_mem
        (show x ∈ M.weightPart j ∩ _ from ⟨hx, hxS⟩), ← hgf x ⟨hx, hxS⟩, ← map_sub]
    · rw [indicator_of_notMem fun hh => hxS hh.2, image_eq_zero_of_notMem_tsupport
        (f := (f : ℂ → Fin 1 → ℂ)) fun hh => hxS (hΩS (f.2.2.2 hh)), sub_zero, norm_zero]
      exact norm_nonneg _
  · exact mul_div_succ_le (add_nonneg (norm_nonneg T) (norm_nonneg G)) hC0 hε.le

end CurveModel

end BorderedFloer.Strips
