/-
Solutions of the equation of a path of structures in the coordinate of the strip.
-/
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves

/-!
# Solutions in the coordinate of the strip

Over the regular values of its projection a curve in a surface times the strip is a map `g` of a
region of the strip with `∂g/∂t = J_s ∂g/∂s`.  Two such maps with the same value at a point agree
near it or at no other nearby point, and a change of parameter between two of them that keeps
`s` is a translation.

## Main results

* `CauchyTransform.IsSurfaceCurveOn.eventually_eq_of_frequently_eq`: unique continuation.
* `CauchyTransform.IsSurfaceCurveOn.exists_eventually_translation`: changes of parameter.
* `CauchyTransform.IsSurfaceCurveOn.eqOn_const`: constant near a point, so everywhere.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Complex Function HeegaardFloer

noncomputable section

namespace CauchyTransform

/-- Two curves of one field with the same value at a point agree near it or at no other nearby
point. -/
theorem eventually_eq_or_eventually_ne_of_curves {J : ℂ × ℂ → ℂ →L[ℝ] ℂ} {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : IsCurveAt J f₁ z₀) (h₂ : IsCurveAt J f₂ z₀) (he : f₁ z₀ = f₂ z₀) :
    (∀ᶠ z in 𝓝 z₀, f₁ z = f₂ z) ∨ ∀ᶠ z in 𝓝[≠] z₀, f₁ z ≠ f₂ z := by
  obtain ⟨K, T, hT, hK⟩ :=
    (h₁.field.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have hT₁ : ∀ᶠ z in 𝓝 z₀, (z, f₁ z) ∈ T :=
    (continuousAt_id.prodMk h₁.smooth.continuousAt).eventually hT
  have hT₂ : ∀ᶠ z in 𝓝 z₀, (z, f₂ z) ∈ T :=
    (continuousAt_id.prodMk h₂.smooth.continuousAt).eventually (by rw [he] at hT; exact hT)
  have hb : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ f₂ z 1‖ ≤ ‖fderiv ℝ f₂ z₀ 1‖ + 1 :=
    (((h₂.smooth.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const).continuousAt.norm
      |>.eventually_lt continuousAt_const (lt_add_one _)).mono fun z hz => hz.le
  have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (fun z => f₁ z - f₂ z) z := by
    filter_upwards [h₁.smooth.eventually (by simp), h₂.smooth.eventually (by simp)] with z a b
    exact (a.of_le (by norm_num)).sub (b.of_le (by norm_num))
  have heq : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ (fun z => f₁ z - f₂ z) z I -
      J (z, f₁ z) (fderiv ℝ (fun z => f₁ z - f₂ z) z 1)‖ ≤
        (K * (‖fderiv ℝ f₂ z₀ 1‖ + 1)) * ‖f₁ z - f₂ z‖ := by
    filter_upwards [h₁.equation, h₂.equation, hT₁, hT₂, hb, h₁.smooth.eventually (by simp),
      h₂.smooth.eventually (by simp)] with z e₁ e₂ t₁ t₂ bz d₁ d₂
    rw [fderiv_fun_sub (d₁.differentiableAt (by norm_num)) (d₂.differentiableAt (by norm_num))]
    simp only [sub_apply, map_sub, e₁, e₂]
    rw [show ∀ a b c : ℂ, a - b - (a - c) = c - b from fun a b c => by ring,
      ← sub_apply]
    refine ((J (z, f₁ z) - J (z, f₂ z)).le_opNorm _).trans ?_
    refine (mul_le_mul (hK.norm_sub_le t₁ t₂) bz (norm_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, norm_nonneg, max_eq_right]
    ring
  exact (eventually_eq_zero_or_ne_zero_of_field h₁.contDiffAt_field h₁.sq_field h₁.positive hv
    heq).imp (fun h => h.mono fun z hz => sub_eq_zero.1 hz)
      fun h => h.mono fun z hz e => hz (sub_eq_zero.2 e)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {g g' : ℂ → S} {s s' : Set ℂ} {z₀ : ℂ}

namespace IsSurfaceCurveOn

/-- Maps in the coordinate of the strip that agree at points accumulating at a point agree near
it. -/
theorem eventually_eq_of_frequently_eq (h : IsSurfaceCurveOn J g id s)
    (h' : IsSurfaceCurveOn J g' id s') (hz : z₀ ∈ s) (hz' : z₀ ∈ s') (he : g z₀ = g' z₀)
    (hfr : ∃ᶠ z in 𝓝[≠] z₀, g z = g' z) : ∀ᶠ z in 𝓝 z₀, g z = g' z := by
  have hc := isCurveAt_chart h hz
  have hc' := isCurveAt_chart h' hz'
  rw [← he] at hc'
  set φ := chartAt ℂ (g z₀)
  have hs : ∀ᶠ z in 𝓝 z₀, g z ∈ φ.source ∧ g' z ∈ φ.source :=
    ((h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hz)).eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ _))).and
    ((h'.smooth.continuousOn.continuousAt (h'.isOpen.mem_nhds hz')).eventually
      (φ.open_source.mem_nhds (he ▸ mem_chart_source ℂ _)))
  rcases eventually_eq_or_eventually_ne_of_curves hc hc' (congrArg φ he) with h1 | h1
  · filter_upwards [h1, hs] with z hz hzs using φ.injOn hzs.1 hzs.2 hz
  · obtain ⟨z, hz1, hz2⟩ := (hfr.and_eventually h1).exists
    exact absurd (congrArg φ hz1) hz2

/-- Near a point at which the fibres are discrete the derivative is bijective at the other
points, read in the chart at the value. -/
theorem eventually_bijective (h : IsSurfaceCurveOn J g id s) (hz : z₀ ∈ s)
    (hne : ¬∀ᶠ z in 𝓝 z₀, g z = g z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, Bijective (fderiv ℝ (chartAt ℂ (g z₀) ∘ g) z) := by
  refine eventually_regular (isCurveAt_chart h hz) fun hc => hne ?_
  filter_upwards [hc, (h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hz)).eventually
    ((chartAt ℂ (g z₀)).open_source.mem_nhds (mem_chart_source ℂ _))] with z h1 h2
  exact (chartAt ℂ (g z₀)).injOn h2 (mem_chart_source ℂ _) h1

/-- **Changes of parameter keeping the first coordinate are translations.** -/
theorem exists_eventually_translation (h : IsSurfaceCurveOn J g id s)
    (h' : IsSurfaceCurveOn J g' id s') {φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty)
    (hOs : O ⊆ s) (hinj : InjOn g O) (hφ : ContinuousOn φ O) (hφs : MapsTo φ O s')
    (heq : ∀ z ∈ O, g' (φ z) = g z) (hre : ∀ z ∈ O, (φ z).re = z.re) :
    ∃ w ∈ O, ∃ r : ℝ, ∀ᶠ z in 𝓝 w, φ z = z + r * I := by
  obtain ⟨z₁, hz₁⟩ := hne
  have hz₁s := hOs hz₁
  have hs' := hφs hz₁
  set ψ := chartAt ℂ (g z₁)
  have hc := isCurveAt_chart h hz₁s
  have hc' := isCurveAt_chart h' hs'
  rw [heq z₁ hz₁] at hc'
  have hφc : ∀ z ∈ O, ContinuousAt φ z := fun z hz => hφ.continuousAt (hO.mem_nhds hz)
  have hne' : ¬∀ᶠ z in 𝓝 (φ z₁), g' z = g' (φ z₁) := by
    intro hcon
    have h1 : ∀ᶠ z in 𝓝[≠] z₁, z ∈ O ∧ g z = g z₁ := by
      refine nhdsWithin_le_nhds ((eventually_mem_set.2 (hO.mem_nhds hz₁)).and ?_)
      filter_upwards [(hφc z₁ hz₁).eventually hcon, hO.mem_nhds hz₁] with z hz hzO
      rw [← heq z hzO, hz, heq z₁ hz₁]
    obtain ⟨z, ⟨hzO, hzg⟩, hne⟩ := (h1.and (eventually_mem_nhdsWithin (s := {z₁}ᶜ))).exists
    exact hne (hinj hzO hz₁ hzg)
  have hreg := h'.eventually_bijective hs' hne'
  rw [heq z₁ hz₁] at hreg
  -- the conditions near the point
  have hto : Tendsto φ (𝓝[≠] z₁) (𝓝[≠] φ z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hφc z₁ hz₁).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hz₁), self_mem_nhdsWithin] with z hz hne he
    exact hne (hinj hz hz₁ (by rw [← heq z hz, ← heq z₁ hz₁, mem_singleton_iff.1 he]))
  have hev : ∀ᶠ z in 𝓝[≠] z₁, z ∈ O ∧ Bijective (fderiv ℝ (ψ ∘ g') (φ z)) ∧
      fderiv ℝ (ψ ∘ g) z I = PathCoefficients.coefficients J (g z₁)
        (z.re, ψ (g z)) (fderiv ℝ (ψ ∘ g) z 1) ∧
      fderiv ℝ (ψ ∘ g') (φ z) I = PathCoefficients.coefficients J (g z₁)
        ((φ z).re, ψ (g' (φ z))) (fderiv ℝ (ψ ∘ g') (φ z) 1) ∧
      (∀ a, PathCoefficients.coefficients J (g z₁) (z.re, ψ (g z))
        (PathCoefficients.coefficients J (g z₁) (z.re, ψ (g z)) a) = -a) ∧
      ContDiffAt ℝ 3 (ψ ∘ g) z ∧ ContDiffAt ℝ 3 (ψ ∘ g') (φ z) := by
    refine ((eventually_mem_set.2 (nhdsWithin_le_nhds (hO.mem_nhds hz₁))).and
      ((hto.eventually hreg).and ?_))
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hc.equation, (hφc z₁ hz₁).eventually hc'.equation, hc.sq_field,
      hc.smooth.eventually (by simp), (hφc z₁ hz₁).eventually (hc'.smooth.eventually (by simp))]
      with z a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨z₂, hz₂, hz₂n⟩ := ((eventually_mem_set.2 (nhdsWithin_le_nhds (ball_mem_nhds z₁ hε))).and
    (eventually_mem_nhdsWithin (a := z₁) (s := {z₁}ᶜ))).exists
  have hP : IsOpen (ball z₁ ε \ {z₁}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hP z₂ ⟨hz₂, hz₂n⟩
  have hder : ∀ z ∈ ball z₂ δ, HasFDerivAt (fun z => φ z - z) (0 : ℂ →L[ℝ] ℂ) z := by
    intro z hz
    obtain ⟨hzO, hbij, he, he', hsq, hd, hd'⟩ := hball (hδs hz)
    have hgz : ψ (g' (φ z)) = ψ (g z) := congrArg ψ (heq z hzO)
    rw [hre z hzO, hgz] at he'
    set A := PathCoefficients.coefficients J (g z₁) (z.re, ψ (g z))
    set L : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ (ψ ∘ g') (φ z)).toLinearMap hbij).toContinuousLinearEquiv
    have hst : HasStrictFDerivAt (ψ ∘ g') (L : ℂ →L[ℝ] ℂ) (φ z) :=
      (hd'.hasStrictFDerivAt (by norm_num)).congr_fderiv (by ext; rfl)
    set inv := hst.localInverse (ψ ∘ g') L (φ z)
    have hinv : φ =ᶠ[𝓝 z] inv ∘ (ψ ∘ g) := by
      filter_upwards [(hφc z hzO).eventually hst.eventually_left_inverse, hO.mem_nhds hzO]
        with a ha haO
      rw [Function.comp_apply, Function.comp_apply, ← heq a haO]
      exact ha.symm
    have hinv' : HasFDerivAt inv (L.symm : ℂ →L[ℝ] ℂ) ((ψ ∘ g') (φ z)) :=
      hst.to_localInverse.hasFDerivAt
    have hψd : HasFDerivAt φ ((L.symm : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (ψ ∘ g) z)) z :=
      (HasFDerivAt.comp z (by rwa [Function.comp_apply, hgz] at hinv')
        (hd.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hinv
    set D := (L.symm : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (ψ ∘ g) z)
    have hLD : ∀ a, fderiv ℝ (ψ ∘ g') (φ z) (D a) = fderiv ℝ (ψ ∘ g) z a := fun a =>
      L.apply_symm_apply _
    have hlin : ∀ a : ℂ, fderiv ℝ (ψ ∘ g') (φ z) (I * a) = A (fderiv ℝ (ψ ∘ g') (φ z) a) := by
      intro a
      set F := fderiv ℝ (ψ ∘ g') (φ z)
      have h1 : I * a = a.re • I + a.im • (-1 : ℂ) := Complex.ext (by simp) (by simp)
      conv_rhs => rw [show a = a.re • (1 : ℂ) + a.im • I from by
        simp [Complex.real_smul, Complex.re_add_im]]
      rw [h1, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, map_neg, he', hsq]
    have hI : D I = I * D 1 := hbij.1 (by rw [hlin, hLD, hLD]; exact he)
    have hsub : HasFDerivAt (fun z => φ z - z) (D - ContinuousLinearMap.id ℝ ℂ) z :=
      hψd.sub (hasFDerivAt_id z)
    have hre0 : HasFDerivAt (fun z => (φ z - z).re)
        (reCLM.comp (D - ContinuousLinearMap.id ℝ ℂ)) z := reCLM.hasFDerivAt.comp z hsub
    have hz0 : (fun z => (φ z - z).re) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hO.mem_nhds hzO] with a ha
      simp [hre a ha]
    have h0 := hre0.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hz0)
    have h1 := DFunLike.congr_fun h0 (1 : ℂ)
    have h2 := DFunLike.congr_fun h0 I
    simp [hI] at h1 h2
    refine hsub.congr_fderiv ?_
    have hD1 : D 1 = 1 := Complex.ext (by simp; linarith) (by simp; linarith)
    ext a
    rw [sub_apply, zero_apply, ContinuousLinearMap.id_apply,
      show a = a.re • (1 : ℂ) + a.im • I from by simp [Complex.real_smul, Complex.re_add_im],
      map_add, map_smul, map_smul, hI, hD1]
    simp
  have hz₂O : z₂ ∈ O := (hball ⟨hz₂, hz₂n⟩).1
  refine ⟨z₂, hz₂O, (φ z₂ - z₂).im, ?_⟩
  filter_upwards [ball_mem_nhds z₂ hδ] with z hz
  have hconst : φ z - z = φ z₂ - z₂ :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₂ δ).isPreconnected
      (fun a ha => (hder a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (hder a ha).fderiv) hz (mem_ball_self hδ)
  rw [← sub_eq_iff_eq_add', hconst]
  exact Complex.ext (by simp [hre z₂ hz₂O]) (by simp)

/-- A curve on a connected region that is constant near a point is constant. -/
theorem eqOn_const {W : ℂ → ℂ} (h : IsSurfaceCurveOn J g W s) (hc : IsPreconnected s)
    (hz : z₀ ∈ s) {a : S} [T1Space S] (hev : ∀ᶠ z in 𝓝 z₀, g z = a) : EqOn g (fun _ => a) s := by
  set G := {z | ∀ᶠ w in 𝓝 z, g w = a}
  suffices s ⊆ G from fun z hzs => (this hzs).self_of_nhds
  refine hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z₀, hz, hev⟩ ?_
  rintro w ⟨hw, hws⟩
  have hwa : g w = a := by
    have hcw : ContinuousAt g w := h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hws)
    by_contra hne
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff_nhds.1 hw _ (hcw (isOpen_compl_singleton.mem_nhds hne))
    exact hy hyG.self_of_nhds
  rcases surface_trichotomy h hws with h1 | ⟨h1, -, -⟩
  · exact h1.mono fun y hy => hy.trans hwa
  · obtain ⟨y, hy, hyG⟩ := mem_closure_iff_nhds.1 hw _ (eventually_nhdsWithin_iff.1 h1)
    by_cases hyw : y = w
    · exact hyw ▸ hyG
    · exact absurd (hyG.self_of_nhds.trans hwa.symm) (hy hyw)

end IsSurfaceCurveOn

end CauchyTransform
