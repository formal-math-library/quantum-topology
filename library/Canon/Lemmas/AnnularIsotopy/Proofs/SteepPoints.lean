/-
The points of an annular tangle at which its tangent is not horizontal.
-/
import Canon.Lemmas.AnnularIsotopy.Drawing
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Realized
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy

/-!
# Steep points of annular tangles

Near each of its points an annular tangle is the graph of a smooth function, over the vertical axis
if the tangent there is not horizontal, and over the horizontal axis otherwise.  Which of the two
holds can be read from any smooth curve in the tangle that runs through the point.

## Main definitions and results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.IsSteepAt`: the tangle is a graph over the vertical
  axis near the point.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.isSteepAt_or`: the other points.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.isCompact_setOf_not_isSteepAt`: they form a compact
  set.
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- Where the derivative of its equation does not vanish on vertical vectors, but on horizontal
ones, a curve is the graph of a smooth function over the horizontal axis with a critical point. -/
theorem exists_contDiff_graph_re {T : Set ℂ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℂ}
    (hp : g p = 0) (h1 : fderiv ℝ g p 1 = 0) (hI : fderiv ℝ g p Complex.I ≠ 0)
    (hT : ∀ᶠ z in 𝓝 p, z ∈ T ↔ g z = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f p.re = p.im ∧ deriv f p.re = 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ T ↔ z.im = f z.re := by
  let Φ : ℝ × ℝ → ℝ := fun v => g ⟨v.1, v.2⟩
  have hΦ : ContDiff ℝ ∞ Φ := hg.comp (contDiff_mk contDiff_fst contDiff_snd)
  have hgp : HasFDerivAt g (fderiv ℝ g p) p := (hg.differentiable (by simp) p).hasFDerivAt
  have hd : HasDerivAt (fun y => Φ (p.re, y)) (fderiv ℝ g p Complex.I) p.im := by
    have h2 : HasDerivAt (fun y : ℝ => (⟨p.re, y⟩ : ℂ)) Complex.I p.im :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt p.im
        ((hasDerivAt_const p.im p.re).prodMk (hasDerivAt_id p.im))
    exact HasFDerivAt.comp_hasDerivAt (l := g) p.im hgp h2
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, hψ0, hsol⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := p.re) (y₀ := p.im) hp (by rwa [hd.deriv]) one_pos
  refine ⟨ψ, hψ, hψ0, ?_, ?_⟩
  · have h2 : HasDerivAt (fun x : ℝ => (⟨x, ψ x⟩ : ℂ)) ⟨1, deriv ψ p.re⟩ p.re :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt p.re
        ((hasDerivAt_id p.re).prodMk (hψ.differentiable (by simp) p.re).hasDerivAt)
    have h3 : HasDerivAt (fun x : ℝ => g ⟨x, ψ x⟩) (fderiv ℝ g p ⟨1, deriv ψ p.re⟩) p.re := by
      refine HasFDerivAt.comp_hasDerivAt (l := g) p.re ?_ h2
      rw [hψ0]
      exact hgp
    have h4 : (fun x : ℝ => g ⟨x, ψ x⟩) =ᶠ[𝓝 p.re] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds p.re hε] with x hx using (hsol x hx).2.1
    have h5 := h3.unique ((hasDerivAt_const p.re (0 : ℝ)).congr_of_eventuallyEq h4)
    have h6 : (⟨1, deriv ψ p.re⟩ : ℂ) = 1 + deriv ψ p.re • Complex.I := by
      apply Complex.ext <;> simp
    rw [h6, map_add, map_smul, h1, zero_add, smul_eq_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_right hI
  · filter_upwards [hT, Complex.continuous_re.continuousAt.eventually (Metric.ball_mem_nhds _ hε),
      Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)] with z hz h2 h3
    obtain ⟨-, h4, h5⟩ := hsol z.re h2
    rw [hz]
    constructor
    · exact fun h => h5 z.im h3 h
    · intro h
      rw [← h] at h4
      exact h4

/-- The equation of a graph over the vertical axis. -/
theorem contDiff_re_sub {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z : ℂ => z.re - g z.im :=
  Complex.reCLM.contDiff.sub (hg.comp Complex.imCLM.contDiff)

/-- The equation of a graph over the vertical axis is regular in the horizontal direction. -/
theorem fderiv_re_sub_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℂ) :
    fderiv ℝ (fun z : ℂ => z.re - g z.im) p 1 = 1 :=
  Drawing.fderiv_one_eq ((contDiff_re_sub hg).differentiable (by simp) p)
    ((hasDerivAt_id' p.re).sub_const (g p.im))

variable {a b : ShadedObj}

/-- Near the point `p` the tangle is the graph of a smooth function over the vertical axis. -/
def GeometricTangle.IsSteepAt (T : GeometricTangle a b) (p : ℂ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧
    ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ z ∈ annulus a.weight b.weight ∧ z.re = g z.im

namespace GeometricTangle

variable {T : GeometricTangle a b} {p : ℂ}

/-- A point of a tangle that is not marked is inside the annulus. -/
theorem annulus_mem_nhds (hp : p ∈ T.curve) (hm : p ∉ annulusMarks a.weight b.weight) :
    annulus a.weight b.weight ∈ 𝓝 p := by
  rw [← mem_interior_iff_mem_nhds]
  by_contra hcon
  exact hm (T.inter_frontier ▸ ⟨hp, subset_closure (T.subset_annulus hp), hcon⟩)

/-- A tangle is steep at its points, or it is the graph of a function over the horizontal axis with
a critical point. -/
theorem isSteepAt_or (hp : p ∈ T.curve) : T.IsSteepAt p ∨
    p ∉ annulusMarks a.weight b.weight ∧ ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f p.re = p.im ∧
      deriv f p.re = 0 ∧ ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ z.im = f z.re := by
  by_cases hm : p ∈ annulusMarks a.weight b.weight
  · exact Or.inl (T.exists_graph hm)
  · obtain ⟨g, hg, hd, -, hT⟩ := Examples.exists_equation T hp
    have hA := annulus_mem_nhds hp hm
    have hT' : ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ g z = 0 := by
      filter_upwards [hT, hA] with z hz hzA
      rw [hz, and_iff_right hzA]
    have h0 : g p = 0 := hT'.self_of_nhds.1 hp
    by_cases h1 : fderiv ℝ g p 1 = 0
    · refine Or.inr ⟨hm, exists_contDiff_graph_re hg h0 h1 (fun hI => hd ?_) hT'⟩
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero]
      rfl
    · obtain ⟨f, hf, hfp, h⟩ := exists_contDiff_graph (isSubmersiveOnAt_im_of_scalar hp hg h1 hT')
      refine Or.inl ⟨f, hf, hfp, ?_⟩
      filter_upwards [h, hA] with z hz hzA
      rw [hz, and_iff_right hzA]

/-- A tangle is steep at the points of it near one at which it is steep. -/
theorem IsSteepAt.eventually (h : T.IsSteepAt p) : ∀ᶠ q in 𝓝 p, q ∈ T.curve → T.IsSteepAt q := by
  obtain ⟨g, hg, -, hT⟩ := h
  filter_upwards [hT.eventually_nhds] with q hq hqT
  exact ⟨g, hg, (hq.self_of_nhds.1 hqT).2.symm, hq⟩

/-- The height is regular at a steep point that is not marked. -/
theorem IsSteepAt.isSubmersiveOnAt (h : T.IsSteepAt p) (hp : p ∈ T.curve)
    (hm : p ∉ annulusMarks a.weight b.weight) :
    IsSubmersiveOnAt 1 T.curve Complex.imLm ⊤ p := by
  obtain ⟨g, hg, -, hT⟩ := h
  refine isSubmersiveOnAt_im_of_scalar hp (contDiff_re_sub hg) ?_ ?_
  · rw [fderiv_re_sub_one hg]
    exact one_ne_zero
  · filter_upwards [hT, annulus_mem_nhds hp hm] with z hz hzA
    rw [hz, and_iff_right hzA, sub_eq_zero]

/-- A tangle is steep where a curve in it has a velocity that is not horizontal. -/
theorem isSteepAt_of_curve {x y : ℝ → ℝ} {t x' y' : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hy' : y' ≠ 0) (hT : ∀ᶠ s in 𝓝 t, (⟨x s, y s⟩ : ℂ) ∈ T.curve) :
    T.IsSteepAt ⟨x t, y t⟩ := by
  refine (isSteepAt_or hT.self_of_nhds).resolve_right ?_
  rintro ⟨-, f, hf, -, hf', h⟩
  have h1 : ContinuousAt (fun s => (⟨x s, y s⟩ : ℂ)) t :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (hx.continuousAt.prodMk hy.continuousAt)
  have h2 : y =ᶠ[𝓝 t] fun s => f (x s) := by
    filter_upwards [h1.eventually h, hT] with s hs hsT using hs.1 hsT
  have h3 : HasDerivAt (fun s => f (x s)) (deriv f (x t) * x') t :=
    (hf.differentiable (by simp) (x t)).hasDerivAt.comp t hx
  have h4 := hy.unique (h3.congr_of_eventuallyEq h2)
  have h5 : deriv f (x t) = 0 := hf'
  rw [h5, zero_mul] at h4
  exact hy' h4

/-- A tangle is not steep where the graph of a smooth function with a critical point lies in it. -/
theorem not_isSteepAt_of_curve {y : ℝ → ℝ} {t : ℝ} (hy : ContDiff ℝ ∞ y) (hy' : deriv y t = 0)
    (hT : ∀ᶠ s in 𝓝 t, (⟨s, y s⟩ : ℂ) ∈ T.curve) : ¬ T.IsSteepAt ⟨t, y t⟩ := by
  rintro ⟨g, hg, -, h⟩
  have h1 := (contDiff_mk contDiff_id hy).continuous.tendsto t
  have h2 : (fun s => s) =ᶠ[𝓝 t] fun s => g (y s) := by
    filter_upwards [h1.eventually h, hT] with s hs hsT using (hs.1 hsT).2
  have h3 : HasDerivAt (fun s => g (y s)) (deriv g (y t) * deriv y t) t :=
    (hg.differentiable (by simp) (y t)).hasDerivAt.comp t
      (hy.differentiable (by simp) t).hasDerivAt
  have h4 := (hasDerivAt_id' t).unique (h3.congr_of_eventuallyEq h2)
  rw [hy', mul_zero] at h4
  exact one_ne_zero h4

/-- Where the graph of a smooth function with a critical point lies in the tangle, it is the
tangle. -/
theorem eventually_mem_iff_of_curve {y : ℝ → ℝ} {t : ℝ} (hy : ContDiff ℝ ∞ y) (hy' : deriv y t = 0)
    (hT : ∀ᶠ s in 𝓝 t, (⟨s, y s⟩ : ℂ) ∈ T.curve) :
    ∀ᶠ z in 𝓝 (⟨t, y t⟩ : ℂ), z ∈ T.curve ↔ z.im = y z.re := by
  obtain ⟨-, f, hf, -, -, h⟩ :=
    (isSteepAt_or hT.self_of_nhds).resolve_left (not_isSteepAt_of_curve hy hy' hT)
  have h1 := (contDiff_mk contDiff_id hy).continuous.tendsto t
  have h2 : ∀ᶠ s in 𝓝 t, y s = f s := by
    filter_upwards [h1.eventually h, hT] with s hs hsT using hs.1 hsT
  filter_upwards [h, Complex.continuous_re.continuousAt.eventually h2] with z hz hz'
  rw [hz, hz']

variable (T)

/-- The points of a tangle at which it is not steep form a compact set. -/
theorem isCompact_setOf_not_isSteepAt : IsCompact {p ∈ T.curve | ¬ T.IsSteepAt p} := by
  refine T.isCompact.of_isClosed_subset ?_ fun p hp => hp.1
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases hpT : p ∈ T.curve
  · have h1 : T.IsSteepAt p := by_contra fun h => hp ⟨hpT, h⟩
    filter_upwards [h1.eventually] with q hq hqT
    exact hqT.2 (hq hqT.1)
  · filter_upwards [T.isCompact.isClosed.isOpen_compl.mem_nhds hpT] with q hq hqT
    exact hq hqT.1

end GeometricTangle

end ComparisonTheorems.AnnularIsotopy
