import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Models.RiemannSphereOnePoint
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
Tests for `RiemannSurface.order`, the order of a function at a point of a Riemann surface, for
`RiemannSurface.Biholomorph`, isomorphisms of Riemann surfaces, and for `HolomorphicAtlas`.
-/

namespace RiemannSurface.Sanity

open scoped Manifold ContDiff Topology
open Filter Set

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A change of charts of the maximal atlas is analytic at the image of a common point. -/
theorem analyticAt_transition [RiemannSurface X] {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {Q : X} (hQ : Q ∈ e.source) (hQ' : Q ∈ e'.source) :
    AnalyticAt ℂ (e' ∘ e.symm) (e Q) := by
  have h0 : ContDiffOn ℂ ω (𝓘(ℂ) ∘ (e.symm ≫ₕ e') ∘ 𝓘(ℂ).symm)
      (𝓘(ℂ).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range 𝓘(ℂ)) :=
    (IsManifold.compatible_of_mem_maximalAtlas he he').1
  have h : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa using h0
  have hmem : e Q ∈ (e.symm ≫ₕ e').source := by
    simp [hQ, hQ', e.map_source hQ]
  have hd : DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    h.differentiableOn (by simp)
  have := hd.analyticAt ((e.symm ≫ₕ e').open_source.mem_nhds hmem)
  simpa using this

/-- A change of charts of the maximal atlas has non-zero derivative at the image of a common
point. -/
theorem deriv_transition_ne_zero [RiemannSurface X] {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {Q : X} (hQ : Q ∈ e.source) (hQ' : Q ∈ e'.source) :
    deriv (e' ∘ e.symm) (e Q) ≠ 0 := by
  have ht := analyticAt_transition he he' hQ hQ'
  have hs := analyticAt_transition he' he hQ' hQ
  have hpt : (e' ∘ e.symm) (e Q) = e' Q := by simp [e.left_inv hQ]
  rw [← hpt] at hs
  have hev : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e Q)] id := by
    have hmem : e Q ∈ (e.symm ≫ₕ e').source := by
      simp [hQ, hQ', e.map_source hQ]
    filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hmem] with z hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hz
    simp [e'.left_inv hz.2, e.right_inv hz.1]
  have h1 : deriv ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) (e Q) = 1 := by
    rw [hev.deriv_eq, deriv_id]
  rw [deriv_comp _ hs.differentiableAt ht.differentiableAt] at h1
  exact right_ne_zero_of_mul_eq_one h1

end RiemannSurface.Sanity

namespace RiemannSurface

open scoped Manifold ContDiff Topology
open Filter Set
open RiemannSurface.Sanity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The order does not depend on the chart: any chart of the maximal atlas around `P` computes
it. -/
theorem order_eq_meromorphicOrderAt_of_mem_maximalAtlas [RiemannSurface X] (f : X → ℂ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {P : X}
    (hP : P ∈ e.source) :
    order f P = meromorphicOrderAt (f ∘ e.symm) (e P) := by
  have hc : chartAt ℂ P ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas P
  have hPc : P ∈ (chartAt ℂ P).source := mem_chart_source ℂ P
  have hev : f ∘ (chartAt ℂ P).symm =ᶠ[𝓝 (chartAt ℂ P P)]
      (f ∘ e.symm) ∘ (e ∘ (chartAt ℂ P).symm) := by
    have hmem : chartAt ℂ P P ∈ ((chartAt ℂ P).symm ≫ₕ e).source := by
      simp [hP, hPc, (chartAt ℂ P).map_source hPc]
    filter_upwards [((chartAt ℂ P).symm ≫ₕ e).open_source.mem_nhds hmem] with z hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hz
    simp [e.left_inv hz.2]
  have hpt : (e ∘ (chartAt ℂ P).symm) (chartAt ℂ P P) = e P := by
    simp [(chartAt ℂ P).left_inv hPc]
  show meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P) = _
  rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_transition hc he hPc hP)
      (deriv_transition_ne_zero hc he hPc hP), hpt]

/-- The three cases of the definition at once: if in a chart `e` around `P` the function is
`(w - e P) ^ m` times a function that is analytic and non-zero at `e P`, its order at `P` is `m`:
a zero of order `m` for `m > 0`, a pole of order `-m` for `m < 0`, neither for `m = 0`. -/
theorem order_eq_of_local_form [RiemannSurface X] {f : X → ℂ}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {P : X}
    (hP : P ∈ e.source) {m : ℤ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (e P)) (hgP : g (e P) ≠ 0)
    (hfg : ∀ᶠ w in 𝓝[≠] (e P), f (e.symm w) = (w - e P) ^ m * g w) :
    order f P = m := by
  rw [order_eq_meromorphicOrderAt_of_mem_maximalAtlas f he hP]
  have hmer : _root_.MeromorphicAt (f ∘ e.symm) (e P) := by
    have h1 : _root_.MeromorphicAt (fun w => (w - e P) ^ m * g w) (e P) :=
      (((MeromorphicAt.id (e P)).sub (MeromorphicAt.const (e P) (e P))).zpow m).mul
        hg.meromorphicAt
    exact h1.congr (hfg.mono fun w hw => hw.symm)
  exact (meromorphicOrderAt_eq_int_iff hmer).2 ⟨g, hg, hgP, by simpa [smul_eq_mul] using hfg⟩

/-- On the complex plane, charted by the identity, the order is the order of a meromorphic
function of one complex variable. -/
theorem order_complex (f : ℂ → ℂ) (P : ℂ) : order f P = meromorphicOrderAt f P := by
  simp [order, chartAt_self_eq]

/-- Values on the plane: `(z - a) ^ n` has order `n` at `a`, for every integer `n`; so a zero of
order `m` counts `m` and a pole of order `m` counts `-m`. -/
theorem order_sub_zpow (a : ℂ) (n : ℤ) : order (fun z : ℂ => (z - a) ^ n) a = n := by
  refine order_eq_of_local_form (e := OpenPartialHomeomorph.refl ℂ) (g := fun _ => 1)
    (IsManifold.subset_maximalAtlas (by simp)) (by simp) analyticAt_const one_ne_zero ?_
  simp

/-- A simple zero has order `1`. -/
theorem order_id_zero : order (fun z : ℂ => z) 0 = 1 := by
  simpa using order_sub_zpow 0 1

/-- A simple pole has order `-1`. -/
theorem order_inv_zero : order (fun z : ℂ => z⁻¹) 0 = -1 := by
  simpa using order_sub_zpow 0 (-1)

/-- A double pole has order `-2`. -/
theorem order_inv_sq_one : order (fun z : ℂ => ((z - 1) ^ 2)⁻¹) 1 = -2 := by
  have h := order_sub_zpow 1 (-2)
  simpa [zpow_neg] using h

/-- Where the function is holomorphic and non-zero its order is `0`. -/
theorem order_id_one : order (fun z : ℂ => z) 1 = 0 := by
  rw [order_complex]
  have h : AnalyticAt ℂ (fun z : ℂ => z) 1 := analyticAt_id
  rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.2 one_ne_zero]
  rfl

/-- Outside the source's domain: the zero function has order `⊤` everywhere. -/
theorem order_zero_fun [RiemannSurface X] (P : X) : order (fun _ : X => (0 : ℂ)) P = ⊤ := by
  rw [order, meromorphicOrderAt_eq_top_iff]
  exact Eventually.of_forall fun _ => rfl

/-- The order of a product of functions meromorphic at `P` is the sum of the orders. -/
theorem order_mul [RiemannSurface X] {f g : X → ℂ} {P : X} (hf : MeromorphicAt f P)
    (hg : MeromorphicAt g P) : order (f * g) P = order f P + order g P :=
  meromorphicOrderAt_mul hf hg

/-- On a connected Riemann surface a function meromorphic everywhere whose order is finite at
one point has finite order at every point: each point is a zero, a pole or neither. -/
theorem order_ne_top_of_exists_ne_top [RiemannSurface X] [ConnectedSpace X] {f : X → ℂ}
    (hf : MeromorphicOn f univ) (hQ : ∃ Q, order f Q ≠ ⊤) (P : X) : order f P ≠ ⊤ := by
  have hloc : ∀ P : X, ∀ᶠ Q in 𝓝 P, order f Q =
      meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P Q) := by
    intro P
    filter_upwards [(chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P)] with Q hQ
    exact order_eq_meromorphicOrderAt_of_mem_maximalAtlas f (IsManifold.chart_mem_maximalAtlas P) hQ
  have hS : IsOpen {Q : X | order f Q = ⊤} := by
    refine isOpen_iff_mem_nhds.2 fun P hP => ?_
    have hP' : meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P) = ⊤ := hP
    have h0 := eventually_nhdsWithin_iff.1 (meromorphicOrderAt_eq_top_iff.1 hP')
    have hy : ∀ᶠ y in 𝓝 (chartAt ℂ P P),
        meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) y = ⊤ := by
      filter_upwards [h0.eventually_nhds] with y hy
      by_cases hyc : y = chartAt ℂ P P
      · rw [hyc]
        exact hP'
      · rw [meromorphicOrderAt_eq_top_iff]
        apply eventually_nhdsWithin_of_eventually_nhds
        filter_upwards [hy, eventually_ne_nhds hyc] with z hz hzc
        exact hz hzc
    filter_upwards [hloc P,
      ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P)).eventually hy] with Q hQ hQ'
    show order f Q = ⊤
    rw [hQ, hQ']
  have hT : IsOpen {Q : X | order f Q = ⊤}ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun P hP => ?_
    have hP' : meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P) ≠ ⊤ := hP
    have hmer : _root_.MeromorphicAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P) :=
      hf P (mem_univ P)
    have h0 := eventually_nhdsWithin_iff.1
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmer).1 hP')
    have hy : ∀ᶠ y in 𝓝 (chartAt ℂ P P),
        meromorphicOrderAt (f ∘ (chartAt ℂ P).symm) y ≠ ⊤ := by
      filter_upwards [h0.eventually_nhds] with y hy
      by_cases hyc : y = chartAt ℂ P P
      · rw [hyc]
        exact hP'
      · intro htop
        have hz := meromorphicOrderAt_eq_top_iff.1 htop
        have hne : ∀ᶠ z in 𝓝[≠] y, (f ∘ (chartAt ℂ P).symm) z ≠ 0 := by
          apply eventually_nhdsWithin_of_eventually_nhds
          filter_upwards [hy, eventually_ne_nhds hyc] with z hz hzc
          exact hz hzc
        obtain ⟨z, hz1, hz2⟩ := (hz.and hne).exists
        exact hz2 hz1
    filter_upwards [hloc P,
      ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P)).eventually hy] with Q hQ hQ'
    show order f Q ≠ ⊤
    rw [hQ]
    exact hQ'
  have hclopen : IsClopen {Q : X | order f Q = ⊤} :=
    ⟨isOpen_compl_iff.1 hT, hS⟩
  rcases isClopen_iff.1 hclopen with h | h
  · intro hP
    have : P ∈ {Q : X | order f Q = ⊤} := hP
    rw [h] at this
    exact this
  · obtain ⟨Q, hQ⟩ := hQ
    exact absurd (h ▸ mem_univ Q : Q ∈ {Q : X | order f Q = ⊤}) hQ

section Sphere

open Canon.Models.RiemannSphereOnePoint OnePoint

/-- The coordinate `z` on the Riemann sphere `ℂ ∪ {∞}`, a meromorphic function with a simple zero
at `0` and a simple pole at `∞`; its value at `∞` is set to `0` and plays no role. -/
def sphereCoord (x : OnePoint ℂ) : ℂ := x.elim 0 id

/-- The Riemann sphere is a compact connected Riemann surface, as in the source. -/
theorem sphere_compact_connected :
    CompactSpace (OnePoint ℂ) ∧ ConnectedSpace (OnePoint ℂ) ∧ RiemannSurface (OnePoint ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- On the sphere, `z` has a zero of order `1` at `0`. -/
theorem order_sphereCoord_zero : order sphereCoord ((0 : ℂ) : OnePoint ℂ) = 1 := by
  have h : order sphereCoord ((0 : ℂ) : OnePoint ℂ) = meromorphicOrderAt (fun w : ℂ => w) 0 := by
    show meromorphicOrderAt (sphereCoord ∘ chartZero.symm) (chartZero ((0 : ℂ) : OnePoint ℂ)) = _
    rw [chartZero_coe]
    rfl
  rw [h]
  exact meromorphicOrderAt_id

/-- On the sphere, `z` has a pole of order `1` at `∞`: its order there is `-1`. -/
theorem order_sphereCoord_infty : order sphereCoord (∞ : OnePoint ℂ) = -1 := by
  have h : order sphereCoord (∞ : OnePoint ℂ) =
      meromorphicOrderAt (fun w : ℂ => sphereCoord (sphereInv (w : OnePoint ℂ))) 0 := by
    show meromorphicOrderAt (sphereCoord ∘ chartInfty.symm) (chartInfty (∞ : OnePoint ℂ)) = _
    rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
    rfl
  rw [h]
  have hev : (fun w : ℂ => sphereCoord (sphereInv (w : OnePoint ℂ))) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w => w⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [sphereInv_coe_of_ne hw]
    rfl
  rw [meromorphicOrderAt_congr hev]
  have hmer : _root_.MeromorphicAt (fun w : ℂ => w⁻¹) 0 := (MeromorphicAt.id (0 : ℂ)).inv
  refine (meromorphicOrderAt_eq_int_iff hmer).2 ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
  filter_upwards with w
  simp

/-- On the sphere, `z` has neither a zero nor a pole at a finite point `a ≠ 0`. -/
theorem order_sphereCoord_coe {a : ℂ} (ha : a ≠ 0) : order sphereCoord (a : OnePoint ℂ) = 0 := by
  have h : order sphereCoord (a : OnePoint ℂ) = meromorphicOrderAt (fun w : ℂ => w) a := by
    show meromorphicOrderAt (sphereCoord ∘ chartZero.symm) (chartZero (a : OnePoint ℂ)) = _
    rw [chartZero_coe]
    rfl
  rw [h]
  have han : AnalyticAt ℂ (fun w : ℂ => w) a := analyticAt_id
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.2 ha]
  rfl

/-- The zero and the pole of `z` on the sphere cancel: its orders add up to `0`. -/
theorem order_sphereCoord_zero_add_infty :
    order sphereCoord ((0 : ℂ) : OnePoint ℂ) + order sphereCoord (∞ : OnePoint ℂ) = 0 := by
  rw [order_sphereCoord_zero, order_sphereCoord_infty]
  rfl

end Sphere

end RiemannSurface

/-! ### The two values outside the source's domain -/

namespace RiemannSurface

open scoped Manifold ContDiff Topology
open Filter Set

/-- Outside the source's domain: a function which is not meromorphic at `P` has order `0` at
`P`. -/
theorem order_eq_zero_of_not_meromorphicAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {f : X → ℂ} {P : X} (hf : ¬ MeromorphicAt f P) : order f P = 0 :=
  meromorphicOrderAt_of_not_meromorphicAt hf

/-- A function which is not meromorphic at a point: the function on the plane which is `1` on
the real axis and `0` elsewhere vanishes at points arbitrarily close to `0` and is non-zero at
others, so it is not meromorphic at `0`; its order at `0` is `0`. -/
theorem order_indicator_real_axis :
    ¬ MeromorphicAt (fun z : ℂ => if z.im = 0 then (1 : ℂ) else 0) (0 : ℂ) ∧
      order (fun z : ℂ => if z.im = 0 then (1 : ℂ) else 0) 0 = 0 := by
  have key : ∀ c : ℂ, c ≠ 0 →
      Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * c) atTop (𝓝[≠] (0 : ℂ)) := by
    intro c hc
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp h1
      have h3 := h2.mul_const c
      rwa [Complex.ofReal_zero, zero_mul] at h3
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') hc
  have hre : ∃ᶠ z in 𝓝[≠] (0 : ℂ), z.im = 0 :=
    (key 1 one_ne_zero).frequently (Eventually.of_forall fun n => by
      rw [mul_one, Complex.ofReal_im]).frequently
  have him : ∃ᶠ z in 𝓝[≠] (0 : ℂ), z.im ≠ 0 :=
    (key Complex.I Complex.I_ne_zero).frequently (Eventually.of_forall fun n => by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact hpos.ne').frequently
  have hnot : ¬ _root_.MeromorphicAt (fun z : ℂ => if z.im = 0 then (1 : ℂ) else 0) (0 : ℂ) := by
    intro h
    rcases h.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · obtain ⟨z, hz, hz0⟩ := (hre.and_eventually h0).exists
      rw [if_pos hz] at hz0
      exact one_ne_zero hz0
    · obtain ⟨z, hz, hz1⟩ := (him.and_eventually h1).exists
      exact hz1 (if_neg hz)
  exact ⟨fun h => hnot (by simpa [MeromorphicAt, chartAt_self_eq] using h),
    (order_complex _ _).trans (meromorphicOrderAt_of_not_meromorphicAt hnot)⟩

/-- Outside the source's domain: a function which vanishes on a neighbourhood of `P` has order
`⊤` at `P`, whatever it is elsewhere.  The function on the plane which is `0` on the open unit
disc and `1` outside it is not the zero function, and its order at `0` is `⊤`. -/
theorem order_indicator_compl_ball :
    order (fun z : ℂ => if ‖z‖ < 1 then (0 : ℂ) else 1) 0 = ⊤ ∧
      (fun z : ℂ => if ‖z‖ < 1 then (0 : ℂ) else 1) 2 = 1 := by
  refine ⟨?_, if_neg (by norm_num)⟩
  rw [order_complex, meromorphicOrderAt_eq_top_iff]
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact mem_ball_zero_iff.1 hz
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun z hz => if_pos hz

end RiemannSurface

/-! ### Biholomorphisms -/

namespace RiemannSurface.BiholomorphSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Function Set

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]

/-- A biholomorphism is determined by its map. -/
theorem biholomorph_ext {e e' : Biholomorph X Y} (h : ∀ x, e.toEquiv x = e'.toEquiv x) :
    e = e' := by
  obtain ⟨e, _, _⟩ := e
  obtain ⟨e', _, _⟩ := e'
  obtain rfl : e = e' := Equiv.ext h
  rfl

/-- Being isomorphic is reflexive: the identity is an isomorphism. -/
theorem exists_biholomorph_id : ∃ e : Biholomorph X X, ∀ x, e.toEquiv x = x :=
  ⟨⟨Equiv.refl X, mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem exists_biholomorph_symm (e : Biholomorph X Y) :
    ∃ e' : Biholomorph Y X, ∀ x, e'.toEquiv (e.toEquiv x) = x :=
  ⟨⟨e.toEquiv.symm, e.mdifferentiable_invFun, e.mdifferentiable_toFun⟩,
    e.toEquiv.symm_apply_apply⟩

/-- The composite of two isomorphisms is an isomorphism. -/
theorem exists_biholomorph_comp (e : Biholomorph X Y) (e' : Biholomorph Y Z) :
    ∃ e'' : Biholomorph X Z, ∀ x, e''.toEquiv x = e'.toEquiv (e.toEquiv x) :=
  ⟨⟨e.toEquiv.trans e'.toEquiv, e'.mdifferentiable_toFun.comp e.mdifferentiable_toFun,
    e.mdifferentiable_invFun.comp e'.mdifferentiable_invFun⟩, fun _ => rfl⟩

/-- An isomorphism is continuous in both directions. -/
theorem continuous_biholomorph (e : Biholomorph X Y) :
    Continuous e.toEquiv ∧ Continuous e.toEquiv.symm :=
  ⟨e.mdifferentiable_toFun.continuous, e.mdifferentiable_invFun.continuous⟩

/-- A holomorphic map of Riemann surfaces has every order of differentiability. -/
theorem contMDiff_of_mdifferentiable {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (n : WithTop ℕ∞) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f :=
  contMDiff_iff.2 ⟨hf.continuous, fun x y => ((mdifferentiable_iff.1 hf).2 x y).contDiffOn
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source y).preimage hf.continuous))⟩

/-- Isomorphisms of Riemann surfaces are Mathlib's diffeomorphisms over `ℂ`, of any order other
than `0`. -/
theorem exists_biholomorph_iff_exists_diffeomorph {n : WithTop ℕ∞} (hn : n ≠ 0) (e : X ≃ Y) :
    (∃ b : Biholomorph X Y, b.toEquiv = e) ↔ ∃ d : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y, d.toEquiv = e := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨⟨b.toEquiv, contMDiff_of_mdifferentiable b.mdifferentiable_toFun n,
      contMDiff_of_mdifferentiable b.mdifferentiable_invFun n⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.toEquiv, d.contMDiff.mdifferentiable hn, d.symm.contMDiff.mdifferentiable hn⟩, rfl⟩

/-- A bijective holomorphic map is an isomorphism: its inverse is holomorphic by itself. -/
theorem exists_biholomorph_of_bijective {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hb : Bijective f) : ∃ e : Biholomorph X Y, ⇑e.toEquiv = f := by
  have hopen : IsOpenMap f := fun U hU =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hU
      hf.mdifferentiableOn hb.1.injOn
  have hcont : Continuous (Equiv.ofBijective f hb).symm :=
    continuous_def.2 fun U hU => by
      rw [← Equiv.image_eq_preimage_symm]
      exact hopen U hU
  refine ⟨⟨Equiv.ofBijective f hb, hf, mdifferentiableOn_univ.1 ?_⟩, rfl⟩
  exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ isOpen_univ
    hf.mdifferentiableOn (bijOn_univ.2 hb)
    ⟨fun x _ => (Equiv.ofBijective f hb).symm_apply_apply x,
      fun y _ => (Equiv.ofBijective f hb).apply_symm_apply y⟩ hcont.continuousOn

/-- The affine maps `z ↦ a z + b`, `a ≠ 0`, are automorphisms of the plane. -/
theorem exists_biholomorph_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∃ e : Biholomorph ℂ ℂ, ∀ z, e.toEquiv z = a * z + b :=
  ⟨⟨⟨fun z => a * z + b, fun z => (z - b) / a, fun z => by field_simp; ring,
    fun z => by field_simp; ring⟩,
    ((differentiable_id.const_mul a).add_const b).mdifferentiable,
    ((differentiable_id.sub_const b).div_const a).mdifferentiable⟩, fun _ => rfl⟩

/-- Complex conjugation, a homeomorphism of the plane, is not an automorphism of it. -/
theorem not_exists_biholomorph_conj : ¬ ∃ e : Biholomorph ℂ ℂ, ∀ z, e.toEquiv z = conj z := by
  rintro ⟨e, he⟩
  have h : Differentiable ℂ fun w : ℂ => conj w := by
    have h' := mdifferentiable_iff_differentiable.1 e.mdifferentiable_toFun
    rwa [show e.toFun = fun w : ℂ => conj w from funext he] at h'
  have h1 := (h 0).fderiv_restrictScalars ℝ
  rw [show fderiv ℝ (fun w : ℂ => conj w) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) from
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv] at h1
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h1
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h1
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I, map_one,
    ContinuousLinearMap.coe_restrictScalars'] at h2 h3
  rw [show fderiv ℂ (fun w : ℂ => conj w) 0 Complex.I =
      Complex.I * fderiv ℂ (fun w : ℂ => conj w) 0 1 by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]] at h2
  rw [← h3, mul_one] at h2
  exact absurd (congrArg Complex.im h2) (by norm_num)

/-- The plane and an open disc, though homeomorphic, are not isomorphic: by Liouville a
holomorphic map of the plane into a disc is constant. -/
theorem not_biholomorph_plane_disc :
    IsEmpty (Biholomorph ℂ (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℂ)) :=
  ⟨fun e => by
    let D : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    have hd : Differentiable ℂ fun z => (e.toEquiv z : ℂ) :=
      mdifferentiable_iff_differentiable.1
        (((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := 1) (U := D)).mdifferentiable
          one_ne_zero).comp e.mdifferentiable_toFun)
    have hb : Bornology.IsBounded (Set.range fun z => (e.toEquiv z : ℂ)) :=
      Metric.isBounded_ball.subset (Set.range_subset_iff.2 fun z => (e.toEquiv z).2)
    exact zero_ne_one (α := ℂ)
      (e.toEquiv.injective (Subtype.ext (hd.apply_eq_apply_of_bounded hb 0 1)))⟩

section Sphere

open Canon.Models.RiemannSphereOnePoint OnePoint

/-- The inversion `z ↦ 1 / z` is an automorphism of the Riemann sphere exchanging `0` and `∞`,
and it is `z⁻¹` elsewhere. -/
theorem exists_biholomorph_sphere_inversion :
    ∃ e : Biholomorph (OnePoint ℂ) (OnePoint ℂ), e.toEquiv (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ z : ℂ, z ≠ 0 → e.toEquiv z = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sphereInv := fun x => by
    rw [mdifferentiableAt_iff]
    refine ⟨continuous_sphereInv.continuousAt, ?_⟩
    simp only [mfld_simps]
    induction x using OnePoint.rec with
    | infty =>
      show DifferentiableWithinAt ℂ (chartZero ∘ sphereInv ∘ chartInfty.symm) univ _
      refine (differentiableAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        ).differentiableWithinAt
      simp [chartInfty_symm_apply, sphereInv_sphereInv]
    | coe z =>
      by_cases hz : z = 0
      · subst hz
        show DifferentiableWithinAt ℂ
          ((chartAt ℂ (sphereInv ((0 : ℂ) : OnePoint ℂ))) ∘ sphereInv ∘ chartZero.symm) univ _
        rw [sphereInv_zero]
        refine (differentiableAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
          ).differentiableWithinAt
        show chartInfty (sphereInv (chartZero.symm w)) = w
        simp [chartInfty_apply, sphereInv_sphereInv]
      · show DifferentiableWithinAt ℂ
          ((chartAt ℂ (sphereInv (z : OnePoint ℂ))) ∘ sphereInv ∘ chartZero.symm) univ _
        rw [sphereInv_coe_of_ne hz]
        rw [show (chartAt ℂ (z : OnePoint ℂ)) = chartZero from rfl, chartZero_coe]
        refine ((differentiableAt_inv hz).congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        show chartZero (sphereInv (chartZero.symm w)) = w⁻¹
        simp [sphereInv_coe_of_ne hw]
  exact ⟨⟨⟨sphereInv, sphereInv, sphereInv_sphereInv, sphereInv_sphereInv⟩, hd, hd⟩,
    sphereInv_infty, fun z hz => sphereInv_coe_of_ne hz⟩

end Sphere

end RiemannSurface.BiholomorphSanity

/-! ### Holomorphic atlases -/

namespace HolomorphicAtlas.Sanity

open Set
open scoped ComplexConjugate

/-- The identity chart is a holomorphic atlas of the plane. -/
theorem exists_holomorphicAtlas_refl :
    ∃ A : HolomorphicAtlas ℂ, A.charts = {OpenPartialHomeomorph.refl ℂ} := by
  refine ⟨⟨{OpenPartialHomeomorph.refl ℂ}, fun x => ⟨_, rfl, mem_univ x⟩, ?_⟩, rfl⟩
  rintro e rfl e' rfl
  refine ⟨differentiableOn_id.congr fun w _ => by simp, fun w hw => ?_⟩
  simp

/-- No holomorphic atlas of the plane contains the coordinates `z` and `z̄` together. -/
theorem not_exists_holomorphicAtlas_conj :
    ¬ ∃ A : HolomorphicAtlas ℂ, OpenPartialHomeomorph.refl ℂ ∈ A.charts ∧
      Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph ∈ A.charts := by
  rintro ⟨A, h₁, h₂⟩
  have h := (A.isHolomorphicAtlas.2 _ h₂ _ h₁).1
  have hd : Differentiable ℂ fun w : ℂ => conj w := fun w => by
    refine ((h w (by simp)).differentiableAt (Filter.univ_mem' fun v => by simp)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by simp)
  refine RiemannSurface.BiholomorphSanity.not_exists_biholomorph_conj
    ⟨⟨⟨fun w => conj w, fun w => conj w, Complex.conj_conj, Complex.conj_conj⟩,
      hd.mdifferentiable, hd.mdifferentiable⟩, fun _ => rfl⟩

end HolomorphicAtlas.Sanity
