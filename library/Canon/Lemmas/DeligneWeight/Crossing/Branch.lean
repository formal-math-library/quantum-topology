/-
The branches of a normal crossings divisor at a point.
-/
import Canon.Lemmas.DeligneWeight.Crossing.ComplexChart
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Branches of a normal crossings divisor

Near a point of a complex manifold a normal crossings divisor is the union of some coordinate
hyperplanes, the branches.  A branch at `x` is given by its germ, that is, by the filter of its
neighbourhoods of `x`.  The germs do not depend on the coordinates.

## Main definitions

* `FurtherNotions.DeligneWeight.IsCrossingChart D e T`: in the complex chart `e` the set `D` is the
  union of the coordinate hyperplanes with indices in `T`.
* `FurtherNotions.DeligneWeight.branch e j x`: the germ at `x` of the coordinate hyperplane `j`.

## Main results

* `FurtherNotions.DeligneWeight.IsCrossingChart.exists_branch_eq`: two crossing charts have the same
  branches.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The identity theorem**: a function on a convex open set that is holomorphic and zero near a
point is zero. -/
theorem eqOn_zero_of_convex {f : E → ℂ} {V : Set E} (hV : Convex ℝ V) (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {p : E} (hp : p ∈ V) (h : ∀ᶠ z in 𝓝 p, f z = 0) :
    ∀ z ∈ V, f z = 0 := by
  intro z hz
  let l : ℂ → E := fun t => p + t • (z - p)
  have hl : Differentiable ℂ l := by fun_prop
  have hW : IsPreconnected (l ⁻¹' V) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      have h1 : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
      simp only [l, add_smul, smul_add, smul_assoc]
      rw [add_add_add_comm, h1]
    show l (a • s + b • t) ∈ V
    rw [this]
    exact hV hs ht ha hb hab
  have hA : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' V) :=
    (hf.comp hl.differentiableOn fun _ h => h).analyticOnNhd (hVo.preimage hl.continuous)
  have h0 : (0 : ℂ) ∈ l ⁻¹' V := by simpa [l] using hp
  have h1 : (1 : ℂ) ∈ l ⁻¹' V := by simpa [l] using hz
  have hev : f ∘ l =ᶠ[𝓝 0] 0 := by
    have hc : Tendsto l (𝓝 0) (𝓝 p) := by simpa [l] using hl.continuous.tendsto 0
    exact hc.eventually h
  simpa [l] using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW h0 hev h1

/-- If a product of holomorphic functions is zero on a convex open set, one of them is. -/
theorem exists_eq_zero_of_prod_eq_zero {ι : Type*} {T : Finset ι} {h : ι → E → ℂ} {V : Set E}
    (hV : Convex ℝ V) (hVo : IsOpen V) (hne : V.Nonempty)
    (hh : ∀ k ∈ T, DifferentiableOn ℂ (h k) V) (h0 : ∀ z ∈ V, ∃ k ∈ T, h k z = 0) :
    ∃ k ∈ T, ∀ z ∈ V, h k z = 0 := by
  classical
  induction T using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨z, hz⟩ := hne
    obtain ⟨k, hk, -⟩ := h0 z hz
    simp at hk
  | insert a T ha ih =>
    by_cases haz : ∀ z ∈ V, h a z = 0
    · exact ⟨a, Finset.mem_insert_self a T, haz⟩
    · push Not at haz
      obtain ⟨p, hp, hap⟩ := haz
      have hac : ContinuousAt (h a) p :=
        ((hh a (Finset.mem_insert_self a T)).differentiableAt (hVo.mem_nhds hp)).continuousAt
      obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (hVo.mem_nhds hp) (hac.eventually_ne hap))
      have hBV : Metric.ball p ε ⊆ V := fun z hz => (hB hz).1
      obtain ⟨k, hk, hkz⟩ := ih (V := Metric.ball p ε) (convex_ball p ε) Metric.isOpen_ball
        ⟨p, Metric.mem_ball_self hε⟩
        (fun k hk => (hh k (Finset.mem_insert_of_mem hk)).mono hBV) fun z hz => by
          obtain ⟨k, hk, hkz⟩ := h0 z (hBV hz)
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact absurd hkz (hB hz).2
          · exact ⟨k, hk, hkz⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, eqOn_zero_of_convex hV hVo
        (hh k (Finset.mem_insert_of_mem hk)) hp
          (eventually_of_mem (Metric.ball_mem_nhds p hε) hkz)⟩

end Identity

variable {d : ℕ} {M : Type*} [TopologicalSpace M] {e e' : OpenPartialHomeomorph M (Fin d → ℂ)}
  {j k : Fin d} {x : M}

/-- The germ at `x` of the coordinate hyperplane `j` of the chart `e`. -/
def branch (e : OpenPartialHomeomorph M (Fin d → ℂ)) (j : Fin d) (x : M) : Filter M :=
  𝓝[{y | y ∈ e.source ∧ e y j = 0}] x

/-- Two coordinate hyperplanes have the same germ when they agree near the point. -/
theorem branch_eq_iff : branch e j x = branch e' k x ↔
    ∀ᶠ y in 𝓝 x, (y ∈ e.source ∧ e y j = 0) ↔ (y ∈ e'.source ∧ e' y k = 0) :=
  nhdsWithin_eq_iff_eventuallyEq.trans eventuallyEq_set

/-- Coordinate hyperplanes with the same germ at a point have the same germ at the points nearby. -/
theorem eventually_branch_eq (h : branch e j x = branch e' k x) :
    ∀ᶠ y in 𝓝 x, branch e j y = branch e' k y :=
  (branch_eq_iff.1 h).eventually_nhds.mono fun _ hy => branch_eq_iff.2 hy

/-- A coordinate hyperplane through a point that lies in another one near the point is equal to
it. -/
theorem eq_of_eventually (hx : x ∈ e.source) (hj : e x j = 0)
    (h : ∀ᶠ y in 𝓝 x, e y j = 0 → e y k = 0) : j = k := by
  by_contra hjk
  let l : ℂ → Fin d → ℂ := fun t => e x + t • Pi.single k 1
  have hl : Continuous l := by fun_prop
  have hl0 : l 0 = e x := by simp [l]
  have hc : Tendsto (fun t => e.symm (l t)) (𝓝 0) (𝓝 x) := by
    have h1 : ContinuousAt e.symm (l 0) := by
      rw [hl0]
      exact e.continuousAt_symm (e.map_source hx)
    have h2 : ContinuousAt (fun t => e.symm (l t)) 0 := h1.comp hl.continuousAt
    rw [ContinuousAt, hl0, e.left_inv hx] at h2
    exact h2
  have ht : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ e.target :=
    hl.continuousAt.eventually (by
      rw [hl0]
      exact e.open_target.mem_nhds (e.map_source hx))
  have hk : e x k = 0 := h.self_of_nhds hj
  have key : ∀ᶠ t in 𝓝 (0 : ℂ), t = 0 := by
    filter_upwards [hc.eventually h, ht] with t h1 h2
    rw [e.right_inv h2] at h1
    have h3 : l t k = 0 := h1 (by simp [l, hj, hjk])
    simpa [l, hk] using h3
  obtain ⟨t, ht0, ht⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact ht ht0

/-- The branches through a point are determined by their germs. -/
theorem eq_of_branch_eq (hx : x ∈ e.source) (hj : e x j = 0) (h : branch e j x = branch e k x) :
    j = k :=
  eq_of_eventually hx hj <| by
    filter_upwards [branch_eq_iff.1 h, e.open_source.mem_nhds hx] with y hy hye hyj
    exact (hy.1 ⟨hye, hyj⟩).2

variable [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {T T' : Finset (Fin d)}

/-- The complex chart `e` is a **crossing chart** for the set `D`: there `D` is the union of the
coordinate hyperplanes with indices in `T`. -/
structure IsCrossingChart (D : Set M) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (T : Finset (Fin d)) : Prop extends IsComplexChart e where
  mem_iff : ∀ y ∈ e.source, y ∈ D ↔ ∃ j ∈ T, e y j = 0

/-- A branch of a crossing chart lies in a branch of any other one. -/
theorem IsCrossingChart.exists_eventually (he : IsCrossingChart D e T)
    (he' : IsCrossingChart D e' T') (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hj : j ∈ T)
    (hxj : e x j = 0) : ∃ k ∈ T', ∀ᶠ y in 𝓝 x, e y j = 0 → e' y k = 0 := by
  let K : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (LinearMap.proj j)
  let z₀ : K := ⟨e x, hxj⟩
  have hO : e.target ∩ e.symm ⁻¹' e'.source ∈ 𝓝 (e x) :=
    (e.isOpen_inter_preimage_symm e'.open_source).mem_nhds
      ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 hO
  have hV : ∀ v ∈ Metric.ball z₀ ε, (v : Fin d → ℂ) ∈ e.target ∩ e.symm ⁻¹' e'.source :=
    fun v hv => hB hv
  obtain ⟨k, hk, hkz⟩ := exists_eq_zero_of_prod_eq_zero (T := T')
    (h := fun k (v : K) => e' (e.symm v) k) (convex_ball z₀ ε) Metric.isOpen_ball
    ⟨z₀, Metric.mem_ball_self hε⟩
    (fun k _ => (differentiableOn_pi.1 (he.differentiableOn he'.toIsComplexChart) k).comp
      K.subtypeL.differentiable.differentiableOn hV) fun v hv => by
        refine (he'.mem_iff _ (hV v hv).2).1 ((he.mem_iff _ (e.map_target (hV v hv).1)).2 ?_)
        refine ⟨j, hj, ?_⟩
        rw [e.right_inv (hV v hv).1]
        exact v.2
  refine ⟨k, hk, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hε)] with y hy hyB hyj
  have h := hkz ⟨e y, hyj⟩ hyB
  simpa only [e.left_inv hy] using h

/-- **Two crossing charts have the same branches** at a point. -/
theorem IsCrossingChart.exists_branch_eq (he : IsCrossingChart D e T)
    (he' : IsCrossingChart D e' T') (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hj : j ∈ T)
    (hxj : e x j = 0) : ∃ k ∈ T', e' x k = 0 ∧ branch e j x = branch e' k x := by
  obtain ⟨k, hk, h⟩ := he.exists_eventually he' hx hx' hj hxj
  have hxk := h.self_of_nhds hxj
  obtain ⟨i, -, h'⟩ := he'.exists_eventually he hx' hx hk hxk
  obtain rfl : j = i := eq_of_eventually hx hxj ((h.and h').mono fun y hy hyj => hy.2 (hy.1 hyj))
  refine ⟨k, hk, hxk, branch_eq_iff.2 ?_⟩
  filter_upwards [h, h', e.open_source.mem_nhds hx, e'.open_source.mem_nhds hx'] with y h1 h2 h3 h4
  exact ⟨fun hy => ⟨h4, h1 hy.2⟩, fun hy => ⟨h3, h2 hy.2⟩⟩

end FurtherNotions.DeligneWeight
