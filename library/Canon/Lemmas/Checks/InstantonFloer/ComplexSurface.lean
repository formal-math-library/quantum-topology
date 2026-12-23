/-
The singular surface of an almost complex bifold is almost complex.
-/
import Canon.Lemmas.Supplements.Excision.SingularSurface
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Singular surfaces are almost complex

Kronheimer and Mrowka take an almost complex structure on a 4-manifold for which the surface is an
almost complex submanifold; `FarTopology.Excision.ComplexField` takes one of the bifold, given in
the orbifold charts.

## Main results

* `Checks.ComplexSurface.tangentConeAt_eq`: the tangent planes of the surface in these charts.
* `Checks.ComplexSurface.mapsTo_tangentConeAt_singular`: the structure carries them into themselves.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision Supplements.Excision

namespace Checks.ComplexSurface

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {i : A.Index} {x : Coord 4}

/-- In a chart of an almost complex bifold the points of the singular set near one of them are those
where the same two axes vanish. -/
theorem eventually_chart_mem_iff (J : ComplexField g) (hx : x ∈ A.domain i)
    (hS : A.chart i x ∈ S₄) : ∀ᶠ y in 𝓝 x, (y ∈ A.domain i ∧ A.chart i y ∈ S₄) ↔
      ∀ k ∈ A.axes i, x k = 0 → y k = 0 := by
  have h1 : ∀ᶠ y : Coord 4 in 𝓝 x, ∀ k ∈ A.axes i, y k = 0 → x k = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k _ => ?_
    by_cases h : x k = 0
    · exact Eventually.of_forall fun _ _ => h
    · have hc : ContinuousAt (fun y : Coord 4 => y k) x := by fun_prop
      exact (hc.eventually_ne h).mono fun y hy e => absurd e hy
  filter_upwards [h1, (A.isOpen_domain i).mem_nhds hx] with y h2 hy
  rw [A.chart_mem_iff i y hy, GaugeAnalysis.WebAtlas.isFree_iff]
  rw [A.chart_mem_iff i x hx, GaugeAnalysis.WebAtlas.isFree_iff] at hS
  push Not at hS ⊢
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hS
  refine ⟨fun ⟨_, c, hc, d, hd, hc0, hd0, hcd⟩ k hk hk0 => ?_,
    fun h => ⟨hy, a, ha, b, hb, h a ha ha0, h b hb hb0, hab⟩⟩
  have h3 : ({c, d} : Finset (Fin 4)) = {k ∈ A.axes i | x k = 0} :=
    Finset.eq_of_subset_of_card_le (by
      simp [Finset.insert_subset_iff, hc, hd, h2 c hc hc0, h2 d hd hd0])
      (by rw [Finset.card_pair hcd]; exact card_axes_le_two J hx)
  have h4 : k ∈ ({c, d} : Finset (Fin 4)) := by simp [h3, hk, hk0]
  rcases Finset.mem_insert.1 h4 with rfl | h5
  · exact hc0
  · rwa [Finset.mem_singleton.1 h5]

/-- The tangent space of the singular set of an almost complex bifold in a chart: the coordinates
of the axes that vanish at the point are zero. -/
theorem tangentConeAt_eq (J : ComplexField g) (hx : x ∈ A.domain i) (hS : A.chart i x ∈ S₄) :
    tangentConeAt ℝ {y | y ∈ A.domain i ∧ A.chart i y ∈ S₄} x =
      {v | ∀ k ∈ A.axes i, x k = 0 → v k = 0} := by
  have h := eventually_chart_mem_iff J hx hS
  ext v
  constructor
  · intro hv k hk hk0
    obtain ⟨α, l, _, c, d, hd, hs, hc⟩ := exists_fun_of_mem_tangentConeAt hv
    have h1 : Tendsto (fun n => x + d n) l (𝓝 x) := by simpa using hd.const_add x
    have h2 : ∀ᶠ n in l, (c n • d n) k = 0 := by
      filter_upwards [h1.eventually h, hs] with n h3 h4
      have h5 := h3.1 h4 k hk hk0
      simp [hk0] at h5
      simp [h5]
    have h3 : Tendsto (fun n => (c n • d n) k) l (𝓝 (v k)) :=
      ((by fun_prop : Continuous fun w : Coord 4 => w k).tendsto v).comp hc
    exact tendsto_nhds_unique h3 (tendsto_nhds_of_eventually_eq h2)
  · intro hv
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : ℝ)) (c := id) tendsto_id ?_
    have h1 : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
      have h2 : Continuous fun t : ℝ => x + t • v := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually h] with t h2
    exact h2.2 fun k hk hk0 => by simp [hk0, hv k hk hk0]

/-- **The singular surface is almost complex**: the almost complex structure carries the tangent
spaces of the singular set, taken in the charts of the bifold, into themselves. -/
theorem mapsTo_tangentConeAt_singular (J : ComplexField g) (hx : x ∈ A.domain i)
    (hS : A.chart i x ∈ S₄) :
    MapsTo (fun v : Coord 4 => WithLp.toLp 2 ((J.toFun i x).mulVec v))
      (tangentConeAt ℝ {y | y ∈ A.domain i ∧ A.chart i y ∈ S₄} x)
      (tangentConeAt ℝ {y | y ∈ A.domain i ∧ A.chart i y ∈ S₄} x) := by
  rw [tangentConeAt_eq J hx hS]
  intro v hv k hk hk0
  -- a sign change of two of the axes fixes the point and the vector
  obtain ⟨l, hl, hl0, hlk⟩ : ∃ l ∈ A.axes i, x l = 0 ∧ l ≠ k := by
    rw [A.chart_mem_iff i x hx, GaugeAnalysis.WebAtlas.isFree_iff] at hS
    push Not at hS
    obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hS
    by_cases h : a = k
    · exact ⟨b, hb, hb0, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, ha0, h⟩
  set s : Fin 4 → ℤˣ := Pi.mulSingle k (-1) * Pi.mulSingle l (-1) with hs
  have h1 (j : Fin 4) (hjk : j ≠ k) (hjl : j ≠ l) : s j = 1 := by simp [hs, hjk, hjl]
  have h2 (w : Coord 4) (hk : w k = 0) (hl : w l = 0) : signAct s w = w := by
    ext j
    by_cases hjk : j = k
    · simp [signAct, hjk, hk]
    · by_cases hjl : j = l
      · simp [signAct, hjl, hl]
      · simp [signAct, h1 j hjk hjl]
  have h3 := J.comm_lift i i _ _ (GaugeAnalysis.isLift_signAct i (s := s)
    ⟨fun j hj => h1 j (fun e => hj (e ▸ hk)) fun e => hj (e ▸ hl),
      by simp [hs, Finset.prod_mul_distrib]⟩) x hx
  rw [h2 x hk0 hl0, GaugeAnalysis.jacobian_signAct] at h3
  have h4 := congrFun (congrArg (·.mulVec v.ofLp) h3) k
  have h5 : (Matrix.diagonal fun j => ((s j : ℤ) : ℝ)).mulVec v.ofLp = v.ofLp := by
    funext j
    rw [Matrix.mulVec_diagonal]
    exact congrArg (fun w : Coord 4 => w j) (h2 v (hv k hk hk0) (hv l hl hl0))
  simp only [← Matrix.mulVec_mulVec] at h4
  rw [h5, Matrix.mulVec_diagonal] at h4
  have h6 : s k = -1 := by simp [hs, hlk.symm]
  rw [h6] at h4
  push_cast at h4
  change (J.toFun i x).mulVec v.ofLp k = 0
  linarith

end Checks.ComplexSurface
