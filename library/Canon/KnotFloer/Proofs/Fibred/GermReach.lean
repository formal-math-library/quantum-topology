/-
Points of a germ reach entering points of the edge inside it.
-/
import Canon.KnotFloer.Proofs.Fibred.BackwardPotential
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small

/-!
# From a germ to the entering points

In a small germ along `R₋` a point slides across the band of the sutures to negative signs and
from there down to a point of the edge with negative sign.  If every point of an open set `U`
reaches such an entering point of a side flow in this way, every point of the cyclic cover over
`U` is joined over `U` to one that has just entered.

## Main results

* `FarFloer.FibredDetection.eventually_forall_reach_sideGerm`
* `FarFloer.FibredDetection.exists_joinedIn_isEntryTime`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **Reaching the edge.** In every small germ each point is joined inside it to points as near as
one likes to a point of the edge with negative sign. -/
theorem eventually_forall_reach_sideGerm [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}
    (hφ : P.IsSheet φ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ sideGerm P.height P.sign η, ∃ y, P.height y = 0 ∧ P.sign y < 0 ∧
      y ∈ closure {x' | JoinedIn (sideGerm P.height P.sign η) x x'} := by
  obtain ⟨A, hAc, hA0, e₁, he₁, hA⟩ := exists_sutureFlow hφ
  obtain ⟨B, hBc, hB0, e₂, he₂, hB⟩ := exists_heightFlow hφ
  filter_upwards [Ioo_mem_nhdsGT (lt_min he₁ he₂)] with η hη x hx
  obtain ⟨hη0, hη₁, hη₂⟩ : 0 < η ∧ η < e₁ ∧ η < e₂ := ⟨hη.1, lt_min_iff.1 hη.2⟩
  set Z := sideGerm P.height P.sign η
  have hseg : ∀ {r : ℝ}, 0 ≤ r → ∀ u, Path.segment 0 r u ∈ Icc 0 r := fun {r} hr u => by
    rw [← segment_eq_Icc hr, ← Path.range_segment]
    exact mem_range_self u
  have horb : ∀ {C : ℝ → N → N}, Continuous (fun p : ℝ × N => C p.1 p.2) → (∀ z, C 0 z = z) →
      ∀ {z : N} {r : ℝ}, 0 ≤ r → (∀ q ∈ Icc 0 r, C q z ∈ Z) → JoinedIn Z z (C r z) :=
    fun {C} hC hC0 {z r} hr hmem =>
      ⟨((Path.segment 0 r).map (hC.comp (continuous_id.prodMk continuous_const) :
        Continuous fun q => C q z)).cast (hC0 z).symm rfl,
        fun u => hmem _ (hseg hr u)⟩
  -- to negative signs
  obtain ⟨x₁, hx₁, hs₁⟩ : ∃ x₁, JoinedIn Z x x₁ ∧ P.sign x₁ < 0 := by
    by_cases hs : P.sign x < 0
    · exact ⟨x, JoinedIn.refl hx, hs⟩
    push Not at hs
    have hsx : |P.sign x| ≤ e₁ := by
      rw [abs_of_nonneg hs]
      linarith [hx.2.2]
    set r₁ := P.sign x + e₁ / 2
    have hr : ∀ q ∈ Icc 0 r₁, q ∈ Icc 0 (P.sign x + e₁) := fun q hq =>
      ⟨hq.1, hq.2.trans (by simp only [r₁]; linarith)⟩
    refine ⟨A r₁ x, horb hAc hA0 (by positivity) fun q hq => ?_, ?_⟩
    · obtain ⟨h1, h2, -⟩ := hA x hx.1.le (hx.2.1.le.trans hη₁.le) hsx q (hr q hq)
      exact ⟨h1 ▸ hx.1, h1 ▸ hx.2.1, by linarith [hq.1, hx.2.2]⟩
    · rw [(hA x hx.1.le (hx.2.1.le.trans hη₁.le) hsx r₁
        (hr r₁ ⟨by positivity, le_rfl⟩)).2.1]
      simp only [r₁]
      linarith
  -- down to the edge
  obtain ⟨hpos, hlt, hsgn⟩ := hx₁.target_mem
  have hB' := hB x₁ (hlt.le.trans hη₂.le) hs₁.le
  have hneg : ∀ q ∈ Icc 0 (P.height x₁), P.sign (B q x₁) < 0 := fun q hq => by
    rcases (hB' q hq).2.1 with h | h
    · rwa [h]
    · linarith [h.2]
  refine ⟨B (P.height x₁) x₁, ?_, hneg _ ⟨hpos.le, le_rfl⟩, ?_⟩
  · rw [(hB' _ ⟨hpos.le, le_rfl⟩).1, sub_self]
  refine mem_closure_of_tendsto (f := fun q => B q x₁) (b := 𝓝[<] (P.height x₁))
    (((hBc.comp (continuous_id.prodMk continuous_const) :
      Continuous fun q => B q x₁).tendsto _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with q hq
  refine hx₁.trans (horb hBc hB0 hq.1.le fun v hv => ?_)
  have hv' : v ∈ Icc 0 (P.height x₁) := ⟨hv.1, hv.2.trans hq.2.le⟩
  have h1 := (hB' v hv').1
  exact ⟨by rw [h1]; linarith [hv.2, hq.2], by rw [h1]; linarith [hv.1],
    (hneg v hv').trans hη0⟩

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} (F : SideFlow o h s)
  {φ : ℝ → N → N} {ψ : N → ℂ} {U : Set N} (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) (hU : IsOpen U)

include hh hs hφ hU in
omit [T2Space N] in
/-- Next to an entering point in `U` the points of the open side have just entered. -/
theorem eventually_isEntryTime_zero {y : N} (hy : h y = 0) (hsy : s y < 0) (hyU : y ∈ U) :
    ∀ᶠ z in 𝓝 y, 0 < h z → IsEntryTime h φ U z 0 := by
  have hE := F.isEdgeFlow hh hs hφ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hE.continuous_orbit y).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (φ 0 y) by rw [hφ.map_zero]; exact hU.mem_nhds hyU))
  obtain ⟨w, hw, hwm⟩ := ((hE.eventually_neg_before hy hsy.le).and
    (Ioo_mem_nhdsLT (show -ε < 0 by linarith))).exists
  have hc : Continuous fun p : N × ℝ => φ p.2 p.1 :=
    hφ.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
  have h2 : ∀ᶠ z in 𝓝 y, ∀ u ∈ Icc w 0, φ u z ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2, hwm.1])))
  filter_upwards [h2, (hh.contMDiff.continuous.comp (hE.continuous_time w)).continuousAt.eventually
    (eventually_lt_nhds hw)] with z hz hzw hpos
  refine ⟨le_rfl, fun u hu => ?_, w, hwm.2, hzw, hz⟩
  rwa [le_antisymm hu.2 hu.1, hφ.map_zero]

include hh hs hφ hU in
omit [T2Space N] in
/-- **Joining to entering points.** If points of `U` in the open side reach entering points in
`U`, points of the cover over `U` are joined over `U` to points that have just entered. -/
theorem exists_joinedIn_isEntryTime (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)
    (hreach : ∀ x ∈ U, 0 < h x → ∃ y ∈ U, h y = 0 ∧ s y < 0 ∧
      y ∈ closure {x' | JoinedIn (U ∩ {z | 0 < h z}) x x'})
    {q : N × ℝ} (hq : q ∈ sideCover h ψ) (hqU : q.1 ∈ U) :
    ∃ q', IsEntryTime h φ U q'.1 0 ∧ JoinedIn {y | y ∈ sideCover h ψ ∧ y.1 ∈ U} q q' := by
  obtain ⟨y, hyU, hy, hsy, hcl⟩ := hreach q.1 hqU hq.1
  obtain ⟨z, hz, hj⟩ :=
    mem_closure_iff_nhds.1 hcl _ (eventually_isEntryTime_zero F hh hs hφ hU hy hsy hyU)
  obtain ⟨p, hp⟩ := hj
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hψ hn ⟨p, p.continuous⟩ (fun u => (hp u).2) 0
    (t₀ := q.2) (by show (p 0, q.2) ∈ _; rw [p.source]; exact hq)
  refine ⟨g 1, ?_, ⟨{ toFun := g, source' := hg0.trans (by simp), target' := rfl },
    fun u => ⟨(hg u).1, ?_⟩⟩⟩
  · rw [(hg 1).2]
    show IsEntryTime h φ U (p 1) 0
    rw [p.target]
    exact hz (p.target ▸ (hp 1).2)
  · show (g u).1 ∈ U
    rw [(hg u).2]
    exact (hp u).1

end FarFloer.FibredDetection
