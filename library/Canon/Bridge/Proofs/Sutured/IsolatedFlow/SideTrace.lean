/-
The traces on the edge of the discs of a side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Trace

/-!
# Exit and entry traces of a side flow

The edge points whose backward orbits stay in the side are finitely many points on the lines out
of the zeros of index two and curves, the traces of the discs out of the zeros of index one; the
same holds forwards with the two kinds exchanged.

## Main results

* `Canon.Sutured.SideFlow.finite_exitTrace_high`, `Canon.Sutured.SideFlow.finite_entryTrace_low`
* `Canon.Sutured.SideFlow.exists_chart_of_backwardInside`
* `Canon.Sutured.SideFlow.exists_chart_of_forwardInside`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : ℝ → N → N}

namespace IsEdgeFlow

variable {X : N → EuclideanSpace ℝ (Fin 3)} {f : N → ℝ}

/-- If the height increases along the field, an orbit in the open side that tends to a zero
forwards comes from a zero that is lower. -/
theorem exists_lower_zero (hE : IsEdgeFlow h s X φ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ y, 0 ≤ h y → X y ≠ 0 → 0 < rateAlong X f y)
    (hfin : {y | 0 ≤ h y ∧ X y = 0}.Finite) {p q : N} (hq : q ≠ p)
    (hin : ∀ t, 0 < h (φ t q)) (hlim : Tendsto (fun t => φ t q) atTop (𝓝 p)) :
    ∃ p', 0 < h p' ∧ X p' = 0 ∧ Tendsto (fun t => φ t q) atBot (𝓝 p') ∧ f p' < f p := by
  obtain ⟨p', hp', hXp', hbot⟩ :=
    hE.exists_tendsto_atBot hf hinc hfin (x := q) fun t _ => (hin t).le
  have hXq : X q ≠ 0 := fun h0 => hq <| by
    simp only [hE.isFlow.eq_self_of_field_eq_zero hE.contMDiff_field h0] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hlt : ∀ a b, a < b → f (φ a q) < f (φ b q) := fun a b hab =>
    hE.height_lt hf hinc hXq hab fun t _ => (hin t).le
  refine ⟨p', hp', hXp', hbot, ?_⟩
  have h1 : f p' ≤ f (φ 0 q) := le_of_tendsto ((hf.continuous.tendsto p').comp hbot)
    ((eventually_lt_atBot (0 : ℝ)).mono fun t ht => (hlt t 0 ht).le)
  have h2 : f (φ 1 q) ≤ f p := ge_of_tendsto ((hf.continuous.tendsto p).comp hlim)
    ((eventually_gt_atTop (1 : ℝ)).mono fun t ht => (hlt 1 t ht).le)
  linarith [hlt 0 1 zero_lt_one]

end IsEdgeFlow

namespace SideFlow

variable (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field)

omit [T2Space N] [CompactSpace N] in
/-- The zeros of the field in the side are the finitely many zeros of the flow. -/
theorem finite_zeros : {y | 0 ≤ h y ∧ F.field y = 0}.Finite :=
  ((finite_range F.low).union (finite_range F.high)).subset fun y hy => F.zeros y hy.1 hy.2

include hh hs hφ in
omit [CompactSpace N] in
/-- The lines out of the zeros of index two meet the edge in finitely many points. -/
theorem finite_exitTrace_high : (⋃ j, exitTrace h φ (F.high j)).Finite :=
  finite_iUnion fun j => (F.isEdgeFlow hh hs hφ).finite_exitTrace (F.high_zero j).1
    (F.high_zero j).2.1

include hh hs hφ in
omit [CompactSpace N] in
/-- The lines into the zeros of index one meet the edge in finitely many points. -/
theorem finite_entryTrace_low : (⋃ i, exitTrace h (fun t => φ (-t)) (F.low i)).Finite :=
  finite_iUnion fun i => (F.isEdgeFlow hh hs hφ).reverse.finite_exitTrace (F.low_zero i).1
    (F.low_zero i).2.1.neg

include hh hs hφ in
/-- An edge point whose backward orbit stays in the side and is on no line out of a zero of index
two is on the trace of a disc out of a zero of index one, which near it is all of those points. -/
theorem exists_chart_of_backwardInside {x : N} (hx : x ∈ backwardInside h φ)
    (hxh : x ∉ ⋃ j, exitTrace h φ (F.high j)) :
    ∃ i, x ∈ exitTrace h φ (F.low i) ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧ e x = 0 ∧
        (∀ y ∈ e.source, e y 0 = h y) ∧
        ∀ y ∈ e.source, (y ∈ backwardInside h φ ↔ e y 0 = 0 ∧ e y 1 = 0) ∧
          (y ∈ backwardInside h φ → y ∈ exitTrace h φ (F.low i)) := by
  have hE := F.isEdgeFlow hh hs hφ
  obtain ⟨p, hp, hXp, hxp⟩ :=
    hE.exists_mem_exitTrace F.contMDiff_height F.increases F.finite_zeros hx
  rcases F.zeros p hp.le hXp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  swap
  · exact absurd (mem_iUnion.2 ⟨j, hxp⟩) hxh
  refine ⟨i, hxp, hE.exists_chart_exitTrace hp (F.low_zero i).2.1 (fun q hq hin hlim => ?_) hxp⟩
  obtain ⟨p', hp', hXp', hbot, hlt⟩ :=
    hE.exists_lower_zero F.contMDiff_height F.increases F.finite_zeros hq hin hlim
  rcases F.zeros p' hp'.le hXp' with ⟨k, rfl⟩ | ⟨j, rfl⟩
  · exact disjoint_left.1 (F.no_low_low k i fun e => absurd hlt (by rw [e]; exact lt_irrefl _)) (mem_unstableIn_of_flow hφ (fun t _ => hin t) hbot)
      (mem_stableIn_of_flow hφ (fun t _ => hin t) hlim)
  · linarith [(F.low_zero i).2.2, (F.high_zero j).2.2]

include hh hs hφ in
/-- An edge point whose forward orbit stays in the side and is on no line into a zero of index
one is on the trace of a disc into a zero of index two, which near it is all of those points. -/
theorem exists_chart_of_forwardInside {x : N}
    (hx : x ∈ backwardInside h fun t => φ (-t))
    (hxl : x ∉ ⋃ i, exitTrace h (fun t => φ (-t)) (F.low i)) :
    ∃ j, x ∈ exitTrace h (fun t => φ (-t)) (F.high j) ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧ e x = 0 ∧
        (∀ y ∈ e.source, e y 0 = h y) ∧
        ∀ y ∈ e.source,
          (y ∈ backwardInside h (fun t => φ (-t)) ↔ e y 0 = 0 ∧ e y 1 = 0) ∧
          (y ∈ backwardInside h (fun t => φ (-t)) →
            y ∈ exitTrace h (fun t => φ (-t)) (F.high j)) := by
  have hE := (F.isEdgeFlow hh hs hφ).reverse
  have hinc : ∀ y, 0 ≤ h y → -F.field y ≠ 0 →
      0 < rateAlong (fun z => -F.field z) (fun z => -F.height z) y := fun y hy hne => by
    have h0 := F.increases y hy (neg_ne_zero.1 hne)
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.height y
    show 0 < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -F.height z) y) (-F.field y)
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -F.height z) y =
      -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.height y from mfderiv_neg]
    show 0 < (-L) (-F.field y)
    rw [map_neg, neg_apply, neg_neg]
    exact h0
  have hfin : {y | 0 ≤ h y ∧ -F.field y = 0}.Finite :=
    F.finite_zeros.subset fun y hy => ⟨hy.1, neg_eq_zero.1 hy.2⟩
  obtain ⟨p, hp, hXp, hxp⟩ :=
    hE.exists_mem_exitTrace F.contMDiff_height.neg hinc hfin hx
  rcases F.zeros p hp.le (neg_eq_zero.1 hXp) with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact absurd (mem_iUnion.2 ⟨i, hxp⟩) hxl
  refine ⟨j, hxp, hE.exists_chart_exitTrace hp (F.high_zero j).2.1.neg
    (fun q hq hin hlim => ?_) hxp⟩
  obtain ⟨p', hp', hXp', hbot, hlt⟩ :=
    hE.exists_lower_zero F.contMDiff_height.neg hinc hfin hq hin hlim
  have hpos : ∀ t, 0 < h (φ t q) := fun t => by simpa using hin (-t)
  have htop : Tendsto (fun t => φ t q) atTop (𝓝 p') :=
    (hbot.comp tendsto_neg_atTop_atBot).congr fun t => by simp
  have hbot' : Tendsto (fun t => φ t q) atBot (𝓝 (F.high j)) :=
    (hlim.comp tendsto_neg_atBot_atTop).congr fun t => by simp
  rcases F.zeros p' hp'.le (neg_eq_zero.1 hXp') with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · linarith [(F.low_zero i).2.2, (F.high_zero j).2.2]
  · exact disjoint_left.1 (F.no_high_high j k fun e => absurd hlt (by rw [e]; exact lt_irrefl _))
      (mem_unstableIn_of_flow hφ (fun t _ => hpos t) hbot')
      (mem_stableIn_of_flow hφ (fun t _ => hpos t) htop)

end SideFlow

end Canon.Sutured

end
