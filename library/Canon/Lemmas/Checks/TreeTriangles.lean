import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphGeodesic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Triangles in trees

Masur and Minsky name the simplicial trees as hyperbolic spaces with the constant `δ = 0`. This
file proves it for `EMetric.IsSlimHyperbolic`: in the metric realisation of a tree each side of a
geodesic triangle is contained in the union of the other two.

The proof cuts the tree at an edge. The side of the edge on which a point lies is a continuous
function with values in `[0, 1]` which takes every value strictly between `0` and `1` at only one
point, a point of the edge. So a path that joins the two sides passes through every point of the
edge.

## Main results

* `Checks.TreeTriangles.isSlimHyperbolic_zero`: trees have `0`-slim triangles.
-/

open Set SimpleGraph SimpleGraph.MetricGraph

namespace Checks.TreeTriangles

/-- A continuous function on an interval which takes the values strictly between `0` and `1` only
once takes each of them between its values at the two ends. -/
theorem mem_uIcc_of_injective {g : ℝ → ℝ} {a s : ℝ} (hs : s ∈ Icc 0 a)
    (hg : ContinuousOn g (Icc 0 a))
    (hinj : ∀ r ∈ Icc 0 a, ∀ r' ∈ Icc 0 a, g r = g r' → g r ∈ Ioo 0 1 → r = r')
    (h01 : g s ∈ Ioo 0 1) : g s ∈ uIcc (g 0) (g a) := by
  have key : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 a) →
      (∀ r ∈ Icc 0 a, ∀ r' ∈ Icc 0 a, g r = g r' → g r ∈ Ioo 0 1 → r = r') →
      g s ∈ Ioo 0 1 → ¬ max (g 0) (g a) < g s := by
    intro g hg hinj h01 hlt
    set t := max (max (g 0) (g a)) (g s / 2) with ht
    have h1 : t < g s := max_lt hlt (by linarith [h01.1])
    have h2 : t ∈ Ioo 0 1 := ⟨lt_max_of_lt_right (by linarith [h01.1]), h1.trans h01.2⟩
    obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hs.1 (hg.mono (Icc_subset_Icc_right hs.2))
      ⟨(le_max_left _ _).trans (le_max_left _ _), h1.le⟩
    obtain ⟨r', hr', hrt'⟩ := intermediate_value_Icc' hs.2 (hg.mono (Icc_subset_Icc_left hs.1))
      ⟨(le_max_right _ _).trans (le_max_left _ _), h1.le⟩
    have hrr := hinj r ⟨hr.1, hr.2.trans hs.2⟩ r' ⟨hs.1.trans hr'.1, hr'.2⟩
      (hrt.trans hrt'.symm) (by rw [hrt]; exact h2)
    have hrs : r = s := le_antisymm hr.2 (hrr ▸ hr'.1)
    rw [hrs] at hrt
    exact h1.ne hrt.symm
  have h1 := key g hg hinj h01
  have h2 := key (fun r => 1 - g r) (continuousOn_const.sub hg)
    (fun r hr r' hr' h h' => hinj r hr r' hr' (by simpa using h)
      ⟨by linarith [h'.2], by linarith [h'.1]⟩) ⟨by linarith [h01.2], by linarith [h01.1]⟩
  refine ⟨?_, not_lt.1 h1⟩
  rcases le_max_iff.1 (not_lt.1 h2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- The side of the edge from `u` to `v` on which a vertex lies: `1` when it can be joined to `v`
without this edge, and `0` otherwise. -/
noncomputable def vertexSide (G : SimpleGraph V) (u v w : V) : ℝ :=
  if (G.deleteEdges {s(u, v)}).Reachable v w then 1 else 0

/-- The side of the edge from `u` to `v` on which a point of the metric graph lies, read linearly
along the edges. -/
noncomputable def side (u v : V) (p : MetricGraph G) : ℝ :=
  p.1.sum fun w r => r * vertexSide G u v w

/-- Along an edge the side is linear. -/
theorem side_eq {u v a b : V} {t : ℝ} {p : MetricGraph G}
    (hp : Finsupp.single a (1 - t) + Finsupp.single b t = p.1) :
    side u v p = (1 - t) * vertexSide G u v a + t * vertexSide G u v b := by
  rw [side, ← hp, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index
    (by simp), Finsupp.sum_single_index (by simp)]

/-- The side changes by at most twice the distance of two points. -/
theorem abs_side_sub_le (u v : V) {p q : MetricGraph G} {r : ℝ} (hr : 0 ≤ r)
    (h : edist p q = ENNReal.ofReal r) : |side u v p - side u v q| ≤ 2 * r := by
  have h1 : ENNReal.ofReal (edgeGap p q) ≤ edist p q :=
    le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, _⟩ => by
      have h2 := halfTotal_le_brokenLength x n
      rwa [h0, hn] at h2
  have h2 : edgeGap p q ≤ r := by rwa [h, ENNReal.ofReal_le_ofReal_iff hr] at h1
  have h3 : side u v p - side u v q = (p.1 - q.1).sum fun w r => r * vertexSide G u v w :=
    (Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _).symm
  have h4 : |(p.1 - q.1).sum fun w r => r * vertexSide G u v w| ≤
      (p.1 - q.1).sum fun _ r => |r| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [vertexSide]
    split_ifs <;> simp
  rw [h3]
  refine h4.trans ?_
  have h5 : edgeGap p q = ((p.1 - q.1).sum fun _ r => |r|) / 2 := rfl
  linarith

/-- The side is continuous along a geodesic. -/
theorem continuousOn_side (u v : V) {γ : ℝ → MetricGraph G} {L : ℝ} {x y : MetricGraph G}
    (hγ : EMetric.IsGeodesic γ L x y) : ContinuousOn (fun t => side u v (γ t)) (Icc 0 L) :=
  Metric.continuousOn_iff.2 fun t ht ε hε => ⟨ε / 2, half_pos hε, fun s hs hst => by
    rw [Real.dist_eq] at hst ⊢
    linarith [abs_side_sub_le u v (abs_nonneg (s - t)) (hγ.2.2.2 s hs t ht)]⟩

/-- The first end of an edge of a tree lies on the side `0`. -/
theorem vertexSide_left (hG : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    vertexSide G u v u = 0 :=
  if_neg fun h => isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG huv) h.symm

/-- The second end of an edge lies on the side `1`. -/
theorem vertexSide_right (u v : V) : vertexSide G u v v = 1 :=
  if_pos (Reachable.refl v)

/-- In a tree the points at which the side of an edge lies strictly between `0` and `1` are the
inner points of this edge. -/
theorem eq_single_add_single (hG : G.IsAcyclic) {u v : V} (huv : G.Adj u v) {p : MetricGraph G}
    (h01 : side u v p ∈ Ioo 0 1) :
    p.1 = Finsupp.single u (1 - side u v p) + Finsupp.single v (side u v p) := by
  have hadj : ∀ a b, G.Adj a b → s(a, b) ≠ s(u, v) → vertexSide G u v a = vertexSide G u v b :=
    fun a b hab hne => by
      have h : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdges_adj.2 ⟨hab, hne⟩
      unfold vertexSide
      split_ifs with h1 h2 h2
      exacts [rfl, absurd (h1.trans h.reachable) h2, absurd (h2.trans h.symm.reachable) h1, rfl]
  obtain ⟨a, b, hab, ⟨t, -, hp⟩, -⟩ := p.2
  have hside := side_eq (u := u) (v := v) hp
  by_cases hne : vertexSide G u v a = vertexSide G u v b
  · exfalso
    rw [hne, ← add_mul, sub_add_cancel, one_mul] at hside
    rw [hside, vertexSide] at h01
    split_ifs at h01 <;> simp at h01
  · have hab' : G.Adj a b := hab.resolve_left fun h => hne (h ▸ rfl)
    have he : s(a, b) = s(u, v) := not_not.1 fun h => hne (hadj a b hab' h)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [vertexSide_left hG huv, vertexSide_right, mul_zero, zero_add, mul_one] at hside
      rw [hside]
      exact hp.symm
    · rw [vertexSide_left hG huv, vertexSide_right, mul_zero, add_zero, mul_one] at hside
      rw [hside, sub_sub_cancel]
      exact hp.symm.trans (add_comm _ _)

/-- In a tree the side of an edge tells the points of the edge apart from all others. -/
theorem eq_of_side_eq (hG : G.IsAcyclic) {u v : V} (huv : G.Adj u v) {p q : MetricGraph G}
    (h : side u v p = side u v q) (h01 : side u v p ∈ Ioo 0 1) : p = q :=
  Subtype.ext (by
    rw [eq_single_add_single hG huv h01, eq_single_add_single hG huv (h ▸ h01), h])

/-- The image of a geodesic is closed. -/
theorem isClosed_image {γ : ℝ → MetricGraph G} {L : ℝ} {x y : MetricGraph G}
    (hγ : EMetric.IsGeodesic γ L x y) : IsClosed (γ '' Icc 0 L) := by
  have h : Isometry fun t : Icc 0 L => γ t := fun s t => by
    rw [hγ.2.2.2 s s.2 t t.2, ← Real.dist_eq, ← edist_dist]
    rfl
  rw [image_eq_range]
  exact (isCompact_range h.continuous).isClosed

/-- In a tree a point of a side of a geodesic triangle which is not a vertex lies on one of the
other two sides. -/
theorem mem_of_forall_ne (hG : G.IsAcyclic) {x y z : MetricGraph G} {α β γ : ℝ → MetricGraph G}
    {a b c : ℝ} (hα : EMetric.IsGeodesic α a x y) (hβ : EMetric.IsGeodesic β b y z)
    (hγ : EMetric.IsGeodesic γ c z x) {s : ℝ} (hs : s ∈ Icc 0 a)
    (hv : ∀ w, α s ≠ ofVertex w) : α s ∈ β '' Icc 0 b ∪ γ '' Icc 0 c := by
  obtain ⟨u, v, huv, ⟨t, ht, hp⟩, -⟩ := (α s).2
  have hadj : G.Adj u v := huv.resolve_left fun h => hv u (Subtype.ext (by
    refine hp.symm.trans ?_
    simp [← h, ofVertex]))
  have ht0 : t ≠ 0 := fun h => hv u (Subtype.ext (by
    refine hp.symm.trans ?_
    simp [h, ofVertex]))
  have ht1 : t ≠ 1 := fun h => hv v (Subtype.ext (by
    refine hp.symm.trans ?_
    simp [h, ofVertex]))
  have hside : side u v (α s) = t := by
    rw [side_eq hp, vertexSide_left hG hadj, vertexSide_right, mul_zero, zero_add, mul_one]
  have h01 : side u v (α s) ∈ Ioo 0 1 := by
    rw [hside]
    exact ⟨ht.1.lt_of_ne ht0.symm, ht.2.lt_of_ne ht1⟩
  -- a path whose ends lie on different sides passes through the point
  have hpass : ∀ {δ : ℝ → MetricGraph G} {d : ℝ} {p q : MetricGraph G},
      EMetric.IsGeodesic δ d p q → side u v (α s) ∈ uIcc (side u v p) (side u v q) →
        α s ∈ δ '' Icc 0 d := by
    intro δ d p q hδ h
    rw [← hδ.2.1, ← hδ.2.2.1] at h
    have hcont := continuousOn_side u v hδ
    rw [← uIcc_of_le hδ.1] at hcont
    obtain ⟨r, hr, hrs⟩ := intermediate_value_uIcc hcont h
    rw [uIcc_of_le hδ.1] at hr
    exact ⟨r, hr, (eq_of_side_eq hG hadj hrs.symm h01).symm⟩
  have hxy : side u v (α s) ∈ uIcc (side u v x) (side u v y) := by
    have h := mem_uIcc_of_injective hs (continuousOn_side u v hα) (fun r hr r' hr' h h' => by
      have he := hα.2.2.2 r hr r' hr'
      rw [eq_of_side_eq hG hadj h h', PseudoEMetricSpace.edist_self, eq_comm,
        ENNReal.ofReal_eq_zero] at he
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm he (abs_nonneg _)))) h01
    rwa [hα.2.1, hα.2.2.1] at h
  rcases le_total (side u v (α s)) (side u v z) with h | h <;>
    rcases mem_uIcc.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr (hpass hγ (mem_uIcc.2 (.inr ⟨h1, h⟩)))
  · exact .inl (hpass hβ (mem_uIcc.2 (.inl ⟨h1, h⟩)))
  · exact .inl (hpass hβ (mem_uIcc.2 (.inr ⟨h, h2⟩)))
  · exact .inr (hpass hγ (mem_uIcc.2 (.inl ⟨h, h2⟩)))

/-- **Trees are hyperbolic with `δ = 0`**: in the metric realisation of a tree every side of a
geodesic triangle is contained in the union of the other two. -/
theorem isSlimHyperbolic_zero (hG : G.IsTree) : EMetric.IsSlimHyperbolic (MetricGraph G) 0 := by
  refine ⟨exists_isGeodesic hG.connected, fun x y z α β γ a b c hα hβ hγ s hs => ?_⟩
  suffices h : α s ∈ β '' Icc 0 b ∪ γ '' Icc 0 c from ⟨α s, h, by simp⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact .inr ⟨c, ⟨hγ.1, le_rfl⟩, hγ.2.2.1.trans hα.2.1.symm⟩
  -- a vertex is a limit of other points of the side
  refine ((isClosed_image hβ).union (isClosed_image hγ)).closure_subset
    (EMetric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ0, hδ1, hδs, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ s ∧ ENNReal.ofReal δ < ε := by
    obtain ⟨ρ, hρ, hρε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
    refine ⟨min ρ (min (1 / 2) s), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt ?_
      rwa [ENNReal.ofReal_coe_nnreal]
  have hnear : ∀ r, s - δ ≤ r → r ≤ s → (∀ w, α r ≠ ofVertex w) →
      ∃ q ∈ β '' Icc 0 b ∪ γ '' Icc 0 c, EDist.edist (α s) q < ε := fun r hr hrs hv => by
    have hr' : r ∈ Icc 0 a := ⟨by linarith, hrs.trans hs.2⟩
    refine ⟨α r, mem_of_forall_ne hG.isAcyclic hα hβ hγ hr' hv, ?_⟩
    rw [hα.2.2.2 s hs r hr', abs_of_nonneg (sub_nonneg.2 hrs)]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hδ
  by_contra hcon
  have hvert : ∀ r, s - δ ≤ r → r ≤ s → ∃ w, α r = ofVertex w := fun r hr hrs => by
    by_contra! hv
    exact hcon (hnear r hr hrs hv)
  obtain ⟨v, hv⟩ := hvert (s - δ) le_rfl (by linarith)
  obtain ⟨w, hw⟩ := hvert s (by linarith) le_rfl
  have h := hα.2.2.2 s hs (s - δ) ⟨by linarith, by linarith [hs.2]⟩
  rw [hv, hw, edist_ofVertex hG.connected, sub_sub_cancel, abs_of_pos hδ0] at h
  have h' : (G.dist w v : ℝ) = δ := by
    have h2 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ0.le] at h2
  have h0 : 0 < G.dist w v := by exact_mod_cast h' ▸ hδ0
  have h1 : G.dist w v < 1 := by exact_mod_cast h' ▸ hδ1
  omega

end Checks.TreeTriangles
