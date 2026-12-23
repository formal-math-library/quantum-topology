/-
The ends of the components of an ideal triangulation at the punctures.
-/
import Canon.Lemmas.Checks.BonahonLiu.Reindexing
import Canon.Lemmas.Checks.PunctureElements
import Canon.Lemmas.FareySet.CuspPoint
import Canon.QuantumTeichmuller.CuspElements

/-!
# Ends of an edge at a puncture

Let the surface be the complement of a finite set `P` of punctures in a compact surface `K`, with
an ideal triangulation.  Bonahon and Liu (page 9) attach to a puncture `m` and a component `γ` of
the triangulation the number of ends of the arc `γ` that converge to `m`.  In
`FareySet.IdealTriangulation.cuspEndCount` the number is read on the cusps of the universal cover.
Here the two are shown to be the same number.

## Main results

* `Checks.BonahonLiu.cuspEndCount_eq_endsAt`: the agreement.
-/

open Filter Topology Set

namespace Checks.BonahonLiu

open FareySet FareySet.IdealTriangulation PunctureElements

/-! ### Parametrisations of an open arc -/

/-- The end of the open unit interval at `0`, in the order. -/
theorem comap_zero_eq_atBot :
    comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0) = atBot := by
  rw [← comap_coe_Ioo_nhdsGT (0 : ℝ) 1, nhdsWithin, comap_inf, comap_principal]
  refine (inf_eq_left.2 ?_).symm
  rw [le_principal_iff]
  exact univ_mem' fun t => t.2.1

/-- The end of the open unit interval at `1`, in the order. -/
theorem comap_one_eq_atTop :
    comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1) = atTop := by
  rw [← comap_coe_Ioo_nhdsLT (0 : ℝ) 1, nhdsWithin, comap_inf, comap_principal]
  refine (inf_eq_left.2 ?_).symm
  rw [le_principal_iff]
  exact univ_mem' fun t => t.2.2

/-- The number of ends at a point does not depend on the parametrisation of the arc. -/
theorem endsAt_comp {K : Type*} [TopologicalSpace K] (γ : Ioo (0 : ℝ) 1 → K) (m : K)
    {u : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1} (hu : Continuous u) (hb : Function.Bijective u) :
    endsAt (γ ∘ u) m = endsAt γ m := by
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : Inhabited (Ioo (0 : ℝ) 1) := Classical.inhabited_of_nonempty this
  rw [endsAt, endsAt]
  rcases hu.strictMono_of_inj hb.1 with h | h
  · have h0 : map u atBot = atBot := (h.orderIsoOfSurjective u hb.2).map_atBot
    have h1 : map u atTop = atTop := (h.orderIsoOfSurjective u hb.2).map_atTop
    rw [← tendsto_map'_iff, ← tendsto_map'_iff, h0, h1]
  · have h0 : map u atBot = atTop :=
      (h.dual_right.orderIsoOfSurjective (OrderDual.toDual ∘ u) hb.2).map_atBot
    have h1 : map u atTop = atBot :=
      (h.dual_right.orderIsoOfSurjective (OrderDual.toDual ∘ u) hb.2).map_atTop
    rw [← tendsto_map'_iff, ← tendsto_map'_iff, h0, h1, add_comm]

/-! ### The agreement -/

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K} {E : Type*} [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}

/-- **Agreement with the page.**  Let `T` record the ideal triangulation `T₀` of the complement of
the punctures `P`, and let the open arc `γ` be its component of index `i`.  The number of ends of
`i` at the cusp `c` is the number of ends of `γ` that converge to the puncture under `c`. -/
theorem cuspEndCount_eq_endsAt (T : FareySet.IdealTriangulation G p cusp ι) (hP : P.Finite)
    {n : ℕ} {T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι} (h : Records T T₀)
    {i : ι} {γ : Ioo (0 : ℝ) 1 → {x : K // x ∉ P}} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hr : range γ = T₀.edgeSet i) (c : C) :
    T.cuspEndCount c i = endsAt (fun t => (γ t : K)) (T.cuspPoint hP c) := by
  obtain ⟨π, hπ, hL⟩ := h
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective i
  obtain ⟨θ, hθ, hθγ⟩ := exists_reparam T₀ f k hγ fun t => hr ▸ mem_range_self t
  have hbij : Function.Bijective θ := by
    refine ⟨fun s t hst => hinj (by rw [← hθγ, ← hθγ, hst]), fun t => ?_⟩
    have ht : edgeArc T₀ f k t ∈ range γ := by
      rw [hr, ← range_edgeArc]
      exact mem_range_self t
    obtain ⟨s, hs⟩ := ht
    exact ⟨s, (isClosedEmbedding_edgeArc T₀ f k).injective (by rw [hθγ, hs])⟩
  have e : (fun t => (γ t : K)) = (fun t => (edgeArc T₀ f k t).1) ∘ θ :=
    funext fun t => congrArg Subtype.val (hθγ t).symm
  rw [e, endsAt_comp _ _ hθ hbij]
  obtain ⟨v, x, y, hc, hq⟩ := hπ.surj (f, k)
  obtain ⟨L, -, hpL, hv, hx, -⟩ := hL v x y hc
  rw [hq] at hpL hv hx
  have hlab := hπ.label_eq v x y hc
  rw [hq] at hlab
  have horb : ∀ d, d ∈ MulAction.orbit G c ↔ T.cuspPoint hP d = T.cuspPoint hP c := fun d =>
    ⟨fun ⟨g, hg⟩ => hg ▸ T.cuspPoint_smul hP g c,
      fun hd => T.exists_smul_eq_of_cuspPoint_eq hP hπ hL hd⟩
  have t0 : Tendsto (fun t => (edgeArc T₀ f k t).1) (comap Subtype.val (𝓝 0))
      (𝓝 (T.cuspPoint hP v)) := by
    refine ((T.tendsto_cuspPoint hP v).comp (hv.comp (tendsto_sideArc_zero k))).congr fun t => ?_
    exact congrArg Subtype.val (hpL _)
  have t1 : Tendsto (fun t => (edgeArc T₀ f k t).1) (comap Subtype.val (𝓝 1))
      (𝓝 (T.cuspPoint hP x)) := by
    refine ((T.tendsto_cuspPoint hP x).comp (hx.comp (tendsto_sideArc_one k))).congr fun t => ?_
    exact congrArg Subtype.val (hpL _)
  have := neBot_comap_zero
  have := neBot_comap_one
  have i0 : Tendsto (fun t => (edgeArc T₀ f k t).1) (comap Subtype.val (𝓝 0))
      (𝓝 (T.cuspPoint hP c)) ↔ v ∈ MulAction.orbit G c := by
    rw [horb]
    exact ⟨fun h => tendsto_nhds_unique t0 h, fun h => h ▸ t0⟩
  have i1 : Tendsto (fun t => (edgeArc T₀ f k t).1) (comap Subtype.val (𝓝 1))
      (𝓝 (T.cuspPoint hP c)) ↔ x ∈ MulAction.orbit G c := by
    rw [horb]
    exact ⟨fun h => tendsto_nhds_unique t1 h, fun h => h ▸ t1⟩
  classical
  rw [T.cuspEndCount_eq c hlab, endsAt, ← comap_zero_eq_atBot, ← comap_one_eq_atTop]
  exact congrArg₂ (· + ·) (if_congr i0.symm rfl rfl) (if_congr i1.symm rfl rfl)

end Checks.BonahonLiu
