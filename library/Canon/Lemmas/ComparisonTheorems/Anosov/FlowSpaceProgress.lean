/-
The lines of a flow space make linear progress in the group.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.FlowProgress
import Canon.Lemmas.ComparisonTheorems.Anosov.LineEnds
import Canon.Lemmas.ComparisonTheorems.Anosov.LinePairs
import Canon.FurtherNotions.FlowSpace

/-!
# The progress of the lines of a flow space

The group carries the ends of a flow line to those of its image.  The time between two points of a
flow line is at most linear in the word distance of translates of a compact set in which they lie,
and some flow line meets a large compact set and its translate by a given element.

* `ComparisonTheorems.Anosov.FlowSpace.ends_smul`
* `ComparisonTheorems.Anosov.FlowSpace.exists_abs_le_wordLength`
* `ComparisonTheorems.Anosov.FlowSpace.exists_isCompact_flow`
-/

open Filter FockGoncharov Set SimpleGraph Topology

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G} {U : Type*} [MetricSpace U] [MulAction G U]

/-- Multiplication from the left keeps the distances in the Cayley graph. -/
theorem dist_mul_left (hgen : Subgroup.closure S = ⊤) (g a b : G) :
    (mulCayley S).dist (g * a) (g * b) = (mulCayley S).dist a b := by
  rw [← wordLength_inv_mul hgen, ← wordLength_inv_mul hgen, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- A set that runs to a point of the boundary is close to the orbit along a geodesic ray. -/
theorem RunsTo.exists_dist_le {H : Set U} {u : U} {x : GroupBoundary S} (h : RunsTo H u x) :
    ∃ r : GeodesicRay S, r.endpoint = x ∧ ∃ D : ℝ, (∀ i, ∃ v ∈ H, dist v (r.1 i • u) ≤ D) ∧
      ∀ v ∈ H, ∃ i, dist v (r.1 i • u) ≤ D := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, Metric.hausdorffDist H (range fun i => r.1 i • u) + 1, fun i => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, hvi⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (mem_range_self i) (lt_add_one _) h
    exact ⟨v, hv, hvi.le⟩
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hv (lt_add_one _) h
    exact ⟨i, hi.le⟩

/-- The group moves a set and the point to which it runs. -/
theorem RunsTo.smul [IsIsometricSMul G U] {H : Set U} {u : U} {x : GroupBoundary S}
    (h : RunsTo H u x) (g : G) : RunsTo ((g • ·) '' H) u (g • x) := by
  obtain ⟨r, rfl, h⟩ := h
  refine ⟨g • r, rfl, ?_⟩
  have h1 : (range fun i => (g • r).1 i • u) = (g • ·) '' range fun i => r.1 i • u := by
    rw [← range_comp]
    exact congrArg range (funext fun i => mul_smul g (r.1 i) u)
  rwa [h1, Metric.hausdorffEDist_image (isometry_smul U g)]

/-- A set runs to one point only. -/
theorem RunsTo.eq [ProperSpace U] [IsIsometricSMul G U] [ProperlyDiscontinuousSMul G U]
    (hgen : Subgroup.closure S = ⊤) {H : Set U} {u v : U} {x y : GroupBoundary S}
    (h : RunsTo H u x) (h' : RunsTo H v y) : x = y := by
  obtain ⟨r, rfl, D, hr, -⟩ := h.exists_dist_le
  obtain ⟨s, rfl, E, -, hs⟩ := h'.exists_dist_le
  have hc := connected_mulCayley hgen
  obtain ⟨N, hN⟩ := exists_dist_le_of_isCompact (U := U) (dist_mul_left hgen) isCompact_singleton
    (isCompact_closedBall u (E + D + dist v u))
  have hij : ∀ i, ∃ j, (mulCayley S).dist (s.1 j) (r.1 i) ≤ N := fun i => by
    obtain ⟨w, hw, h1⟩ := hr i
    obtain ⟨j, h2⟩ := hs w hw
    refine ⟨j, hN (s.1 j) (r.1 i) (r.1 i • u) (inv_smul_smul _ _) ?_⟩
    rw [Metric.mem_closedBall]
    have h3 := dist_triangle_left (r.1 i • u) (s.1 j • v) w
    have h4 := dist_triangle (r.1 i • u) (s.1 j • v) (s.1 j • u)
    rw [dist_smul (s.1 j)] at h4
    have h5 := dist_smul (s.1 j)⁻¹ (r.1 i • u) (s.1 j • u)
    rw [inv_smul_smul] at h5
    linarith
  refine (endpoint_eq_endpoint hgen r s).2 ⟨2 * N + (mulCayley S).dist (r.1 0) (s.1 0), fun i => ?_⟩
  obtain ⟨j, hj⟩ := hij i
  have h1 := r.dist_eq hgen 0 i (Nat.zero_le i)
  have h2 := s.dist_eq hgen 0 j (Nat.zero_le j)
  have h3 : (mulCayley S).dist (s.1 j) (s.1 i) ≤ (j - i) + (i - j) := by
    rcases le_total i j with h | h
    · rw [SimpleGraph.dist_comm, s.dist_eq hgen i j h]
      omega
    · rw [s.dist_eq hgen j i h]
      omega
  have c1 := (mulCayley S).dist_comm (u := r.1 i) (v := s.1 j)
  have c2 := (mulCayley S).dist_comm (u := r.1 0) (v := s.1 0)
  have h4 := hc.dist_triangle (u := r.1 i) (v := s.1 j) (w := s.1 i)
  have h5 := hc.dist_triangle (u := r.1 0) (v := s.1 0) (w := r.1 i)
  have h6 := hc.dist_triangle (u := s.1 0) (v := s.1 j) (w := r.1 i)
  have h7 := hc.dist_triangle (u := s.1 0) (v := r.1 0) (w := s.1 j)
  have h8 := hc.dist_triangle (u := r.1 0) (v := r.1 i) (w := s.1 j)
  omega

namespace FlowSpace

variable (X : FlowSpace S U)
include X

/-- The group carries the ends of a flow line to those of its image. -/
theorem ends_smul (hgen : Subgroup.closure S = ⊤) (g : G) (u : U) :
    (X.ends (g • u)).1 = g • (X.ends u).1 := by
  have := X.properSpace
  have := X.isIsometricSMul
  have := X.properlyDiscontinuousSMul
  have h : ∀ I : Set ℝ, (X.flow · (g • u)) '' I = (g • ·) '' ((X.flow · u) '' I) := fun I => by
    rw [image_image]
    exact image_congr fun t _ => X.flow_smul t g u
  refine Prod.ext ?_ ?_
  · exact RunsTo.eq hgen (X.runsTo_fst (g • u)) (h _ ▸ (X.runsTo_fst u).smul g)
  · exact RunsTo.eq hgen (X.runsTo_snd (g • u)) (h _ ▸ (X.runsTo_snd u).smul g)

/-- **Linear progress** of the lines of a flow space. -/
theorem exists_abs_le_wordLength (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : ∃ L : ℝ, 0 < L ∧ ∀ K : Set U, IsCompact K → ∃ M, ∀ u ∈ K,
      ∀ t, ∀ g : G, g⁻¹ • X.flow t u ∈ K → |t| ≤ L * wordLength S g + M := by
  have := X.properSpace
  have := X.isIsometricSMul
  have := X.properlyDiscontinuousSMul
  have hc := connected_mulCayley hgen
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  obtain ⟨K₀, hK₀, hcov⟩ := X.exists_isCompact
  have hcov : ∀ u, ∃ g : G, g⁻¹ • u ∈ K₀ := fun u =>
    (hcov u).elim fun g hg => ⟨g⁻¹, by rwa [inv_inv]⟩
  obtain ⟨L, M, hL, h⟩ := exists_abs_le_dist X.flow (δ := δ)
    (R := fun u => {r | ∃ s : GeodesicRay S, s.endpoint = (X.ends u).1.2 ∧ s.1 = r}) hc
    (dist_mul_left hgen) hδ (fun g t u => X.flow_smul t g u) hK₀ hcov
    (by rintro u _ ⟨r, -, rfl⟩; exact r.dist_eq hgen)
    (by
      rintro g u _ ⟨r, hr, rfl⟩
      exact ⟨g • r, by rw [X.ends_smul hgen, Prod.smul_snd, ← hr]; rfl, rfl⟩)
    (fun u t => by simp only [(X.ends_eq_iff u (X.flow t u)).2 ⟨t, rfl⟩])
    (by
      rintro u _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
      exact (endpoint_eq_endpoint hgen r s).1 (hr.trans hs.symm))
    (fun u a => by
      obtain ⟨r, h0, hr⟩ := exists_ray_endpoint hG hS hgen (X.ends u).1.2 a
      exact ⟨r.1, ⟨r, hr, rfl⟩, h0⟩)
    (by
      rintro u _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs, D, h, -⟩ := (X.runsTo_snd u).exists_dist_le
      obtain ⟨E, hE⟩ := (endpoint_eq_endpoint hgen s r).1 (hs.trans hr.symm)
      obtain ⟨N, hN⟩ := exists_dist_le_of_isCompact (U := U) (dist_mul_left hgen)
        (isCompact_singleton (x := u)) (hK₀.cthickening (r := D))
      refine ⟨N + E, fun i => ?_⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, hti⟩ := h i
      obtain ⟨a, ha⟩ := hcov (X.flow t u)
      refine ⟨t, ht, a, ha, hc.dist_triangle.trans (add_le_add (hN a (s.1 i) (s.1 i • u)
        (inv_smul_smul _ _) ?_) (hE i))⟩
      refine Metric.mem_cthickening_of_dist_le _ _ _ _ ha ?_
      rwa [dist_smul, _root_.dist_comm])
    (C := 2 * δ) (by
      rintro u _ ⟨r, hr, rfl⟩ i
      have h1 : Tendsto (fun v => (X.ends v).1.2) (𝓝 u) (𝓝 r.endpoint) := by
        rw [hr]
        exact ((continuous_snd.comp continuous_subtype_val).comp
          X.isQuotientMap_ends.continuous).tendsto u
      filter_upwards [h1.eventually (exists_nhds_dist_le hδ hS hgen r i)] with v hv
      rintro _ ⟨s, hs, rfl⟩ h0
      rw [SimpleGraph.dist_comm]
      exact hv s h0 hs)
  refine ⟨L, hL, fun K hK => ?_⟩
  obtain ⟨N, hN⟩ := exists_dist_le_of_isCompact (dist_mul_left hgen) hK₀ hK
  refine ⟨L * (N + N) + M, fun u hu t g hg => ?_⟩
  obtain ⟨a, ha⟩ := hcov u
  obtain ⟨b, hb⟩ := hcov (X.flow t u)
  have h1 := hN 1 a u ha (by rwa [inv_one, one_smul])
  have h2 := hN g b _ hb hg
  have h3 := hc.dist_triangle (u := a) (v := 1) (w := b)
  have h4 := hc.dist_triangle (u := 1) (v := g) (w := b)
  have h5 := wordLength_inv_mul hgen 1 g
  rw [inv_one, one_mul] at h5
  rw [SimpleGraph.dist_comm] at h1
  have h6 : ((mulCayley S).dist a b : ℝ) ≤ wordLength S g + (N + N) := by
    rw [h5]
    exact_mod_cast (by omega : (mulCayley S).dist a b ≤ (mulCayley S).dist 1 g + (N + N))
  have h7 := h u t a b ha hb
  have h8 := mul_le_mul_of_nonneg_left h6 hL.le
  linarith

/-- The map of a point to the ends of its flow line is open. -/
theorem isOpenMap_ends : IsOpenMap X.ends := fun V hV => by
  have h : X.ends ⁻¹' (X.ends '' V) = ⋃ t, X.flow t ⁻¹' V := by
    ext u
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨t, rfl⟩ := (X.ends_eq_iff u v).1 h.symm
      exact ⟨t, hv⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, ht, ((X.ends_eq_iff u _).2 ⟨t, rfl⟩).symm⟩
  rw [← X.isQuotientMap_ends.isOpen_preimage, h]
  exact isOpen_iUnion fun t => hV.preimage (X.flow.continuous continuous_const continuous_id)

/-- For every element `g` of an infinite group some flow line meets both a given large compact set
and its translate by `g`. -/
theorem exists_isCompact_flow [Infinite G] (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : ∃ K : Set U, IsCompact K ∧
      (∀ u, ∃ g : G, g⁻¹ • u ∈ interior K) ∧ ∀ g : G, ∃ u ∈ K, ∃ t, g⁻¹ • X.flow t u ∈ K := by
  have := X.properSpace
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  have hline : ∀ g : G, ∃ γ : FlowSpace.Line (wordLength S), wordLength S (γ 0) ≤ 4 * δ ∧
      ∃ n : ℤ, wordLength S (g⁻¹ * γ n) ≤ 4 * δ := fun g => by
    obtain ⟨c, hc, h0, h1⟩ := exists_line_near_pair (connected_mulCayley hgen)
      (finite_setOf_dist_mulCayley_le hgen hS) hδ (exists_line_through hS hgen) 1 g
    refine ⟨⟨c, fun i j => ?_⟩, by simpa [← wordLength_inv_mul hgen] using h0, _,
      by simpa [← wordLength_inv_mul hgen] using h1⟩
    rw [wordLength_inv_mul hgen]
    rcases le_total i j with h | h
    · have := hc i j h
      omega
    · have := hc j i h
      rw [SimpleGraph.dist_comm]
      omega
  have he := isEndMap_lineEnds hG hS hgen
  obtain ⟨γ, -, -⟩ := hline 1
  obtain ⟨u₀, -⟩ := X.isQuotientMap_ends.surjective (lineEnds hgen γ)
  obtain ⟨n, hn⟩ := (he.isCompact_core (isProperLength_wordLength hS hgen)
    (4 * δ)).elim_directed_cover (fun n : ℕ => X.ends '' Metric.ball u₀ n)
    (fun n => X.isOpenMap_ends _ Metric.isOpen_ball)
    (fun p _ => by
      obtain ⟨u, rfl⟩ := X.isQuotientMap_ends.surjective p
      obtain ⟨n, hn⟩ := exists_nat_gt (dist u u₀)
      exact mem_iUnion.2 ⟨n, u, hn, rfl⟩)
    (directed_of_isDirected_le fun i j h =>
      image_mono (Metric.ball_subset_ball (by exact_mod_cast h)))
  obtain ⟨K₀, hK₀, hcov⟩ := X.exists_isCompact
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_ball u₀
  have hn' : Metric.ball u₀ n ⊆ Metric.closedBall u₀ (max n R) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨Metric.closedBall u₀ (max n R), isCompact_closedBall _ _, fun u => ?_, fun g => ?_⟩
  · obtain ⟨g, hg⟩ := hcov u
    refine ⟨g⁻¹, Metric.ball_subset_interior_closedBall ?_⟩
    rw [inv_inv]
    exact Metric.ball_subset_ball (le_max_right _ _) (hR hg)
  · obtain ⟨γ, h0, k, hk⟩ := hline g
    obtain ⟨u, hu, hγ⟩ := hn ⟨γ, h0, rfl⟩
    obtain ⟨v, hv, hγ'⟩ := hn ⟨g⁻¹ • γ.shift k, by simpa using hk, rfl⟩
    rw [he.map_smul, he.map_shift, ← hγ] at hγ'
    have h1 : X.ends (g⁻¹ • u) = X.ends v := (Subtype.ext (X.ends_smul hgen g⁻¹ u)).trans hγ'.symm
    obtain ⟨t, rfl⟩ := (X.ends_eq_iff _ _).1 h1
    exact ⟨u, hn' hu, t, by rw [← X.flow_smul]; exact hn' hv⟩

end FlowSpace

end ComparisonTheorems.Anosov
