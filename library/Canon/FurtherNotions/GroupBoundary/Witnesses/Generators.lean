/-
The boundary of a hyperbolic group for two finite generating sets.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.LineEnds
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredOfSlim

/-!
# The boundary for two finite generating sets

Near each geodesic ray of a hyperbolic group for one finite generating set runs a ray for each other
finite generating set.  This identifies the two boundaries, with their topologies and the actions of
the group.

## Main results

* `ComparisonTheorems.Anosov.isQuotientMap_rays_from`: the rays from one element suffice.
* `ComparisonTheorems.Anosov.exists_homeomorph_generators`: the boundary does not depend on the
  generators.
-/

open Filter FockGoncharov SimpleGraph MetricGraph Topology

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S T : Set G}

/-- Geodesic edge-paths for two finite generating sets of a hyperbolic group that join the same
elements stay near each other. -/
theorem exists_walk_near (hG : Group.IsWordHyperbolic G) (hSg : Subgroup.closure S = ⊤)
    (hS : S.Finite) (hT : T.Finite) (hTg : Subgroup.closure T = ⊤) :
    ∃ R : ℕ, ∀ (a b : G) (p : (mulCayley S).Walk a b) (q : (mulCayley T).Walk a b),
      p.length = (mulCayley S).dist a b → q.length = (mulCayley T).dist a b →
      ∀ j ≤ q.length, ∃ i ≤ p.length, (mulCayley T).dist (q.getVert j) (p.getVert i) ≤ R := by
  obtain ⟨B, hB⟩ := Group.exists_dist_le_mul_dist hT hTg hSg
  obtain ⟨B', hB'⟩ := Group.exists_dist_le_mul_dist hS hSg hTg
  obtain ⟨R, hR⟩ := hG.exists_shadow hT hTg (connected_mulCayley hSg) id (L := B + B') (C := 0)
    (D := 0) (fun a b => (hB a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B B')))
    (fun a b => (hB' a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_left B' B)))
    (fun _ _ _ _ v _ => ⟨v, by simp⟩)
  refine ⟨R, fun a b p q hp hq j hj => ?_⟩
  obtain ⟨γ, hγ, hγj⟩ := exists_isGeodesic_through (connected_mulCayley hTg) q hq hj
  obtain ⟨v, hv, g, hg, h⟩ := (hR a b p hp γ _ hγ).1 j ⟨by positivity, by exact_mod_cast hj⟩
  obtain rfl : v = g := by simpa [(connected_mulCayley hSg).dist_eq_zero_iff] using hg
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [hγj, edist_ofVertex (connected_mulCayley hTg), ENNReal.ofReal_natCast] at h
  exact ⟨i, hi, by exact_mod_cast h⟩

/-- The beginning of a geodesic ray is a geodesic edge-path. -/
theorem exists_walk_eq_ray (hgen : Subgroup.closure S = ⊤) (r : GeodesicRay S) (n : ℕ) :
    ∃ p : (mulCayley S).Walk (r.1 0) (r.1 n), p.length = n ∧ ∀ i ≤ n, p.getVert i = r.1 i := by
  induction n with
  | zero => exact ⟨.nil, rfl, fun i hi => by rw [Nat.le_zero.1 hi]; rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, h⟩ := ih
    have hadj : (mulCayley S).Adj (r.1 n) (r.1 (n + 1)) := dist_eq_one_iff_adj.1 (by
      rw [r.dist_eq hgen n (n + 1) (by omega), Nat.add_sub_cancel_left])
    refine ⟨p.concat hadj, by simp [hp], fun i hi => ?_⟩
    rw [Walk.concat_eq_append, Walk.getVert_append, hp]
    split_ifs with h'
    · exact h i h'.le
    · obtain rfl | rfl : i = n ∨ i = n + 1 := by omega
      · simp
      · simp

/-- Near each geodesic ray for one finite generating set runs one for each other. -/
theorem exists_ray_near_ray (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) (hT : T.Finite) (hTg : Subgroup.closure T = ⊤) :
    ∃ R, ∀ r : GeodesicRay S, ∃ s : GeodesicRay T, s.1 0 = r.1 0 ∧
      (∀ i, ∃ j, (mulCayley T).dist (r.1 i) (s.1 j) ≤ R) ∧
      ∀ j, ∃ i, (mulCayley T).dist (r.1 i) (s.1 j) ≤ R := by
  obtain ⟨R, hR⟩ := exists_walk_near hG hSg hS hT hTg
  obtain ⟨R', hR'⟩ := exists_walk_near hG hTg hT hS hSg
  obtain ⟨B, hB⟩ := Group.exists_dist_le_mul_dist hS hSg hTg
  obtain ⟨B', hB'⟩ := Group.exists_dist_le_mul_dist hT hTg hSg
  have hc := connected_mulCayley hTg
  refine ⟨R + B * R', fun r => ?_⟩
  choose p hp hpr using exists_walk_eq_ray hSg r
  have hpd (n : ℕ) : (p n).length = (mulCayley S).dist (r.1 0) (r.1 n) := by
    rw [hp, r.dist_eq hSg 0 n (by omega), Nat.sub_zero]
  choose q hq using fun n => hc.exists_walk_length_eq_dist (r.1 0) (r.1 n)
  -- the edge-paths for `T` from `r 0` to `r n` become long
  have hle : ∀ n, n ≤ B' * (q n).length := fun n => by
    have h1 := r.dist_eq hSg 0 n (by omega)
    have h2 := hB' (r.1 0) (r.1 n)
    rw [hq]
    omega
  have hlen : Tendsto (fun n => (q n).length) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (B' * b + 1)).mono fun n hn => by
      by_contra! h
      have := Nat.mul_le_mul_left B' h.le
      have := hle n
      omega
  obtain ⟨U, hU, s, h0, hs, h⟩ :=
    exists_ray_limit hc (finite_setOf_dist_mulCayley_le hTg hT) q hq hlen
  refine ⟨⟨s, fun i j hij => by rw [wordLength_inv_mul hTg]; exact hs i j hij⟩, h0, fun i => ?_,
    fun j => ?_⟩
  · -- the index of the point of `q n` near `r i` is bounded
    have e1 : ∀ᶠ n in (U : Filter ℕ), i ≤ n := hU (eventually_ge_atTop i)
    obtain ⟨n, hn, hn'⟩ := (e1.and ((eventually_all_finite
      (Set.finite_Iic (B * i + B * R'))).2 fun j _ => h j)).exists
    obtain ⟨j, hj, h1⟩ := hR' _ _ (q n) (p n) (hq n) (hpd n) i (by rw [hp]; exact hn)
    rw [hpr n i hn] at h1
    have h2 := (hB _ _).trans (Nat.mul_le_mul_left B h1)
    have h3 := ((q n).dist_getVert_of_length_eq_dist (hq n) hc hj).1
    have h4 := hc.dist_triangle (u := r.1 0) (v := r.1 i) (w := (q n).getVert j)
    have h5 := hB (r.1 0) (r.1 i)
    rw [r.dist_eq hSg 0 i (by omega), Nat.sub_zero] at h5
    refine ⟨j, ?_⟩
    show (mulCayley T).dist _ (s j) ≤ _
    rw [← hn' j (Set.mem_Iic.2 (by omega))]
    exact h2.trans (Nat.le_add_left _ _)
  · obtain ⟨n, hn, hnj⟩ := ((h j).and (hU (hlen.eventually_ge_atTop j))).exists
    obtain ⟨i, hi, hij⟩ := hR _ _ (p n) (q n) (hpd n) (hq n) j hnj
    refine ⟨i, ?_⟩
    rw [← hpr n i (hi.trans (hp n).le), SimpleGraph.dist_comm]
    show (mulCayley T).dist (s j) _ ≤ _
    rw [← hn]
    exact hij.trans (Nat.le_add_right _ _)

/-- The sequence `r` of elements stays near the sequence `s`. -/
def RunsNear (S : Set G) (r s : ℕ → G) : Prop :=
  ∃ D, ∀ i, ∃ j, wordLength S ((r i)⁻¹ * s j) ≤ D

/-- Staying near is transitive. -/
theorem RunsNear.trans (hSg : Subgroup.closure S = ⊤) {q r s : ℕ → G} (h : RunsNear S q r)
    (h' : RunsNear S r s) : RunsNear S q s := by
  obtain ⟨D, h⟩ := h
  obtain ⟨D', h'⟩ := h'
  simp only [wordLength_inv_mul hSg] at h h'
  refine ⟨D + D', fun i => ?_⟩
  obtain ⟨j, hj⟩ := h i
  obtain ⟨k, hk⟩ := h' j
  refine ⟨k, ?_⟩
  rw [wordLength_inv_mul hSg]
  exact (connected_mulCayley hSg).dist_triangle.trans (add_le_add hj hk)

/-- Staying near does not depend on the finite generating set. -/
theorem RunsNear.of_generators (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    (hTg : Subgroup.closure T = ⊤) {r s : ℕ → G} (h : RunsNear S r s) : RunsNear T r s := by
  obtain ⟨B, hB⟩ := Group.exists_dist_le_mul_dist hS hSg hTg
  obtain ⟨D, h⟩ := h
  refine ⟨B * D, fun i => (h i).imp fun j hj => ?_⟩
  rw [wordLength_inv_mul hSg] at hj
  rw [wordLength_inv_mul hTg]
  exact (hB _ _).trans (Nat.mul_le_mul_left B hj)

/-- Two geodesic rays have the same end exactly when one stays near the other. -/
theorem endpoint_eq_iff_runsNear (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) (r s : GeodesicRay S) :
    r.endpoint = s.endpoint ↔ RunsNear S r.1 s.1 := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hSg
  rw [endpoint_eq_endpoint hSg]
  refine ⟨fun ⟨D, h⟩ => ⟨D, fun i => ⟨i, by rw [wordLength_inv_mul hSg]; exact h i⟩⟩,
    fun ⟨D, h⟩ => ⟨_, dist_ray_le (connected_mulCayley hSg) hδ (r.dist_eq hSg) (s.dist_eq hSg)
      (D := D) fun N => ⟨N, le_rfl, ?_⟩⟩⟩
  simpa only [wordLength_inv_mul hSg] using h N

/-- The rays that start at one element are a compact space, of which the boundary is a quotient. -/
theorem isQuotientMap_rays_from (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (g : G) : CompactSpace {r : GeodesicRay S // r.1 0 = g} ∧
      IsQuotientMap fun r : {r : GeodesicRay S // r.1 0 = g} => r.1.endpoint := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨h1, h2⟩ := isClosedMap_end (connected_mulCayley hgen)
    (finite_setOf_dist_mulCayley_le hgen hS) hδ (e := fun r : GeodesicRay S => r.1)
    ⟨⟨rfl⟩, Subtype.val_injective⟩ (range_val_geodesicRay hgen) isQuotientMap_endpoint
    (endpoint_eq_endpoint hgen) g
  refine ⟨h1, h2.isQuotientMap (isQuotientMap_endpoint.continuous.comp continuous_subtype_val)
    fun x => ?_⟩
  obtain ⟨r, h0, hr⟩ := exists_ray_endpoint hG hS hgen x g
  exact ⟨⟨r, h0⟩, hr⟩

variable (hG : Group.IsWordHyperbolic G) (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
  (hT : T.Finite) (hTg : Subgroup.closure T = ⊤)
include hG hS hSg hT hTg

/-- For geodesic rays, even for different generating sets, staying near is symmetric. -/
theorem RunsNear.symm {r : GeodesicRay S} {s : GeodesicRay T} (h : RunsNear T r.1 s.1) :
    RunsNear T s.1 r.1 := by
  obtain ⟨R, hR⟩ := exists_ray_near_ray hG hS hSg hT hTg
  obtain ⟨s', -, h1, h2⟩ := hR r
  have h3 : RunsNear T s'.1 r.1 := ⟨R, fun j => (h2 j).imp fun i hi => by
    rwa [wordLength_inv_mul hTg, SimpleGraph.dist_comm]⟩
  exact ((endpoint_eq_iff_runsNear hG hT hTg _ _).1
    ((endpoint_eq_iff_runsNear hG hT hTg _ _).2 (h3.trans hTg h)).symm).trans hTg h3

/-- There is a map of the boundary for `S` to that for `T` that sends the end of each ray to that of
the rays near it. -/
theorem exists_boundaryMap_generators : ∃ Φ : GroupBoundary S → GroupBoundary T,
    ∀ (r : GeodesicRay S) (s : GeodesicRay T), Φ r.endpoint = s.endpoint ↔ RunsNear T r.1 s.1 := by
  obtain ⟨R, hR⟩ := exists_ray_near_ray hG hS hSg hT hTg
  choose g _ hg hg' using hR
  choose f hf using (isQuotientMap_endpoint (S := S)).surjective
  have h1 (r : GeodesicRay S) : RunsNear T r.1 (g r).1 :=
    ⟨R, fun i => by simpa only [wordLength_inv_mul hTg] using hg r i⟩
  have h2 (r s : GeodesicRay S) (h : r.endpoint = s.endpoint) : RunsNear T r.1 s.1 :=
    ((endpoint_eq_iff_runsNear hG hS hSg _ _).1 h).of_generators hS hSg hTg
  refine ⟨fun x => (g (f x)).endpoint, fun r s => ?_⟩
  rw [endpoint_eq_iff_runsNear hG hT hTg]
  exact ⟨fun h => ((h2 _ _ (hf _).symm).trans hTg (h1 _)).trans hTg h, fun h =>
    ((RunsNear.symm hG hS hSg hT hTg (h1 _)).trans hTg (h2 _ _ (hf _))).trans hTg h⟩

/-- Such a map is continuous. -/
theorem continuous_boundaryMap_generators {Φ : GroupBoundary S → GroupBoundary T}
    (hΦ : ∀ (r : GeodesicRay S) (s : GeodesicRay T),
      Φ r.endpoint = s.endpoint ↔ RunsNear T r.1 s.1) : Continuous Φ := by
  obtain ⟨R, hR⟩ := exists_ray_near_ray hG hS hSg hT hTg
  obtain ⟨B, hB⟩ := Group.exists_dist_le_mul_dist hS hSg hTg
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := (isQuotientMap_rays_from hG hT hTg 1).1
  refine (isQuotientMap_rays_from hG hS hSg 1).2.continuous_iff.2
    (continuous_iff_isClosed.2 fun C hC => ?_)
  -- the rays for `S` with an image in `C` are those near which runs a ray for `T` with end in `C`
  let A : Set ({r : GeodesicRay S // r.1 0 = 1} × {s : GeodesicRay T // s.1 0 = 1}) :=
    (⋂ i, ⋃ j ∈ Set.Iic (B * i + R), (fun p => (p.1.1.1 i, p.2.1.1 j)) ⁻¹'
      {q | (mulCayley T).dist q.1 q.2 ≤ R}) ∩ (fun p => p.2.1.endpoint) ⁻¹' C
  have hA : IsClosed A := by
    refine (isClosed_iInter fun i => (Set.finite_Iic _).isClosed_biUnion fun j _ =>
      (isClosed_discrete _).preimage ?_).inter (hC.preimage ?_)
    · exact ((GeodesicRay.continuous_iff.1 continuous_subtype_val i).comp continuous_fst).prodMk
        ((GeodesicRay.continuous_iff.1 continuous_subtype_val j).comp continuous_snd)
    · exact isQuotientMap_endpoint.continuous.comp (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ hA using 1
  ext r
  constructor
  · intro hr
    obtain ⟨s, h0, h1, -⟩ := hR r.1
    have h2 : Φ r.1.endpoint = s.endpoint := (hΦ r.1 s).2
      ⟨R, fun i => by simpa only [wordLength_inv_mul hTg] using h1 i⟩
    refine ⟨(r, ⟨s, h0.trans r.2⟩), ⟨Set.mem_iInter.2 fun i => ?_,
      show s.endpoint ∈ C from h2 ▸ hr⟩, rfl⟩
    obtain ⟨j, hj⟩ := h1 i
    have h3 := s.dist_eq hTg 0 j (by omega)
    have h4 := r.1.dist_eq hSg 0 i (by omega)
    have h5 := hB (r.1.1 0) (r.1.1 i)
    have h6 := (connected_mulCayley hTg).dist_triangle (u := r.1.1 0) (v := r.1.1 i) (w := s.1 j)
    rw [h0] at h3
    rw [h4, Nat.sub_zero] at h5
    exact Set.mem_biUnion (Set.mem_Iic.2 (by omega)) hj
  · rintro ⟨⟨r, s⟩, ⟨h, hs⟩, rfl⟩
    show Φ r.1.endpoint ∈ C
    rw [(hΦ r.1 s.1).2 ⟨R, fun i => ?_⟩]
    · exact hs
    · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 h i)
      exact ⟨j, by rw [wordLength_inv_mul hTg]; exact hj⟩

/-- **The boundary of a hyperbolic group does not depend on the finite generating set.** -/
theorem exists_homeomorph_generators : ∃ Φ : GroupBoundary S ≃ₜ GroupBoundary T,
    (∀ (g : G) x, Φ (g • x) = g • Φ x) ∧ ∀ (r : GeodesicRay S) (s : GeodesicRay T),
      Φ r.endpoint = s.endpoint ↔ RunsNear T r.1 s.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_boundaryMap_generators hG hS hSg hT hTg
  obtain ⟨Ψ, hΨ⟩ := exists_boundaryMap_generators hG hT hTg hS hSg
  have h1 (x) : Ψ (Φ x) = x := by
    obtain ⟨r, rfl⟩ := (isQuotientMap_endpoint (S := S)).surjective x
    obtain ⟨s, hs⟩ := (isQuotientMap_endpoint (S := T)).surjective (Φ r.endpoint)
    rw [← hs, hΨ]
    exact (RunsNear.symm hG hS hSg hT hTg ((hΦ r s).1 hs.symm)).of_generators hT hTg hSg
  have h2 (y) : Φ (Ψ y) = y := by
    obtain ⟨s, rfl⟩ := (isQuotientMap_endpoint (S := T)).surjective y
    obtain ⟨r, hr⟩ := (isQuotientMap_endpoint (S := S)).surjective (Ψ s.endpoint)
    rw [← hr, hΦ]
    exact (RunsNear.symm hG hT hTg hS hSg ((hΨ s r).1 hr.symm)).of_generators hS hSg hTg
  refine ⟨⟨⟨Φ, Ψ, h1, h2⟩, continuous_boundaryMap_generators hG hS hSg hT hTg hΦ,
    continuous_boundaryMap_generators hG hT hTg hS hSg hΨ⟩, fun g x => ?_, hΦ⟩
  obtain ⟨r, rfl⟩ := (isQuotientMap_endpoint (S := S)).surjective x
  obtain ⟨s, hs⟩ := (isQuotientMap_endpoint (S := T)).surjective (Φ r.endpoint)
  obtain ⟨D, hD⟩ := (hΦ r s).1 hs.symm
  refine ((hΦ (g • r) (g • s)).2 ⟨D, fun i => (hD i).imp fun j hj => ?_⟩).trans
    (congrArg (g • ·) hs)
  show wordLength T ((g * r.1 i)⁻¹ * (g * s.1 j)) ≤ D
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end ComparisonTheorems.Anosov
