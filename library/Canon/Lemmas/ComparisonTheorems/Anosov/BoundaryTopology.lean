/-
The boundary of a hyperbolic group is compact and metrisable.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.FourPoint
import Canon.Lemmas.ComparisonTheorems.Anosov.LinePairs
import Canon.Lemmas.ComparisonTheorems.Anosov.RaySpace
import Canon.Lemmas.ComparisonTheorems.Anosov.WordDistance
import Canon.Lemmas.ComparisonTheorems.FlowSpace.Height
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.FurtherNotions.GroupBoundary

/-!
# The topology of the boundary of a hyperbolic group

The boundary of a hyperbolic group is compact, Hausdorff and metrisable. From every element starts a
ray to each of its points, and any two different points are the ends of a geodesic line. Such lines
pass near a given element as long as the two points stay near two different ones, and two lines with
the same ends are uniformly close.
-/

open Filter SimpleGraph FockGoncharov Topology

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G}

/-- The distances along a geodesic ray in the Cayley graph. -/
theorem GeodesicRay.dist_eq (hgen : Subgroup.closure S = ⊤) (r : GeodesicRay S) (i j : ℕ)
    (h : i ≤ j) : (mulCayley S).dist (r.1 i) (r.1 j) = j - i := by
  rw [← wordLength_inv_mul hgen]
  exact r.2 i j h

/-- Two geodesic rays have the same end exactly when they stay at bounded distance. -/
theorem endpoint_eq_endpoint (hgen : Subgroup.closure S = ⊤) (r s : GeodesicRay S) :
    r.endpoint = s.endpoint ↔ ∃ D, ∀ i, (mulCayley S).dist (r.1 i) (s.1 i) ≤ D := by
  have hc := connected_mulCayley hgen
  have hiff : ∀ r s : GeodesicRay S, r.IsAsymptotic s ↔
      ∃ D, ∀ i, (mulCayley S).dist (r.1 i) (s.1 i) ≤ D := fun r s => by
    simp only [GeodesicRay.IsAsymptotic, wordLength_inv_mul hgen]
  have he : Equivalence (GeodesicRay.IsAsymptotic (S := S)) := by
    refine ⟨fun r => (hiff r r).2 ⟨0, fun i => by simp⟩, fun {r s} h => ?_, fun {r s t} h h' => ?_⟩
    · obtain ⟨D, h⟩ := (hiff _ _).1 h
      exact (hiff _ _).2 ⟨D, fun i => by rw [SimpleGraph.dist_comm]; exact h i⟩
    · obtain ⟨D, h⟩ := (hiff _ _).1 h
      obtain ⟨E, h'⟩ := (hiff _ _).1 h'
      exact (hiff _ _).2 ⟨D + E, fun i => hc.dist_triangle.trans (add_le_add (h i) (h' i))⟩
  exact (Quot.eq (r := GeodesicRay.IsAsymptotic)).trans (he.eqvGen_iff.trans (hiff r s))

/-- The end of a geodesic ray depends continuously on it, and the topology of the boundary is the
quotient topology. -/
theorem isQuotientMap_endpoint : IsQuotientMap (GeodesicRay.endpoint (S := S)) :=
  isQuotientMap_quot_mk

/-- The sequences that are geodesic rays. -/
theorem range_val_geodesicRay (hgen : Subgroup.closure S = ⊤) :
    Set.range (fun r : GeodesicRay S => r.1) =
      {r | ∀ i j, i ≤ j → (mulCayley S).dist (r i) (r j) = j - i} := by
  ext r
  refine ⟨?_, fun h => ⟨⟨r, fun i j hij => ?_⟩, rfl⟩⟩
  · rintro ⟨r, rfl⟩
    exact r.dist_eq hgen
  · rw [wordLength_inv_mul hgen]
    exact h i j hij

/-- The boundary of a hyperbolic group is compact, Hausdorff and metrisable. -/
theorem metrizableSpace_groupBoundary (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) :
    CompactSpace (GroupBoundary S) ∧ T2Space (GroupBoundary S) ∧
      TopologicalSpace.MetrizableSpace (GroupBoundary S) := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact metrizableSpace_end (connected_mulCayley hgen) (finite_setOf_dist_mulCayley_le hgen hS) hδ
    (e := fun r : GeodesicRay S => r.1) ⟨⟨rfl⟩, Subtype.val_injective⟩ (range_val_geodesicRay hgen)
    isQuotientMap_endpoint (endpoint_eq_endpoint hgen)

/-- From every element starts a geodesic ray with a given end. -/
theorem exists_ray_endpoint (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (x : GroupBoundary S) (g : G) :
    ∃ r : GeodesicRay S, r.1 0 = g ∧ r.endpoint = x := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  obtain ⟨r, rfl⟩ := isQuotientMap_endpoint.surjective x
  obtain ⟨s, h0, hs, h⟩ := exists_ray_near (connected_mulCayley hgen)
    (finite_setOf_dist_mulCayley_le hgen hS) hδ (r.dist_eq hgen) g
  refine ⟨⟨s, fun i j hij => ?_⟩, h0, ((endpoint_eq_endpoint hgen _ _).2 ⟨_, h⟩).symm⟩
  rw [wordLength_inv_mul hgen]
  exact hs i j hij

/-- Near a point of the boundary the geodesic rays from one element run together for a while. -/
theorem exists_nhds_dist_le {δ : ℕ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w)
        ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (r : GeodesicRay S) (n : ℕ) :
    ∀ᶠ x in 𝓝 r.endpoint, ∀ s : GeodesicRay S, s.1 0 = r.1 0 → s.endpoint = x →
      (mulCayley S).dist (r.1 n) (s.1 n) ≤ 2 * δ := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hcl := (isClosedMap_end (connected_mulCayley hgen) (finite_setOf_dist_mulCayley_le hgen hS)
    hδ (e := fun r : GeodesicRay S => r.1) ⟨⟨rfl⟩, Subtype.val_injective⟩
    (range_val_geodesicRay hgen) isQuotientMap_endpoint (endpoint_eq_endpoint hgen) (r.1 0)).2
  have hc : Continuous fun s : {s : GeodesicRay S // s.1 0 = r.1 0} => s.1.1 n :=
    (continuous_apply n).comp (continuous_induced_dom.comp continuous_subtype_val)
  have h := hcl _ ((isClosed_discrete {g | 2 * δ < (mulCayley S).dist (r.1 n) g}).preimage hc)
  have hr : r.endpoint ∉ (fun s : {s : GeodesicRay S // s.1 0 = r.1 0} => s.1.endpoint) ''
      {s | 2 * δ < (mulCayley S).dist (r.1 n) (s.1.1 n)} := by
    rintro ⟨s, hs, hsr⟩
    obtain ⟨D, hD⟩ := (endpoint_eq_endpoint hgen _ _).1 hsr.symm
    have h1 := dist_ray_le (connected_mulCayley hgen) hδ (r.dist_eq hgen) (s.1.dist_eq hgen)
      (fun N => ⟨N, le_rfl, N, hD N⟩) n
    rw [s.2, SimpleGraph.dist_self] at h1
    exact absurd h1 (by simpa using hs)
  filter_upwards [h.isOpen_compl.mem_nhds hr] with x hx s h0 hsx
  exact not_lt.1 fun h => hx ⟨⟨s, h0⟩, h, hsx⟩

/-- Let `x` and `y` be different points of the boundary.  Any two points near them are the ends of a
geodesic line that passes at bounded distance from a given element. -/
theorem exists_line_near_of_ne (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) {x y : GroupBoundary S} (hxy : x ≠ y) (g : G) :
    ∃ n, ∀ᶠ p in 𝓝 (x, y), ∃ c : FlowSpace.Line (wordLength S), wordLength S (g⁻¹ * c 0) ≤ n ∧
      ∃ r s : GeodesicRay S, (∀ i : ℕ, r.1 i = c (-i)) ∧ (∀ i : ℕ, s.1 i = c i) ∧
        r.endpoint = p.1 ∧ s.endpoint = p.2 := by
  have hc := connected_mulCayley hgen
  have hfin := finite_setOf_dist_mulCayley_le hgen hS
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  obtain ⟨r, hr0, rfl⟩ := exists_ray_endpoint hG hS hgen x g
  obtain ⟨s, hs0, rfl⟩ := exists_ray_endpoint hG hS hgen y g
  obtain ⟨D, hD⟩ := (dist_ray_le_or_exists hδ (r.dist_eq hgen) (s.dist_eq hgen)
    (hr0.trans hs0.symm)).resolve_left fun h => hxy ((endpoint_eq_endpoint hgen _ _).2 ⟨_, h⟩)
  have h1 := exists_nhds_dist_le hδ hS hgen r (D + 4 * δ + 2 * δ + 1)
  have h2 := exists_nhds_dist_le hδ hS hgen s (D + 4 * δ + 2 * δ + 1)
  refine ⟨D + 4 * δ + 2 * δ + δ, ?_⟩
  filter_upwards [(continuous_fst.tendsto _).eventually h1,
    (continuous_snd.tendsto _).eventually h2] with p hp hp'
  obtain ⟨r', hr0', hrp⟩ := exists_ray_endpoint hG hS hgen p.1 g
  obtain ⟨s', hs0', hsp⟩ := exists_ray_endpoint hG hS hgen p.2 g
  have h3 := hp r' (hr0'.trans hr0.symm) hrp
  have h4 := hp' s' (hs0'.trans hs0.symm) hsp
  have h5 := two_mul_le_dist_ray hc hδ (r'.dist_eq hgen) (s'.dist_eq hgen)
    (hr0'.trans hs0'.symm) (D := D + 4 * δ) (m := D + 4 * δ + 2 * δ + 1) (by omega) (by
      have h6 := hD (D + 4 * δ + 2 * δ + 1)
      have h7 := hc.dist_triangle (u := r.1 (D + 4 * δ + 2 * δ + 1))
        (v := r'.1 (D + 4 * δ + 2 * δ + 1)) (w := s.1 (D + 4 * δ + 2 * δ + 1))
      have h8 := hc.dist_triangle (u := r'.1 (D + 4 * δ + 2 * δ + 1))
        (v := s'.1 (D + 4 * δ + 2 * δ + 1)) (w := s.1 (D + 4 * δ + 2 * δ + 1))
      rw [SimpleGraph.dist_comm (u := s'.1 _)] at h8
      omega)
  obtain ⟨c, hc1, hc2⟩ := exists_line_near_rays hc hfin hδ (s'.dist_eq hgen) (r'.dist_eq hgen)
    (hs0'.trans hr0'.symm) (D := D + 4 * δ + 2 * δ) fun n => by
      rw [SimpleGraph.dist_comm]
      exact h5 n
  refine ⟨⟨c, fun i j => ?_⟩, ?_, ⟨fun i => c (-i), fun i j hij => ?_⟩, ⟨fun i => c i,
    fun i j hij => ?_⟩, fun i => rfl, fun i => rfl, ?_, ?_⟩
  · rw [wordLength_inv_mul hgen]
    rcases le_total i j with h | h
    · have := hc1 i j h
      omega
    · have := hc1 j i h
      rw [SimpleGraph.dist_comm]
      omega
  · rw [wordLength_inv_mul hgen]
    have := (hc2 0).1
    rw [hs0', SimpleGraph.dist_comm] at this
    simpa using this
  · have := hc1 (-j) (-i) (by omega)
    rw [wordLength_inv_mul hgen, SimpleGraph.dist_comm]
    beta_reduce
    omega
  · have := hc1 i j (by omega)
    rw [wordLength_inv_mul hgen]
    beta_reduce
    omega
  · exact ((endpoint_eq_endpoint hgen _ _).2 ⟨_, fun i => (hc2 i).2⟩).trans hrp
  · exact ((endpoint_eq_endpoint hgen _ _).2 ⟨_, fun i => (hc2 i).1⟩).trans hsp

/-- Two geodesic lines that stay at bounded distance are uniformly close after one shift. -/
theorem exists_wordLength_shift_le (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) :
    ∃ C, ∀ c c' : FlowSpace.Line (wordLength S),
      (∃ D, ∀ i : ℕ, (mulCayley S).dist (c i) (c' i) ≤ D) →
      (∃ D, ∀ i : ℕ, (mulCayley S).dist (c (-i)) (c' (-i)) ≤ D) →
      ∃ k : ℤ, ∀ i, wordLength S ((c' i)⁻¹ * c (i + k)) ≤ C := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  have hd : ∀ c : FlowSpace.Line (wordLength S), ∀ i j, i ≤ j →
      ((mulCayley S).dist (c i) (c j) : ℤ) = j - i := fun c i j hij => by
    rw [← wordLength_inv_mul hgen, c.dist_eq]
    omega
  refine ⟨4 * δ, fun c c' ⟨D, hD⟩ ⟨E, hE⟩ => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_dist_le (connected_mulCayley hgen) hδ (hd c) (hd c')
    (D := D + E) fun i => by
      rcases le_total 0 i with h | h
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h
        exact (hD i).trans (Nat.le_add_right D E)
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        obtain rfl : i = -j := by omega
        exact (hE j).trans (Nat.le_add_left E D)
  exact ⟨k, fun i => by rw [wordLength_inv_mul hgen]; exact hk i⟩

/-- No point is the only one of the boundary. -/
theorem exists_ne_endpoint (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) (x : GroupBoundary S) :
    ∃ y, y ≠ x := by
  obtain ⟨r, rfl⟩ := isQuotientMap_endpoint.surjective x
  have : Infinite G := .of_injective r.1 fun i j h => by
    rcases le_total i j with hij | hij
    · have := r.dist_eq hgen i j hij
      rw [h, SimpleGraph.dist_self] at this
      omega
    · have := r.dist_eq hgen j i hij
      rw [h, SimpleGraph.dist_self] at this
      omega
  obtain ⟨c, -, hc⟩ := exists_line_through hS hgen (1 : G)
  have h1 : ∀ i j : ℕ, i ≤ j → wordLength S ((c i)⁻¹ * c j) = j - i := fun i j hij => by
    have := hc i j (by omega)
    rw [wordLength_inv_mul hgen]
    omega
  have h2 : ∀ i j : ℕ, i ≤ j → wordLength S ((c (-i))⁻¹ * c (-j)) = j - i := fun i j hij => by
    have := hc (-j) (-i) (by omega)
    rw [wordLength_inv_mul hgen, SimpleGraph.dist_comm]
    omega
  have h3 : GeodesicRay.endpoint (S := S) ⟨fun i => c i, h1⟩ ≠
      GeodesicRay.endpoint (S := S) ⟨fun i => c (-i), h2⟩ := fun h => by
    obtain ⟨D, hD⟩ := (endpoint_eq_endpoint hgen _ _).1 h
    have h4 : (mulCayley S).dist (c (D + 1 : ℕ)) (c (-(D + 1 : ℕ))) ≤ D := hD (D + 1)
    have h5 := hc (-(D + 1 : ℕ)) (D + 1 : ℕ) (by omega)
    rw [SimpleGraph.dist_comm] at h4
    omega
  by_cases h : GeodesicRay.endpoint (S := S) ⟨fun i => c i, h1⟩ = r.endpoint
  · exact ⟨_, fun h' => h3 (h.trans h'.symm)⟩
  · exact ⟨_, h⟩

end ComparisonTheorems.Anosov
