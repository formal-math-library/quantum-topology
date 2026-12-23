/-
Tests for the boundary of a hyperbolic group.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.Integers
import Canon.FurtherNotions.GroupBoundary
import Canon.FurtherNotions.GroupBoundary.Witnesses.FreeGroup
import Canon.FurtherNotions.GroupBoundary.Witnesses.Generators

/-!
# Tests for the boundary of a hyperbolic group

* The boundary of a finite group is empty, that of the integers has two points, which the integers
  fix, and that of a free group of finite rank is the space of infinite reduced words, on which the
  group acts by multiplication.
* The boundary of a hyperbolic group is compact, Hausdorff and metrisable; the points whose rays run
  near a given ray for a long while are the neighbourhoods of its end; the group acts by
  homeomorphisms.
* The rays from one element suffice, for the points and for the topology, and another finite
  generating set gives the same boundary.
* Any two different points of the boundary are the ends of a geodesic line.
-/

namespace ComparisonTheorems.Anosov.GroupBoundarySanity

open Filter FockGoncharov SimpleGraph Topology

variable {G : Type*} [Group G] {S : Set G}

/-! ### Examples -/

/-- The boundary of a finite group is empty. -/
theorem isEmpty_of_finite [Finite G] : IsEmpty (GroupBoundary S) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨r, rfl⟩ := isQuotientMap_endpoint.surjective x
  have h : ∀ i j, i ≤ j → r.1 i = r.1 j → i = j := fun i j hij h => by
    have h1 := r.2 i j hij
    rw [h, inv_mul_cancel] at h1
    have h2 : wordLength S (1 : G) = 0 := Nat.le_zero.1 (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩)
    omega
  exact not_injective_infinite_finite r.1 fun i j hij => (le_total i j).elim
    (fun h' => h i j h' hij) fun h' => (h j i h' hij.symm).symm

/-- The boundary of the integers has two points. -/
theorem natCard_integers : Nat.card (GroupBoundary {Multiplicative.ofAdd (1 : ℤ)}) = 2 := by
  rw [← Nat.card_eq_of_bijective _ Integers.bijective_point]
  simp

/-- The two points of the boundary of the integers are isolated. -/
theorem discreteTopology_integers :
    DiscreteTopology (GroupBoundary {Multiplicative.ofAdd (1 : ℤ)}) :=
  inferInstance

/-- The integers fix the two points of their boundary. -/
theorem smul_integers (n : Multiplicative ℤ) (x : GroupBoundary {Multiplicative.ofAdd (1 : ℤ)}) :
    n • x = x :=
  Integers.smul_eq n x

/-- The boundary of a free group of finite rank is the space of infinite reduced words. -/
theorem isHomeomorph_freeGroup {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α] :
    IsHomeomorph fun w : FreeBoundary.words α => (FreeBoundary.ray w).endpoint :=
  FreeBoundary.isHomeomorph_endpoint

/-- A letter acts on the infinite reduced words by being put before them. -/
theorem smul_freeGroup {α : Type*} (w w' : FreeBoundary.words α) (h : ∀ i, w'.1 i = w.1 (i + 1)) :
    FreeGroup.mk [w.1 0] • (FreeBoundary.ray w').endpoint = (FreeBoundary.ray w).endpoint :=
  FreeBoundary.smul_endpoint_ray w w' h

/-- The word of `n` letters `true` and then letters `false` alone. -/
def twoLetters (n : ℕ) : FreeBoundary.words Bool :=
  ⟨fun i => (decide (i < n), true), fun _ _ => rfl⟩

/-- The free group with two generators moves some points of its boundary. -/
theorem exists_smul_ne : ∃ (g : FreeGroup Bool)
    (x : GroupBoundary (Set.range (FreeGroup.of : Bool → FreeGroup Bool))), g • x ≠ x := by
  refine ⟨FreeGroup.mk [(true, true)], (FreeBoundary.ray (twoLetters 0)).endpoint, fun h => ?_⟩
  have h1 := congrArg (fun w => w.1 0) (isHomeomorph_freeGroup.injective
    ((smul_freeGroup (twoLetters 1) (twoLetters 0) fun i => by simp [twoLetters]).symm.trans h))
  simp [twoLetters] at h1

/-- The boundary of the free group with two generators is not discrete. -/
theorem not_discreteTopology_freeGroup :
    ¬ DiscreteTopology (GroupBoundary (Set.range (FreeGroup.of : Bool → FreeGroup Bool))) := by
  intro h
  have := (metrizableSpace_groupBoundary (Group.isWordHyperbolic_freeGroup Bool)
    (Set.finite_range FreeGroup.of) (FreeGroup.closure_range_of Bool)).1
  have := finite_of_compact_of_discrete (X := GroupBoundary (Set.range (FreeGroup.of (α := Bool))))
  have := Finite.of_injective _ (isHomeomorph_freeGroup (α := Bool)).injective
  refine not_injective_infinite_finite twoLetters fun m n h => ?_
  have h1 (i : ℕ) : i < m ↔ i < n := by
    simpa [twoLetters] using congrArg (fun w => (w.1 i).1) h
  have := h1 m
  have := h1 n
  omega

/-! ### Points -/

/-- Two geodesic rays have the same end exactly when they stay at bounded distance. -/
theorem endpoint_eq_iff (hgen : Subgroup.closure S = ⊤) (r s : GeodesicRay S) :
    r.endpoint = s.endpoint ↔ ∃ D, ∀ i, wordLength S ((r.1 i)⁻¹ * s.1 i) ≤ D := by
  simp only [wordLength_inv_mul hgen]
  exact endpoint_eq_endpoint hgen r s

/-- The boundary of an infinite group has at least two points. -/
theorem nontrivial_of_infinite [Infinite G] (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    Nontrivial (GroupBoundary S) := by
  obtain ⟨c, -, hc⟩ := exists_line_through hS hgen (1 : G)
  let r : GeodesicRay S := ⟨fun i => c i, fun i j hij => by
    have := hc i j (by omega)
    rw [wordLength_inv_mul hgen]
    beta_reduce
    omega⟩
  obtain ⟨y, hy⟩ := exists_ne_endpoint hS hgen r.endpoint
  exact ⟨y, r.endpoint, hy⟩

/-- Any two different points of the boundary are the ends of a geodesic line. -/
theorem exists_line (hG : Group.IsWordHyperbolic G) (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {x y : GroupBoundary S} (h : x ≠ y) :
    ∃ c : ℤ → G, (∀ i j, wordLength S ((c i)⁻¹ * c j) = (j - i).natAbs) ∧
      ∃ r s : GeodesicRay S, (∀ i, r.1 i = c (-i)) ∧ (∀ i, s.1 i = c i) ∧
        r.endpoint = x ∧ s.endpoint = y := by
  obtain ⟨n, hn⟩ := exists_line_near_of_ne hG hS hgen h 1
  obtain ⟨c, -, r, s, h⟩ := hn.self_of_nhds
  exact ⟨c, c.dist_eq, r, s, h⟩

/-! ### Topology and action -/

/-- The boundary of a hyperbolic group is compact, Hausdorff and metrisable. -/
theorem compact_metrizable (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) :
    CompactSpace (GroupBoundary S) ∧ T2Space (GroupBoundary S) ∧
      TopologicalSpace.MetrizableSpace (GroupBoundary S) :=
  metrizableSpace_groupBoundary hG hS hgen

/-- The group acts on its boundary by homeomorphisms. -/
theorem continuous_smul (g : G) : Continuous fun x : GroupBoundary S => g • x :=
  continuous_const_smul g

/-- The rays that start at one element give all points of the boundary and its topology: the
boundary is a quotient of the space of these rays too. -/
theorem isQuotientMap_rays (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (g : G) :
    IsQuotientMap fun r : {r : GeodesicRay S // r.1 0 = g} => r.1.endpoint :=
  (isQuotientMap_rays_from hG hS hgen g).2

/-- The boundary does not depend on the generators: for two finite generating sets there is an
equivariant homeomorphism, which sends the end of a ray to that of the rays that stay near it. -/
theorem exists_homeomorph (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) {T : Set G} (hT : T.Finite) (hTg : Subgroup.closure T = ⊤) :
    ∃ Φ : GroupBoundary S ≃ₜ GroupBoundary T, (∀ (g : G) x, Φ (g • x) = g • Φ x) ∧
      ∀ (r : GeodesicRay S) (s : GeodesicRay T), Φ r.endpoint = s.endpoint ↔
        ∃ D, ∀ i, ∃ j, wordLength T ((r.1 i)⁻¹ * s.1 j) ≤ D :=
  exists_homeomorph_generators hG hS hSg hT hTg

/-- The points of the boundary whose rays run for a long while near a given ray are a basis of the
neighbourhoods of its end. -/
theorem hasBasis_nhds_endpoint (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : ∃ k₀, ∀ k, k₀ ≤ k → ∀ r : GeodesicRay S,
      (𝓝 r.endpoint).HasBasis (fun _ : ℕ => True) fun n => {x | ∃ s : GeodesicRay S,
        s.1 0 = r.1 0 ∧ s.endpoint = x ∧ wordLength S ((r.1 n)⁻¹ * s.1 n) ≤ k} := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_dist hG hS hgen
  simp only [wordLength_inv_mul hgen]
  refine ⟨2 * δ, fun k hk r => hasBasis_iff.2 fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨U, hUt, hU, hxU⟩ := mem_nhds_iff.1 ht
    by_contra! h
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    obtain ⟨hK, hcl⟩ := isClosedMap_end (connected_mulCayley hgen)
      (finite_setOf_dist_mulCayley_le hgen hS) hδ (e := fun r : GeodesicRay S => r.1)
      ⟨⟨rfl⟩, Subtype.val_injective⟩ (range_val_geodesicRay hgen) isQuotientMap_endpoint
      (endpoint_eq_endpoint hgen) (r.1 0)
    have hc (i : ℕ) : Continuous fun s : {s : GeodesicRay S // s.1 0 = r.1 0} => s.1.1 i :=
      (GeodesicRay.continuous_iff.1 continuous_id i).comp continuous_subtype_val
    let A (n : ℕ) : Set {s : GeodesicRay S // s.1 0 = r.1 0} :=
      (fun s => s.1.endpoint) ⁻¹' Uᶜ ∩
        ⋂ i ≤ n, (fun s => s.1.1 i) ⁻¹' {g | (mulCayley S).dist (r.1 i) g ≤ k + 4 * δ}
    have hA (n : ℕ) : IsClosed (A n) := (hU.isClosed_compl.preimage
      (isQuotientMap_endpoint.continuous.comp continuous_subtype_val)).inter
        (isClosed_biInter fun i _ => (isClosed_discrete _).preimage (hc i))
    have hne (n : ℕ) : (A n).Nonempty := by
      obtain ⟨x, ⟨s, h0, rfl, hn⟩, hx⟩ := Set.not_subset.1 (h n trivial)
      refine ⟨⟨s, h0⟩, fun h => hx (hUt h), Set.mem_iInter₂.2 fun i hi => ?_⟩
      have h1 := r.dist_eq hgen 0 i (by omega)
      have h2 := s.dist_eq hgen 0 i (by omega)
      have h3 := r.dist_eq hgen 0 n (by omega)
      have h4 := s.dist_eq hgen 0 n (by omega)
      have h5 := r.dist_eq hgen i n hi
      have h6 := s.dist_eq hgen i n hi
      rw [h0] at h2 h4
      show (mulCayley S).dist (r.1 i) (s.1 i) ≤ k + 4 * δ
      have c1 := (mulCayley S).dist_comm (u := s.1 n) (v := r.1 0)
      have c2 := (mulCayley S).dist_comm (u := s.1 n) (v := r.1 n)
      have c3 := (mulCayley S).dist_comm (u := s.1 i) (v := r.1 0)
      have c4 := (mulCayley S).dist_comm (u := r.1 n) (v := r.1 0)
      have c5 := (mulCayley S).dist_comm (u := r.1 i) (v := r.1 0)
      have c6 := (mulCayley S).dist_comm (u := r.1 n) (v := s.1 i)
      have h7 := hδ (s.1 i) (s.1 n) (r.1 n) (r.1 0)
      have h8 := hδ (r.1 i) (r.1 n) (s.1 i) (r.1 0)
      omega
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun n => Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left fun i hi =>
        Nat.le_succ_of_le hi)) hne (hA 0).isCompact hA
    have hs (n : ℕ) := Set.mem_iInter.1 hs n
    have h1 : r.endpoint = s.1.endpoint := (endpoint_eq_endpoint hgen _ _).2
      ⟨k + 4 * δ, fun i => Set.mem_iInter₂.1 (hs i).2 i le_rfl⟩
    exact (hs 0).1 (show s.1.endpoint ∈ U from h1 ▸ hxU)
  · rintro ⟨n, -, hn⟩
    filter_upwards [exists_nhds_dist_le hδ hS hgen r n] with x hx
    obtain ⟨s, h0, hs⟩ := exists_ray_endpoint hG hS hgen x (r.1 0)
    exact hn ⟨s, h0, hs, (hx s h0 hs).trans hk⟩

end ComparisonTheorems.Anosov.GroupBoundarySanity
