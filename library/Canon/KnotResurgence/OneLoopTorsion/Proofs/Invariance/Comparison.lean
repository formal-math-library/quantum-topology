import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Straighten

/-!
# Simplicial and singular homology with coefficients in a local system

Straightening after enough subdivisions is a left inverse of the embedding of simplices, exactly
and not only up to homotopy.  So the embedding is bijective on homology, and the composite of the
embedding of one triangulation with the straightening on another compares the two: it commutes
with boundaries, is bijective on homology, respects subcomplexes and fixes common simplices.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.comparison`

## Main results

* `SpineCalculus.Singular.LocalSystem.comparison_self`
* `SpineCalculus.Singular.LocalSystem.exists_add_bdry_eq`,
  `SpineCalculus.Singular.LocalSystem.exists_simplexBdry_eq`
* `SpineCalculus.Singular.LocalSystem.comparison_surjective`,
  `SpineCalculus.Singular.LocalSystem.comparison_injective`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex AbstractSimplicialComplex SpineCalculus.Tuples
  Filter

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V] {k : ℕ}

/-- The coordinates of a point of a simplex lie in its closed face. -/
theorem coords_toSingular_mem (T : TriangulationB X) (s : T.Simplex k) (p : Splx k) :
    coords T (s.toSingular p) ∈ closedFace s.1 := by
  rw [coords_toSingular]
  exact (convex_closedFace _).sum_mem (fun i _ => p.2.1 i) (stdSimplex.sum_eq_one p)
    fun i _ => single_mem_closedFace (s.vertex_mem i)

namespace LocalSystem

variable (ℒ : LocalSystem R V X)

/-- The transports along a constant map are trivial. -/
theorem segment_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (x : X) (p q : s) :
    ℒ.segment hs (ContinuousMap.const s x) p q = LinearEquiv.refl R V :=
  ℒ.segment_self hs (ContinuousMap.const s x) p

/-- The cycles of the singular chains. -/
def cycles : ∀ k, Submodule R (Chains X V k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (ℒ.bdry k)

/-- The cycles of the simplices of a triangulation. -/
def simplexCycles (T : TriangulationB X) : ∀ k, Submodule R (T.Simplex k →₀ V)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (ℒ.simplexBdry T k)

/-- The singular chain of a cycle of simplices is a cycle. -/
theorem ofSimplices_mem_cycles (T : TriangulationB X) {c : T.Simplex k →₀ V}
    (hc : c ∈ ℒ.simplexCycles T k) : ofSimplices T R V k c ∈ ℒ.cycles k := by
  cases k with
  | zero => trivial
  | succ k =>
    simp only [cycles, simplexCycles, LinearMap.mem_ker] at hc ⊢
    rw [bdry_ofSimplices, hc, map_zero]

/-- Iterated subdivision of a cycle is a homologous cycle. -/
theorem iterate_subdiv_homologous (M : ℕ) {z : Chains X V k} (hz : z ∈ ℒ.cycles k) :
    (ℒ.subdiv k ^ M) z ∈ ℒ.cycles k ∧
      ℒ.bdry k (ℒ.iterHomotopy k M z) = z - (ℒ.subdiv k ^ M) z := by
  cases k with
  | zero => exact ⟨trivial, ℒ.bdry_iterHomotopy_zero M z⟩
  | succ k =>
    simp only [cycles, LinearMap.mem_ker] at hz ⊢
    refine ⟨by rw [bdry_iterate_subdiv, hz, map_zero], ?_⟩
    rw [← ℒ.bdry_iterHomotopy M z, hz, map_zero, add_zero]

/-- The retraction of a small cycle is a homologous cycle. -/
theorem retract_homologous (T : TriangulationB X) {z : Chains X V k} (hz : z ∈ ℒ.cycles k)
    (hs : z ∈ chainsIn R V (nearSets T) k) :
    ℒ.retract T k z ∈ ℒ.simplexCycles T k ∧
      ℒ.bdry k (ℒ.straightHomotopy T k z) = ofSimplices T R V k (ℒ.retract T k z) - z := by
  cases k with
  | zero => exact ⟨trivial, ℒ.bdry_straightHomotopy_zero T hs⟩
  | succ k =>
    simp only [cycles, simplexCycles, LinearMap.mem_ker] at hz ⊢
    refine ⟨by rw [ℒ.simplexBdry_retract T hs, hz, map_zero], ?_⟩
    rw [← ℒ.bdry_straightHomotopy T hs, hz, map_zero, add_zero]

variable (T T' : TriangulationB X)

/-- `N` subdivisions make the simplices of `T` small for `T'`. -/
def IsFineFor (N : ℕ) : Prop :=
  ∀ k (s : T.Simplex k) (u : V),
    (ℒ.subdiv k ^ N) (single s.toSingular u) ∈ chainsIn R V (nearSets T') k

/-- A simplex has fewer vertices than the triangulation. -/
theorem lt_numVertices {T : TriangulationB X} (s : T.Simplex k) : k < T.numVertices :=
  Nat.lt_of_succ_le <| (Nat.le_of_eq s.2.2.symm).trans
    ((Finset.card_le_univ _).trans (Nat.le_of_eq (Fintype.card_fin _)))

/-- Enough subdivisions make the simplices of one triangulation small for another. -/
theorem eventually_isFineFor : ∀ᶠ N in atTop, ℒ.IsFineFor T T' N := by
  have h : ∀ k ∈ Finset.range T.numVertices, ∀ᶠ N in atTop, ∀ (s : T.Simplex k) (u : V),
      (ℒ.subdiv k ^ N) (single s.toSingular u) ∈ chainsIn R V (nearSets T') k := fun k _ =>
    Filter.eventually_all.2 fun s =>
      ℒ.eventually_forall_iterate_subdiv_single_mem (interior_nearSets T') s.toSingular
  filter_upwards [(Finset.range T.numVertices).eventually_all.2 h] with N hN k s u
  exact hN k (Finset.mem_range.2 (lt_numVertices s)) s u

variable {T T'}

/-- Under fine subdivision every chain of simplices becomes small. -/
theorem IsFineFor.mem {N : ℕ} (h : ℒ.IsFineFor T T' N) (c : T.Simplex k →₀ V) :
    (ℒ.subdiv k ^ N) (ofSimplices T R V k c) ∈ chainsIn R V (nearSets T') k := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; exact add_mem hx hy
  | single s u => rw [ofSimplices_single]; exact h k s u

variable (T T')

/-- The comparison from one triangulation to another: subdivide `N` times, then straighten. -/
def comparison (N k : ℕ) : (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex k →₀ V) :=
  ℒ.retract T' k ∘ₗ (ℒ.subdiv k ^ N) ∘ₗ ofSimplices T R V k

variable {T T'} {N : ℕ}

/-- The comparison commutes with boundaries. -/
theorem simplexBdry_comparison (h : ℒ.IsFineFor T T' N) (c : T.Simplex (k + 1) →₀ V) :
    ℒ.simplexBdry T' k (ℒ.comparison T T' N (k + 1) c) =
      ℒ.comparison T T' N k (ℒ.simplexBdry T k c) := by
  simp only [comparison, LinearMap.comp_apply]
  rw [ℒ.simplexBdry_retract T' (h.mem ℒ c), bdry_iterate_subdiv, bdry_ofSimplices]

/-- A simplex in the comparison of a simplex lies in every subcomplex containing that simplex. -/
theorem comparison_support (h : ℒ.IsFineFor T T' N) {s : T.Simplex k} {u : V}
    {s' : T'.Simplex k} (hs' : s' ∈ (ℒ.comparison T T' N k (single s u)).support) :
    ∃ x ∈ Set.range s.toSingular, ∀ t, coords T' x ∈ closedFace t → s'.1 ⊆ t := by
  classical
  simp only [comparison, LinearMap.comp_apply, ofSimplices_single] at hs'
  set y := (ℒ.subdiv k ^ N) (single (s.toSingular : C(Splx k, X)) u)
  have hy : y ∈ chainsIn R V {Set.range s.toSingular} k :=
    ℒ.iterate_subdiv_mem_chainsIn N
      (single_mem_chainsIn (𝒰 := {Set.range s.toSingular}) ⟨_, rfl, subset_rfl⟩ u)
  rw [← sum_single y, Finsupp.sum, map_sum] at hs'
  obtain ⟨σ, hσ, hσs⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hs')
  obtain ⟨U, rfl, hU⟩ := hy hσ
  exact ⟨σ (vertices k 0), hU ⟨_, rfl⟩,
    fun t ht => ℒ.retract_support T' (h k s u hσ) hσs _ ht⟩

/-- The comparison respects a subcomplex. -/
theorem carrier_subset_of_comparison (h : ℒ.IsFineFor T T' N) {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t) {s : T.Simplex k} {u : V}
    (hs : Set.range s.toSingular ⊆ A) {s' : T'.Simplex k}
    (hs' : s' ∈ (ℒ.comparison T T' N k (single s u)).support) : T'.carrier s'.1 ⊆ A := by
  obtain ⟨x, hx, hsub⟩ := ℒ.comparison_support h hs'
  obtain ⟨t, _, htA, hxt⟩ := hA x (hs hx)
  exact fun z hz => htA ((mem_carrier_iff T').2
    (closedFace_mono (hsub t ((mem_carrier_iff T').1 hxt)) ((mem_carrier_iff T').1 hz)))

/-- Subdivision fixes chains of points. -/
theorem subdiv_single_point (σ : C(Splx 0, X)) (u : V) : ℒ.subdiv 0 (single σ u) = single σ u := by
  rw [subdiv, extend_single, sd_single,
    show TupleComplex.bdry (Splx 0) 0 (single (vertices 0) 1) = single (Fin.elim0) 1 by
      simp [TupleComplex.bdry_single, Subsingleton.elim _ (Fin.elim0 : Fin 0 → Splx 0)],
    sd_zero, LinearMap.id_apply, cone_single]
  convert ℒ.realize_vertices σ u using 4
  exact funext fun i => Subsingleton.elim _ _

/-- The retraction of a vertex is that vertex. -/
theorem retract_single_vertex (T : TriangulationB X) (s : T.Simplex 0) (u : V)
    (hs : IsSmall (nearSets T) (s.toSingular : C(Splx 0, X))) :
    ℒ.retract T 0 (single s.toSingular u) = single s u := by
  apply ofSimplices_injective T R
  have hone : ∀ p : Splx 0, ∑ i, p i • (Pi.single (s.vertex i) 1 : Fin T.numVertices → ℝ) =
      Pi.single (s.vertex 0) 1 := fun p => by
    rw [Finset.sum_congr rfl (g := fun i => p i • Pi.single (s.vertex 0) (1 : ℝ))
      (fun i _ => by rw [Subsingleton.elim (α := Fin 1) i 0]), ← Finset.sum_smul,
      stdSimplex.sum_eq_one, one_smul]
  have hc : ∀ p, coords T (s.toSingular p) = Pi.single (s.vertex 0) 1 := fun p => by
    rw [coords_toSingular, hone]
  have hw : ∀ i, nearTuple T s.toSingular i = s.vertex i := fun i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact near_eq_of_coords_eq_single T (hc _)
  have hH : straighten T 0 s.toSingular =
      ContinuousMap.const _ (s.toSingular (vertices 0 0)) := by
    refine ContinuousMap.ext fun q => coords_injective T ?_
    rw [coords_straighten T hs, ContinuousMap.const_apply, hc]
    simp only [straightCoords, ContinuousMap.coe_mk, hc, hw, hone]
    rw [← add_smul, sub_add_cancel, one_smul]
  have htrack : ℒ.track T s.toSingular u = u := by
    rw [track, hH, segment_const]
    rfl
  rw [ofSimplices_single, ℒ.ofSimplices_retract_single T hs, sortChain_single_of_strictMono
    (Subsingleton.strictMono (α := Fin 1) _), realizeFace_single, cornerTransport, segment_self,
    cornerSimplex_vertex T (fun i => nearTuple_mem_nearFace T hs i) (fun i => (hw i).symm), htrack]
  rfl

/-- The faces of a simplex are distinct. -/
theorem face_injective {T : TriangulationB X} (s : T.Simplex (k + 1)) :
    Function.Injective s.face := fun i j h =>
  s.vertex.injective (Finset.erase_injOn s.1 (s.vertex_mem i) (s.vertex_mem j)
    (congrArg Subtype.val h))

/-- **Straightening after subdivision is the identity on simplices.** -/
theorem comparison_self (h : ℒ.IsFineFor T T N) (c : T.Simplex k →₀ V) :
    ℒ.comparison T T N k c = c := by
  induction k with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s u =>
      have hfix : (ℒ.subdiv 0 ^ N) (single (s.toSingular : C(Splx 0, X)) u) =
          single s.toSingular u := by
        clear h
        induction N with
        | zero => simp
        | succ N ih => rw [pow_succ', Module.End.mul_apply, ih, subdiv_single_point]
      simp only [comparison, LinearMap.comp_apply, ofSimplices_single, hfix]
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · refine ℒ.retract_single_vertex T s u ?_
        have hm := hfix ▸ h 0 s u
        exact hm (by rw [Finsupp.support_single _ hu]; exact Finset.mem_singleton_self _)
  | succ k ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s u =>
      set F := ℒ.comparison T T N (k + 1) (single s u) with hF
      have hsupp : F = single s (F s) := by
        refine Finsupp.eq_single_iff.2 ⟨fun s' hs' => ?_, rfl⟩
        obtain ⟨x, ⟨p, rfl⟩, hsub⟩ := ℒ.comparison_support h hs'
        rw [Finset.mem_singleton]
        exact Subtype.ext (Finset.eq_of_subset_of_card_le
          (hsub _ (coords_toSingular_mem T s p)) (by rw [s.2.2, s'.2.2]))
      have key := congrArg (fun d => d (s.face 1)) (ℒ.simplexBdry_comparison h (single s u))
      simp only [ih, ← hF] at key
      rw [hsupp] at key
      have hcoef : ∀ v, ℒ.simplexBdry T k (single s v) (s.face 1) = -v := fun v => by
        rw [simplexBdry_single, Finsupp.finsetSum_apply,
          Finset.sum_eq_single (1 : Fin (k + 2))]
        · have h01 : (1 : Fin (k + 2)).succAbove 0 = 0 := Fin.succ_succAbove_zero 0
          simp [h01, segment_self]
        · intro i _ hi
          simp [Finsupp.single_eq_of_ne (fun he => hi (face_injective s he).symm)]
        · simp
      rw [hcoef, hcoef, neg_inj] at key
      rw [hsupp, key]

/-- A simplex common to two triangulations is kept by the comparison. -/
theorem comparison_single_of_eq (h' : ℒ.IsFineFor T' T' N) {s : T.Simplex k} {s' : T'.Simplex k}
    (hss' : (s.toSingular : C(Splx k, X)) = s'.toSingular) (u : V) :
    ℒ.comparison T T' N k (single s u) = single s' u := by
  refine Eq.trans ?_ (ℒ.comparison_self h' (single s' u))
  simp only [comparison, LinearMap.comp_apply, ofSimplices_single, hss']

variable (T) {A : Set X}

/-- The embedding of simplices in a set gives chains in it. -/
theorem ofSimplices_mem_chainsIn {c : T.Simplex k →₀ V} (hc : c ∈ simplicesIn T R V A k) :
    ofSimplices T R V k c ∈ chainsIn R V {A} k := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [ofSimplices_single]
  exact single_mem_chainsIn (𝒰 := {A})
    ⟨A, rfl, by rintro _ ⟨p, rfl⟩; exact hc hs (toSingular_mem_carrier T s p)⟩ _

/-- **Surjectivity on homology.** A singular cycle in a subcomplex is a cycle of its simplices up
to a boundary in it. -/
theorem exists_add_bdry_eq (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    {z : Chains X V k} (hz : z ∈ ℒ.cycles k) (hzA : z ∈ chainsIn R V {A} k) :
    ∃ c ∈ ℒ.simplexCycles T k, c ∈ simplicesIn T R V A k ∧
      ∃ y ∈ chainsIn R V {A} (k + 1), z = ofSimplices T R V k c + ℒ.bdry k y := by
  obtain ⟨M, hM⟩ := (ℒ.eventually_iterate_subdiv_mem (interior_nearSets T) z).exists
  obtain ⟨hMz, hT⟩ := ℒ.iterate_subdiv_homologous M hz
  obtain ⟨hc, hD⟩ := ℒ.retract_homologous T hMz hM
  have hMA := ℒ.iterate_subdiv_mem_chainsIn M hzA
  refine ⟨_, hc, ℒ.retract_mem_simplicesIn T hA hM hMA,
    ℒ.iterHomotopy k M z - ℒ.straightHomotopy T k ((ℒ.subdiv k ^ M) z),
    sub_mem (ℒ.iterHomotopy_mem_chainsIn M hzA)
      (ℒ.straightHomotopy_mem_chainsIn T hA hM hMA), ?_⟩
  rw [map_sub, hT, hD]
  abel

/-- **Injectivity on homology.** Simplices that bound in the singular chains of a subcomplex bound
simplices of it. -/
theorem exists_simplexBdry_eq (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    {c : T.Simplex k →₀ V} {y : Chains X V (k + 1)} (hyA : y ∈ chainsIn R V {A} (k + 1))
    (hy : ofSimplices T R V k c = ℒ.bdry k y) :
    ∃ d ∈ simplicesIn T R V A (k + 1), ℒ.simplexBdry T k d = c := by
  obtain ⟨M, hM, hM'⟩ := ((ℒ.eventually_isFineFor T T).and
    (ℒ.eventually_iterate_subdiv_mem (interior_nearSets T) y)).exists
  refine ⟨ℒ.retract T (k + 1) ((ℒ.subdiv (k + 1) ^ M) y),
    ℒ.retract_mem_simplicesIn T hA hM' (ℒ.iterate_subdiv_mem_chainsIn M hyA), ?_⟩
  rw [ℒ.simplexBdry_retract T hM', bdry_iterate_subdiv, ← hy]
  exact ℒ.comparison_self hM c

variable {T}

/-- The comparison keeps chains in a subcomplex there. -/
theorem comparison_mem_simplicesIn (h : ℒ.IsFineFor T T' N)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    {c : T.Simplex k →₀ V} (hcA : c ∈ simplicesIn T R V A k) :
    ℒ.comparison T T' N k c ∈ simplicesIn T' R V A k :=
  ℒ.retract_mem_simplicesIn T' hA' (h.mem ℒ c)
    (ℒ.iterate_subdiv_mem_chainsIn N (ofSimplices_mem_chainsIn T hcA))

/-- The comparison of a cycle is a cycle with the same singular class. -/
theorem comparison_homologous (h : ℒ.IsFineFor T T' N)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    {c : T.Simplex k →₀ V} (hc : c ∈ ℒ.simplexCycles T k) (hcA : c ∈ simplicesIn T R V A k) :
    ℒ.comparison T T' N k c ∈ ℒ.simplexCycles T' k ∧
      ∃ y ∈ chainsIn R V {A} (k + 1), ofSimplices T' R V k (ℒ.comparison T T' N k c) =
        ofSimplices T R V k c + ℒ.bdry k y := by
  obtain ⟨hN, hT⟩ := ℒ.iterate_subdiv_homologous N (ℒ.ofSimplices_mem_cycles T hc)
  obtain ⟨hc', hD⟩ := ℒ.retract_homologous T' hN (h.mem ℒ c)
  have hιA := ofSimplices_mem_chainsIn T hcA
  refine ⟨hc', ℒ.straightHomotopy T' k ((ℒ.subdiv k ^ N) (ofSimplices T R V k c)) -
    ℒ.iterHomotopy k N (ofSimplices T R V k c),
    sub_mem (ℒ.straightHomotopy_mem_chainsIn T' hA' (h.mem ℒ c)
      (ℒ.iterate_subdiv_mem_chainsIn N hιA)) (ℒ.iterHomotopy_mem_chainsIn N hιA), ?_⟩
  rw [map_sub, hT, hD]
  simp only [comparison, LinearMap.comp_apply]
  abel

/-- The comparison is surjective on the homology of a subcomplex. -/
theorem comparison_surjective (h : ℒ.IsFineFor T T' N)
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    {c' : T'.Simplex k →₀ V} (hc' : c' ∈ ℒ.simplexCycles T' k)
    (hcA' : c' ∈ simplicesIn T' R V A k) :
    ∃ c ∈ ℒ.simplexCycles T k, c ∈ simplicesIn T R V A k ∧
      ∃ d ∈ simplicesIn T' R V A (k + 1),
        c' = ℒ.comparison T T' N k c + ℒ.simplexBdry T' k d := by
  obtain ⟨c, hc, hcA, y, hyA, hy⟩ := ℒ.exists_add_bdry_eq T hA
    (ℒ.ofSimplices_mem_cycles T' hc') (ofSimplices_mem_chainsIn T' hcA')
  obtain ⟨-, y', hyA', hy'⟩ := ℒ.comparison_homologous h hA' hc hcA
  obtain ⟨d, hdA, hd⟩ := ℒ.exists_simplexBdry_eq T' hA'
    (c := c' - ℒ.comparison T T' N k c) (sub_mem hyA hyA') (by rw [map_sub, map_sub, hy, hy']; abel)
  exact ⟨c, hc, hcA, d, hdA, by rw [hd]; abel⟩

/-- The comparison is injective on the homology of a subcomplex. -/
theorem comparison_injective (h : ℒ.IsFineFor T T' N)
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    {c : T.Simplex k →₀ V} (hc : c ∈ ℒ.simplexCycles T k) (hcA : c ∈ simplicesIn T R V A k)
    {d : T'.Simplex (k + 1) →₀ V} (hdA : d ∈ simplicesIn T' R V A (k + 1))
    (hd : ℒ.comparison T T' N k c = ℒ.simplexBdry T' k d) :
    ∃ d' ∈ simplicesIn T R V A (k + 1), ℒ.simplexBdry T k d' = c := by
  obtain ⟨-, y, hyA, hy⟩ := ℒ.comparison_homologous h hA' hc hcA
  refine ℒ.exists_simplexBdry_eq T hA (y := ofSimplices T' R V (k + 1) d - y)
    (sub_mem (ofSimplices_mem_chainsIn T' hdA) hyA) ?_
  rw [map_sub, bdry_ofSimplices, ← hd, hy]
  abel

end LocalSystem

end SpineCalculus.Singular
