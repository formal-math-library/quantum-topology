import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.AlgebraicTopology.SimplicialComplex.Chains
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the simplicial chain complex

* The chains: the `q`-chains are free on the `q`-simplices, the simplices with `q + 1` vertices;
  the `0`-simplices are the vertices, and the full simplex on `n` vertices has `n.choose (q + 1)`
  simplices of dimension `q`.
* The differential: its value on a simplex is the alternating sum of the faces, the `m`-th face
  has the increasing list of vertices with the `m`-th one left out, the differential is linear,
  vanishes on `0`-chains and squares to zero.
* Values: `∂⟨a, b⟩ = ⟨b⟩ - ⟨a⟩` and `∂⟨a, b, c⟩ = ⟨b, c⟩ - ⟨a, c⟩ + ⟨a, b⟩`; an edge is not a
  cycle, the chain `⟨a, b⟩ + ⟨b, c⟩ - ⟨a, c⟩` is one; a complex with vertices only has no chains
  in positive degrees, its homology vanishes there and is the module of `0`-chains in degree `0`.
* Two complexes on three vertices: the hollow triangle (three vertices, three edges, no
  triangle) and the full triangle.  In both the `1`-cycles are the multiples of
  `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩`, a free module of rank one; in the full triangle this chain is the
  boundary of `⟨0, 1, 2⟩` and the first homology vanishes, in the hollow triangle it is not a
  boundary and the first homology does not vanish.
* The link with the integral chains `AbstractSimplicialComplex.chains` and their boundary
  `AbstractSimplicialComplex.simplicialBoundary` inside the formal sums of finite sets.
-/

namespace AbstractSimplicialComplex.simplicialChainComplexTests

universe u v

open Finset CategoryTheory CategoryTheory.Limits

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (R : Type v) [Ring R]

section Chains

/-- The simplicial `q`-chains are a free module with a basis indexed by the `q`-simplices. -/
theorem nonempty_basis (q : ℕ) :
    Nonempty (Module.Basis (K.Simplex q) R ((K.simplicialChainComplex R).X q)) :=
  ⟨Finsupp.basisSingleOne⟩

omit [LinearOrder V] in
/-- The `q`-simplices are the simplices of `K` with exactly `q + 1` vertices. -/
theorem range_vertices (q : ℕ) :
    Set.range (Simplex.vertices : K.Simplex q → Finset V) = {s | s ∈ K ∧ s.card = q + 1} := by
  ext s
  exact ⟨by rintro ⟨t, rfl⟩; exact ⟨t.mem, t.card_eq⟩, fun h => ⟨⟨s, h.1, h.2⟩, rfl⟩⟩

omit [LinearOrder V] in
/-- Every simplex of `K` is a `q`-simplex for exactly one `q`, its number of vertices less
one. -/
theorem existsUnique_simplex (s : Finset V) (hs : s ∈ K) :
    ∃! q : ℕ, ∃ t : K.Simplex q, t.vertices = s := by
  have hpos : 0 < s.card := card_pos.2 (K.isRelLowerSet_faces hs).1
  refine ⟨s.card - 1, ⟨⟨s, hs, by omega⟩, rfl⟩, ?_⟩
  rintro q ⟨t, rfl⟩
  rw [t.card_eq, Nat.add_sub_cancel]

omit [LinearOrder V] in
/-- A non-empty subset of the set of vertices of a simplex of `K` is the set of vertices of a
simplex of `K`, whose dimension is its number of elements less one. -/
theorem exists_simplex_of_subset {q : ℕ} (s : K.Simplex q) {t : Finset V}
    (ht : t ⊆ s.vertices) (hne : t.Nonempty) :
    ∃ t' : K.Simplex (t.card - 1), t'.vertices = t :=
  ⟨⟨t, (K.isRelLowerSet_faces s.mem).2 ht hne, (Nat.sub_add_cancel (card_pos.2 hne)).symm⟩, rfl⟩

omit [LinearOrder V] in
/-- The `0`-simplices are the vertices. -/
theorem bijective_vertex :
    Function.Bijective
      (fun v : V => (⟨{v}, K.singleton_mem v, card_singleton v⟩ : K.Simplex 0)) := by
  refine ⟨fun v w h => singleton_injective (congrArg Simplex.vertices h), fun t => ?_⟩
  obtain ⟨v, hv⟩ := card_eq_one.1 t.card_eq
  exact ⟨v, Simplex.ext hv.symm⟩

/-- The full simplex on `n` vertices has `n.choose (q + 1)` simplices of dimension `q`. -/
theorem card_simplex_top_fin (n q : ℕ) :
    Nat.card ((⊤ : AbstractSimplicialComplex (Fin n)).Simplex q) = n.choose (q + 1) := by
  let e : (⊤ : AbstractSimplicialComplex (Fin n)).Simplex q ≃
      {s : Finset (Fin n) // s ∈ powersetCard (q + 1) (univ : Finset (Fin n))} :=
    { toFun := fun s => ⟨s.vertices, mem_powersetCard.2 ⟨subset_univ _, s.card_eq⟩⟩
      invFun := fun s =>
        ⟨s.1, card_pos.1 (by rw [(mem_powersetCard.1 s.2).2]; exact Nat.succ_pos q),
          (mem_powersetCard.1 s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, card_powersetCard, card_univ, Fintype.card_fin]

variable {K}

/-- The vertices of a simplex, listed in increasing order, are exactly its elements. -/
theorem range_vertex {q : ℕ} (s : K.Simplex q) : Set.range s.vertex = s.vertices :=
  range_orderEmbOfFin _ _

/-- The vertices of a simplex are listed in strictly increasing order. -/
theorem vertex_lt_vertex {q : ℕ} (s : K.Simplex q) {i j : Fin (q + 1)} (h : i < j) :
    s.vertex i < s.vertex j :=
  s.vertex.strictMono h

end Chains

section Differential

variable {K}

/-- The face of `⟨v₀, …, v_{q+1}⟩` opposite to `v_m` consists of the other vertices. -/
theorem mem_deleteVertex {q : ℕ} (s : K.Simplex (q + 1)) (m : Fin (q + 2)) (v : V) :
    v ∈ (s.deleteVertex m).vertices ↔ v ∈ s.vertices ∧ v ≠ s.vertex m := by
  rw [Simplex.deleteVertex, mem_erase, and_comm]

/-- The increasing list of the vertices of the face of `⟨v₀, …, v_{q+1}⟩` opposite to `v_m` is
`v₀, …, v_{m-1}, v_{m+1}, …, v_{q+1}`. -/
theorem vertex_deleteVertex {q : ℕ} (s : K.Simplex (q + 1)) (m : Fin (q + 2))
    (i : Fin (q + 1)) : (s.deleteVertex m).vertex i = s.vertex (m.succAbove i) :=
  orderEmbOfFin_erase s.vertices s.card_eq m _ i

variable (K)

/-- The differential from `(q + 1)`-chains to `q`-chains is the boundary map. -/
theorem d_hom (q : ℕ) :
    ((K.simplicialChainComplex R).d (q + 1) q).hom = simplicialBoundaryMap K R q := by
  have h : (K.simplicialChainComplex R).d (q + 1) q =
      ModuleCat.ofHom (simplicialBoundaryMap K R q) :=
    ChainComplex.of_d (fun q => ModuleCat.of R (K.Simplex q →₀ R))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K R q)) q
  exact congrArg ModuleCat.Hom.hom h

/-- The boundary map sends a `(q + 1)`-simplex to the alternating sum of its faces. -/
theorem simplicialBoundaryMap_single {q : ℕ} (s : K.Simplex (q + 1)) :
    simplicialBoundaryMap K R q (Finsupp.single s 1) =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) 1 := by
  rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul]

/-- The differential of a `(q + 1)`-simplex is the alternating sum of its faces:
`∂⟨v₀, …, v_{q+1}⟩ = ∑ m, (-1) ^ m ⟨v₀, …, v̂_m, …, v_{q+1}⟩`. -/
theorem d_single {q : ℕ} (s : K.Simplex (q + 1)) :
    ((K.simplicialChainComplex R).d (q + 1) q).hom (Finsupp.single s 1) =
      (∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) 1 :
        K.Simplex q →₀ R) :=
  (LinearMap.congr_fun (d_hom K R q) _).trans (simplicialBoundaryMap_single K R s)

/-- The differential is linear: `∂(∑ i, r i ⟨σ i⟩) = ∑ i, r i ∂⟨σ i⟩`. -/
theorem d_sum_smul {q : ℕ} {ι : Type*} (t : Finset ι) (r : ι → R) (σ : ι → K.Simplex (q + 1)) :
    ((K.simplicialChainComplex R).d (q + 1) q).hom
        (∑ i ∈ t, r i • Finsupp.single (σ i) 1 : K.Simplex (q + 1) →₀ R) =
      ∑ i ∈ t, r i • ((K.simplicialChainComplex R).d (q + 1) q).hom (Finsupp.single (σ i) 1) := by
  have key : simplicialBoundaryMap K R q (∑ i ∈ t, r i • Finsupp.single (σ i) 1) =
      ∑ i ∈ t, r i • simplicialBoundaryMap K R q (Finsupp.single (σ i) 1) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [d_hom]
  exact key

/-- The differential is zero on `0`-chains. -/
theorem d_zero (j : ℕ) : (K.simplicialChainComplex R).d 0 j = 0 :=
  (K.simplicialChainComplex R).shape 0 j (by simp)

/-- The differential squares to zero. -/
theorem d_comp_d (q : ℕ) :
    ((K.simplicialChainComplex R).d (q + 1) q).hom ∘ₗ
      ((K.simplicialChainComplex R).d (q + 2) (q + 1)).hom = 0 := by
  rw [← ModuleCat.hom_comp, HomologicalComplex.d_comp_d, ModuleCat.hom_zero]

end Differential

section Values

variable {K}

/-- The boundary of an edge: `∂⟨a, b⟩ = ⟨b⟩ - ⟨a⟩` for `a < b`. -/
theorem d_single_edge (s : K.Simplex 1) (t₀ t₁ : K.Simplex 0) {a b : V} (hab : a < b)
    (hs : s.vertices = {a, b}) (h₀ : t₀.vertices = {a}) (h₁ : t₁.vertices = {b}) :
    ((K.simplicialChainComplex R).d 1 0).hom (Finsupp.single s 1) =
      (Finsupp.single t₁ 1 - Finsupp.single t₀ 1 : K.Simplex 0 →₀ R) := by
  have e₀ : s.deleteVertex 0 = t₁ :=
    Simplex.ext ((erase_orderEmbOfFin_pair_zero hs hab s.card_eq).trans h₁.symm)
  have e₁ : s.deleteVertex 1 = t₀ :=
    Simplex.ext ((erase_orderEmbOfFin_pair_one hs hab s.card_eq).trans h₀.symm)
  have key : simplicialBoundaryMap K R 0 (Finsupp.single s 1) =
      Finsupp.single t₁ 1 - Finsupp.single t₀ 1 := by
    rw [simplicialBoundaryMap_single, Fin.sum_univ_two, e₀, e₁]
    simp [sub_eq_add_neg]
  exact (LinearMap.congr_fun (d_hom K R 0) _).trans key

/-- The boundary of a triangle: `∂⟨a, b, c⟩ = ⟨b, c⟩ - ⟨a, c⟩ + ⟨a, b⟩` for `a < b < c`. -/
theorem d_single_triangle (s : K.Simplex 2) (e₀ e₁ e₂ : K.Simplex 1) {a b c : V} (hab : a < b)
    (hbc : b < c) (hs : s.vertices = {a, b, c}) (h₀ : e₀.vertices = {b, c})
    (h₁ : e₁.vertices = {a, c}) (h₂ : e₂.vertices = {a, b}) :
    ((K.simplicialChainComplex R).d 2 1).hom (Finsupp.single s 1) =
      (Finsupp.single e₀ 1 - Finsupp.single e₁ 1 + Finsupp.single e₂ 1 : K.Simplex 1 →₀ R) := by
  have f₀ : s.deleteVertex 0 = e₀ :=
    Simplex.ext ((erase_orderEmbOfFin_triple_zero hs hab hbc s.card_eq).trans h₀.symm)
  have f₁ : s.deleteVertex 1 = e₁ :=
    Simplex.ext ((erase_orderEmbOfFin_triple_one hs hab hbc s.card_eq).trans h₁.symm)
  have f₂ : s.deleteVertex 2 = e₂ :=
    Simplex.ext ((erase_orderEmbOfFin_triple_two hs hab hbc s.card_eq).trans h₂.symm)
  have key : simplicialBoundaryMap K R 1 (Finsupp.single s 1) =
      Finsupp.single e₀ 1 - Finsupp.single e₁ 1 + Finsupp.single e₂ 1 := by
    rw [simplicialBoundaryMap_single, Fin.sum_univ_three, f₀, f₁, f₂]
    simp [sub_eq_add_neg]
  exact (LinearMap.congr_fun (d_hom K R 1) _).trans key

/-- Over a non-zero ring, an edge is not a cycle. -/
theorem d_single_edge_ne_zero [Nontrivial R] (s : K.Simplex 1) :
    ((K.simplicialChainComplex R).d 1 0).hom (Finsupp.single s 1) ≠
      (0 : K.Simplex 0 →₀ R) := by
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 s.card_eq
  obtain ⟨a, b, hab, hs⟩ : ∃ a b : V, a < b ∧ s.vertices = {a, b} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hs⟩
    · exact ⟨y, x, h, hs.trans (pair_comm x y)⟩
  let ta : K.Simplex 0 := ⟨{a}, K.singleton_mem a, card_singleton a⟩
  let tb : K.Simplex 0 := ⟨{b}, K.singleton_mem b, card_singleton b⟩
  intro h
  have h' : (Finsupp.single tb 1 - Finsupp.single ta 1 : K.Simplex 0 →₀ R) = 0 :=
    (d_single_edge R s ta tb hab hs rfl rfl).symm.trans h
  have hne : ta ≠ tb := fun e => hab.ne (singleton_injective (congrArg Simplex.vertices e))
  have h1 := DFunLike.congr_fun h' tb
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne, sub_zero,
    Finsupp.zero_apply] at h1
  exact one_ne_zero h1

/-- The chain `⟨a, b⟩ + ⟨b, c⟩ - ⟨a, c⟩`, for `a < b < c`, is a cycle. -/
theorem d_single_add_single_sub_single (e₀ e₁ e₂ : K.Simplex 1) {a b c : V} (hab : a < b)
    (hbc : b < c) (h₀ : e₀.vertices = {b, c}) (h₁ : e₁.vertices = {a, c})
    (h₂ : e₂.vertices = {a, b}) :
    ((K.simplicialChainComplex R).d 1 0).hom
      (Finsupp.single e₂ 1 + Finsupp.single e₀ 1 - Finsupp.single e₁ 1 : K.Simplex 1 →₀ R) =
        (0 : K.Simplex 0 →₀ R) := by
  have ha : simplicialBoundaryMap K R 0 (Finsupp.single e₂ 1) = _ :=
    (LinearMap.congr_fun (d_hom K R 0) _).symm.trans
      (d_single_edge R e₂ ⟨{a}, K.singleton_mem a, card_singleton a⟩
        ⟨{b}, K.singleton_mem b, card_singleton b⟩ hab h₂ rfl rfl)
  have hb : simplicialBoundaryMap K R 0 (Finsupp.single e₀ 1) = _ :=
    (LinearMap.congr_fun (d_hom K R 0) _).symm.trans
      (d_single_edge R e₀ ⟨{b}, K.singleton_mem b, card_singleton b⟩
        ⟨{c}, K.singleton_mem c, card_singleton c⟩ hbc h₀ rfl rfl)
  have hc : simplicialBoundaryMap K R 0 (Finsupp.single e₁ 1) = _ :=
    (LinearMap.congr_fun (d_hom K R 0) _).symm.trans
      (d_single_edge R e₁ ⟨{a}, K.singleton_mem a, card_singleton a⟩
        ⟨{c}, K.singleton_mem c, card_singleton c⟩ (hab.trans hbc) h₁ rfl rfl)
  have key : simplicialBoundaryMap K R 0
      (Finsupp.single e₂ 1 + Finsupp.single e₀ 1 - Finsupp.single e₁ 1) = 0 := by
    rw [map_sub, map_add, ha, hb, hc]
    abel
  exact (LinearMap.congr_fun (d_hom K R 0) _).trans key

omit [LinearOrder V] in
/-- The complex with vertices only has no simplices of positive dimension. -/
theorem isEmpty_simplex_bot (q : ℕ) :
    IsEmpty ((⊥ : AbstractSimplicialComplex V).Simplex (q + 1)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, s.vertices = {v} := s.mem
  have := s.card_eq
  rw [hv, card_singleton] at this
  omega

/-- The complex with vertices only has no chains in positive degrees. -/
theorem subsingleton_X_bot (q : ℕ) :
    Subsingleton (((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).X (q + 1)) :=
  have := isEmpty_simplex_bot (V := V) q
  inferInstanceAs (Subsingleton ((⊥ : AbstractSimplicialComplex V).Simplex (q + 1) →₀ R))

/-- The homology of the complex with vertices only vanishes in positive degrees. -/
theorem isZero_homology_bot (q : ℕ) :
    IsZero (((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).homology (q + 1)) :=
  have := subsingleton_X_bot (V := V) R q
  ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton
    (((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).X (q + 1)))

/-- The homology in degree `0` of the complex with vertices only is the module of `0`-chains,
which is free on the vertices. -/
theorem nonempty_homology_zero_bot_iso :
    Nonempty (((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).homology 0 ≅
      ((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).X 0) := by
  have := subsingleton_X_bot (V := V) R 0
  have h1 : ((⊥ : AbstractSimplicialComplex V).simplicialChainComplex R).d 1 0 = 0 :=
    (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  exact ⟨(HomologicalComplex.isoHomologyπ _ 1 0 (by simp) h1).symm ≪≫
    HomologicalComplex.iCyclesIso _ 0 0 (by simp) (HomologicalComplex.shape _ _ _ (by simp))⟩

end Values

section Triangle

/-- The hollow triangle: the complex on the vertices `0 < 1 < 2` whose simplices are the nonempty
sets of at most two vertices, the boundary of the full triangle `⊤`. -/
def hollowTriangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, (card_le_card hts).trans hs.2⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simp⟩

/-- A complex on three vertices in which every pair of vertices is an edge. -/
def HasEdges (L : AbstractSimplicialComplex (Fin 3)) : Prop :=
  ∀ s : Finset (Fin 3), s.card = 2 → s ∈ L

/-- Every pair of vertices is an edge of the hollow triangle. -/
theorem hasEdges_hollowTriangle : HasEdges hollowTriangle := fun s hs =>
  ⟨card_pos.1 (by omega), hs.le⟩

/-- Every pair of vertices is an edge of the full triangle. -/
theorem hasEdges_top : HasEdges (⊤ : AbstractSimplicialComplex (Fin 3)) := fun s hs =>
  card_pos.1 (by omega)

/-- The hollow triangle has three vertices and three edges: for `q ≤ 1` it has as many
`q`-simplices as the full triangle. -/
theorem card_simplex_hollowTriangle {q : ℕ} (hq : q ≤ 1) :
    Nat.card (hollowTriangle.Simplex q) = Nat.choose 3 (q + 1) := by
  let e : hollowTriangle.Simplex q ≃
      {s : Finset (Fin 3) // s ∈ powersetCard (q + 1) (univ : Finset (Fin 3))} :=
    { toFun := fun s => ⟨s.vertices, mem_powersetCard.2 ⟨subset_univ _, s.card_eq⟩⟩
      invFun := fun s =>
        ⟨s.1, ⟨card_pos.1 (by rw [(mem_powersetCard.1 s.2).2]; exact Nat.succ_pos q), by
          rw [(mem_powersetCard.1 s.2).2]; omega⟩, (mem_powersetCard.1 s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, card_powersetCard, card_univ, Fintype.card_fin]

/-- The hollow triangle has no simplices of dimension two or more. -/
theorem isEmpty_simplex_hollowTriangle (q : ℕ) : IsEmpty (hollowTriangle.Simplex (q + 2)) := by
  refine ⟨fun s => ?_⟩
  have h1 : s.vertices.card ≤ 2 := s.mem.2
  have h2 := s.card_eq
  omega

variable {L : AbstractSimplicialComplex (Fin 3)}

/-- The vertex `⟨v⟩` of a complex on three vertices. -/
def vtx (L : AbstractSimplicialComplex (Fin 3)) (v : Fin 3) : L.Simplex 0 :=
  ⟨{v}, L.singleton_mem v, card_singleton v⟩

/-- The edge with the vertices `a ≠ b` of a complex on three vertices with all three edges. -/
def edge (hK : HasEdges L) (a b : Fin 3) (h : a ≠ b) : L.Simplex 1 :=
  ⟨{a, b}, hK _ (card_pair h), card_pair h⟩

/-- The triangle `⟨0, 1, 2⟩`, the simplex of dimension two of the full triangle. -/
def topTriangle : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 2 :=
  ⟨univ, univ_nonempty, by decide⟩

/-- The chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩` that runs once around the triangle. -/
noncomputable def triangleCycle (hK : HasEdges L) : L.Simplex 1 →₀ R :=
  Finsupp.single (edge hK 0 1 (by decide)) 1 + Finsupp.single (edge hK 1 2 (by decide)) 1 -
    Finsupp.single (edge hK 0 2 (by decide)) 1

/-- The three edges `⟨0, 1⟩`, `⟨1, 2⟩`, `⟨0, 2⟩` are the only `1`-simplices. -/
theorem eq_edge (hK : HasEdges L) (s : L.Simplex 1) :
    s = edge hK 0 1 (by decide) ∨ s = edge hK 1 2 (by decide) ∨ s = edge hK 0 2 (by decide) := by
  have h : ∀ t : Finset (Fin 3), t.card = 2 → t = {0, 1} ∨ t = {1, 2} ∨ t = {0, 2} := by decide
  rcases h s.vertices s.card_eq with h | h | h
  · exact Or.inl (Simplex.ext h)
  · exact Or.inr (Or.inl (Simplex.ext h))
  · exact Or.inr (Or.inr (Simplex.ext h))

/-- The three edges are different. -/
theorem edge_ne (hK : HasEdges L) :
    edge hK 0 1 (by decide) ≠ edge hK 1 2 (by decide) ∧
      edge hK 0 1 (by decide) ≠ edge hK 0 2 (by decide) ∧
      edge hK 1 2 (by decide) ≠ edge hK 0 2 (by decide) :=
  ⟨fun h => absurd (congrArg Simplex.vertices h)
      (show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide),
    fun h => absurd (congrArg Simplex.vertices h)
      (show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide),
    fun h => absurd (congrArg Simplex.vertices h)
      (show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide)⟩

/-- A `1`-chain is the combination of the three edges with its three coefficients. -/
theorem chain_eq (hK : HasEdges L) (x : L.Simplex 1 →₀ R) :
    x = Finsupp.single (edge hK 0 1 (by decide)) (x (edge hK 0 1 (by decide))) +
      Finsupp.single (edge hK 1 2 (by decide)) (x (edge hK 1 2 (by decide))) +
      Finsupp.single (edge hK 0 2 (by decide)) (x (edge hK 0 2 (by decide))) := by
  obtain ⟨h01, h02, h12⟩ := edge_ne hK
  ext s
  rcases eq_edge hK s with rfl | rfl | rfl
  · simp [Finsupp.single_eq_of_ne, h01, h02]
  · simp [Finsupp.single_eq_of_ne, h01.symm, h12]
  · simp [Finsupp.single_eq_of_ne, h02.symm, h12.symm]

/-- The boundary of an edge with a coefficient: `∂(r ⟨a, b⟩) = r ⟨b⟩ - r ⟨a⟩` for `a < b`. -/
theorem simplicialBoundaryMap_single_edge (hK : HasEdges L) {a b : Fin 3} (hab : a < b) (r : R) :
    simplicialBoundaryMap L R 0 (Finsupp.single (edge hK a b hab.ne) r) =
      Finsupp.single (vtx L b) r - Finsupp.single (vtx L a) r := by
  have h : simplicialBoundaryMap L R 0 (Finsupp.single (edge hK a b hab.ne) 1) =
      (Finsupp.single (vtx L b) 1 - Finsupp.single (vtx L a) 1 : L.Simplex 0 →₀ R) :=
    (LinearMap.congr_fun (d_hom L R 0) _).symm.trans
      (d_single_edge R (edge hK a b hab.ne) (vtx L a) (vtx L b) hab rfl rfl rfl)
  have hr : (Finsupp.single (edge hK a b hab.ne) r : L.Simplex 1 →₀ R) =
      r • Finsupp.single (edge hK a b hab.ne) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hr, map_smul, h, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- In a complex on three vertices with all three edges, the `1`-cycles are the multiples of the
chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩`. -/
theorem simplicialBoundaryMap_eq_zero_iff (hK : HasEdges L) (x : L.Simplex 1 →₀ R) :
    simplicialBoundaryMap L R 0 x = 0 ↔ ∃ r : R, x = r • triangleCycle R hK := by
  have hv : Function.Injective (vtx L) := fun _ _ h =>
    singleton_injective (congrArg Simplex.vertices h)
  have h01 : vtx L 0 ≠ vtx L 1 := fun h => absurd (hv h) (by decide)
  have h02 : vtx L 0 ≠ vtx L 2 := fun h => absurd (hv h) (by decide)
  have h12 : vtx L 1 ≠ vtx L 2 := fun h => absurd (hv h) (by decide)
  have e01 := simplicialBoundaryMap_single_edge R hK (by decide : (0 : Fin 3) < 1)
  have e12 := simplicialBoundaryMap_single_edge R hK (by decide : (1 : Fin 3) < 2)
  have e02 := simplicialBoundaryMap_single_edge R hK (by decide : (0 : Fin 3) < 2)
  constructor
  · intro hx
    rw [chain_eq R hK x, map_add, map_add, e01, e12, e02] at hx
    have e0 := DFunLike.congr_fun hx (vtx L 0)
    have e1 := DFunLike.congr_fun hx (vtx L 1)
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h12,
      Finsupp.single_eq_of_ne h01.symm, Finsupp.zero_apply, sub_zero, zero_sub, add_zero]
      at e0 e1
    have hb : x (edge hK 1 2 (by decide)) = x (edge hK 0 1 (by decide)) :=
      (add_neg_eq_zero.1 e1).symm
    have hc : x (edge hK 0 2 (by decide)) = -x (edge hK 0 1 (by decide)) := by
      rw [neg_add_eq_zero] at e0
      rw [e0, neg_neg]
    refine ⟨x (edge hK 0 1 (by decide)), ?_⟩
    conv_lhs => rw [chain_eq R hK x, hb, hc]
    rw [triangleCycle, smul_sub, smul_add, Finsupp.smul_single, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_neg, sub_eq_add_neg]
  · rintro ⟨r, rfl⟩
    rw [map_smul, triangleCycle, map_sub, map_add, e01, e12, e02]
    rw [show (Finsupp.single (vtx L 1) (1 : R) - Finsupp.single (vtx L 0) 1 +
      (Finsupp.single (vtx L 2) 1 - Finsupp.single (vtx L 1) 1) -
      (Finsupp.single (vtx L 2) 1 - Finsupp.single (vtx L 0) 1) : L.Simplex 0 →₀ R) = 0 by abel,
      smul_zero]

/-- The coefficient of the chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩` at the edge `⟨0, 1⟩` is `1`: over a
nonzero ring the chain is not zero. -/
theorem triangleCycle_apply (hK : HasEdges L) :
    triangleCycle R hK (edge hK 0 1 (by decide)) = 1 := by
  obtain ⟨h01, h02, -⟩ := edge_ne hK
  simp only [triangleCycle, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02, add_zero, sub_zero]

/-- The `1`-cycles of a complex on three vertices with all three edges form a free module of
rank one: `r ↦ r • (⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩)` is a linear equivalence from the ring onto them.
For the hollow triangle, which has no `2`-chains, this is its first homology. -/
theorem exists_linearEquiv_ker_simplicialBoundaryMap (hK : HasEdges L) :
    ∃ e : R ≃ₗ[R] LinearMap.ker (simplicialBoundaryMap L R 0),
      ∀ r : R, (e r : L.Simplex 1 →₀ R) = r • triangleCycle R hK := by
  have hval : ∀ r : R, (r • triangleCycle R hK) (edge hK 0 1 (by decide)) = r := fun r => by
    rw [Finsupp.smul_apply, triangleCycle_apply, smul_eq_mul, mul_one]
  let f : R →ₗ[R] LinearMap.ker (simplicialBoundaryMap L R 0) :=
    (LinearMap.toSpanSingleton R _ (triangleCycle R hK)).codRestrict _ fun r =>
      (simplicialBoundaryMap_eq_zero_iff R hK _).2 ⟨r, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun r s h => ?_, fun x => ?_⟩
    · have h' : r • triangleCycle R hK = s • triangleCycle R hK := congrArg Subtype.val h
      rw [← hval r, ← hval s, h']
    · obtain ⟨r, hr⟩ := (simplicialBoundaryMap_eq_zero_iff R hK x.1).1 x.2
      exact ⟨r, Subtype.ext hr.symm⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun r => rfl⟩

/-- In the full triangle the chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩` is the boundary of the triangle
`⟨0, 1, 2⟩`. -/
theorem simplicialBoundaryMap_single_topTriangle :
    simplicialBoundaryMap (⊤ : AbstractSimplicialComplex (Fin 3)) R 1
        (Finsupp.single topTriangle 1) = triangleCycle R hasEdges_top := by
  have h : simplicialBoundaryMap (⊤ : AbstractSimplicialComplex (Fin 3)) R 1
      (Finsupp.single topTriangle 1) = _ :=
    (LinearMap.congr_fun (d_hom _ R 1) _).symm.trans
      (d_single_triangle R topTriangle (edge hasEdges_top 1 2 (by decide))
        (edge hasEdges_top 0 2 (by decide)) (edge hasEdges_top 0 1 (by decide))
        (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2) (by decide) rfl rfl rfl)
  rw [h, triangleCycle]
  abel

/-- The simplicial chain complex of a complex on three vertices is exact in degree `1` exactly
when every `1`-cycle is the boundary of a `2`-chain. -/
theorem exactAt_one_iff (L : AbstractSimplicialComplex (Fin 3)) :
    (L.simplicialChainComplex R).ExactAt 1 ↔
      ∀ x : L.Simplex 1 →₀ R, simplicialBoundaryMap L R 0 x = 0 →
        ∃ y : L.Simplex 2 →₀ R, simplicialBoundaryMap L R 1 y = x := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change (∀ x : L.Simplex 1 →₀ R, ((L.simplicialChainComplex R).d 1 0).hom x = 0 →
    ∃ y : L.Simplex 2 →₀ R, ((L.simplicialChainComplex R).d 2 1).hom y = x) ↔ _
  rw [d_hom, d_hom]
  exact Iff.rfl

/-- The first homology of the hollow triangle with coefficients in a nonzero ring does not
vanish: the chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩` is a cycle and not a boundary. -/
theorem not_isZero_homology_one_hollowTriangle [Nontrivial R] :
    ¬ IsZero ((hollowTriangle.simplicialChainComplex R).homology 1) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, exactAt_one_iff]
  intro h
  obtain ⟨y, hy⟩ := h (triangleCycle R hasEdges_hollowTriangle)
    ((simplicialBoundaryMap_eq_zero_iff R hasEdges_hollowTriangle _).2 ⟨1, (one_smul _ _).symm⟩)
  have := isEmpty_simplex_hollowTriangle 0
  rw [Subsingleton.elim y 0, map_zero] at hy
  have h1 := triangleCycle_apply R hasEdges_hollowTriangle
  rw [← hy, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- The first homology of the full triangle vanishes: every `1`-cycle is a multiple of the
boundary of the triangle `⟨0, 1, 2⟩`. -/
theorem isZero_homology_one_top :
    IsZero (((⊤ : AbstractSimplicialComplex (Fin 3)).simplicialChainComplex R).homology 1) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, exactAt_one_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := (simplicialBoundaryMap_eq_zero_iff R hasEdges_top x).1 hx
  exact ⟨r • Finsupp.single topTriangle 1, by
    rw [map_smul, simplicialBoundaryMap_single_topTriangle]⟩

end Triangle

section Integral

omit [LinearOrder V] in
/-- Different simplicial chains give different formal sums of finite sets. -/
theorem lmapDomain_vertices_injective (q : ℕ) :
    Function.Injective (Finsupp.lmapDomain ℤ ℤ (Simplex.vertices : K.Simplex q → Finset V)) :=
  Finsupp.mapDomain_injective fun _ _ h => Simplex.ext h

/-- The boundary `AbstractSimplicialComplex.faceBoundary` of a finite set with `k ≥ 2` elements
is the alternating sum over its vertices in increasing order. -/
theorem faceBoundary_eq_sum {s : Finset V} {k : ℕ} (h : s.card = k) (hk : 2 ≤ k) :
    faceBoundary s =
      ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (s.erase (s.orderEmbOfFin h j)) 1 := by
  subst h
  rw [faceBoundary, if_pos hk]

end Integral

end AbstractSimplicialComplex.simplicialChainComplexTests
