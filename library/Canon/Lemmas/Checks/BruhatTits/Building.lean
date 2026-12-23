/-
The Bruhat–Tits tree of `SL₂` is a building whose apartments are lines.
-/
import Canon.Lemmas.BruhatTits.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# The Bruhat–Tits tree satisfies the axioms of a building

A basis `f₁`, `f₂` of the plane `K²` gives an apartment: the classes of the lattices
`R ϖ^a f₁ + R ϖ^b f₂`. In dimension one the axioms of a Euclidean building say that

* every apartment is a line, the tessellation of `ℝ` by intervals;
* every vertex is an end of at least three edges;
* any two simplices lie in one apartment;
* two apartments that contain the same two simplices are isomorphic by a map that fixes the
  vertices of these simplices.

`tree_building` proves them for the graph on the homothety classes of lattices; the isomorphism in
the last axiom fixes every common vertex of the two apartments.
-/

open BruhatTitsB SimpleGraph

namespace Checks.BruhatTits

section Tree

variable {V : Type*} {G : SimpleGraph V}

/-- In a tree a vertex has at most one neighbour that is nearer to a given vertex. -/
theorem eq_of_adj_of_dist (hG : G.IsTree) {u x y v : V} (hx : G.Adj u x) (hy : G.Adj u y)
    (hxv : G.dist u v = G.dist x v + 1) (hyv : G.dist u v = G.dist y v + 1) : x = y := by
  obtain ⟨p, hp⟩ := (hG.connected x v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hG.connected y v).exists_walk_length_eq_dist
  have hp' := (Walk.cons hx p).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, hxv])
  have hq' := (Walk.cons hy q).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hyv])
  have h := congrArg (fun r : G.Path u v => r.1.snd)
    ((hG.isAcyclic.subsingleton_path u v).elim ⟨_, hp'⟩ ⟨_, hq'⟩)
  simpa using h

/-- A curve `φ` in a tree that measures distances as `ℤ` does contains the neighbours of its
vertices that are nearer to another one of its vertices. -/
theorem mem_range_of_dist (hG : G.IsTree) {φ : ℤ → V}
    (hφ : ∀ i j, G.dist (φ i) (φ j) = (i - j).natAbs) {i j : ℤ} {x : V} (hx : G.Adj (φ i) x)
    (h : G.dist (φ i) (φ j) = G.dist x (φ j) + 1) : x ∈ Set.range φ := by
  have hij : i ≠ j := by
    rintro rfl
    simp at h
  obtain ⟨k, hk, hkj⟩ : ∃ k, (i - k).natAbs = 1 ∧ (i - j).natAbs = (k - j).natAbs + 1 := by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact ⟨i + 1, by omega, by omega⟩
    · exact ⟨i - 1, by omega, by omega⟩
  exact ⟨k, eq_of_adj_of_dist hG (dist_eq_one_iff_adj.1 (by rw [hφ, hk])) hx
    (by rw [hφ, hφ, hkj]) h⟩

/-- A set of pairwise adjacent vertices of a tree with an edge consists of ends of one edge. -/
theorem exists_edge_of_isClique (hG : G.IsTree) [Nontrivial V] {s : Set V} (hs : G.IsClique s) :
    ∃ x y, G.Adj x y ∧ s ⊆ {x, y} := by
  have hadj (x : V) : ∃ y, G.Adj x y := hG.connected.preconnected.exists_adj_of_nontrivial x
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨x⟩ := hG.connected.nonempty
    obtain ⟨y, hy⟩ := hadj x
    exact ⟨x, y, hy, Set.empty_subset _⟩
  · by_cases h : ∃ y ∈ s, y ≠ x
    · obtain ⟨y, hy, hyx⟩ := h
      refine ⟨x, y, hs hx hy hyx.symm, fun z hz => ?_⟩
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      exact hG.dist_ne_of_adj x (hs hy hz (Ne.symm hne.2))
        ((dist_eq_one_iff_adj.2 (hs hx hy hyx.symm)).trans
          (dist_eq_one_iff_adj.2 (hs hx hz (Ne.symm hne.1))).symm)
    · push Not at h
      obtain ⟨y, hy⟩ := hadj x
      exact ⟨x, y, hy, fun z hz => Or.inl (h z hz)⟩

/-- Two edges of a tree have ends `u` and `v` such that the way from `u` to `v` runs along both. -/
theorem exists_ends (hG : G.IsTree) {x x' y y' : V} (hx : G.Adj x x') (hy : G.Adj y y') :
    ∃ u u' v v', G.Adj u u' ∧ G.Adj v v' ∧ ({x, x'} : Set V) ⊆ {u, u'} ∧
      ({y, y'} : Set V) ⊆ {v, v'} ∧ G.dist u v = G.dist u' v + 1 ∧
      G.dist v u = G.dist v' u + 1 := by
  have h₁ := hG.dist_eq_dist_add_one_of_adj y hx
  have h₂ := hG.dist_eq_dist_add_one_of_adj y' hx
  have h₃ := hG.dist_eq_dist_add_one_of_adj x hy
  have h₄ := hG.dist_eq_dist_add_one_of_adj x' hy
  simp only [dist_comm (u := y), dist_comm (u := y')] at h₁ h₂ ⊢
  by_cases h : G.dist x y = G.dist x' y + 1 ∧ G.dist x y = G.dist x y' + 1
  · exact ⟨x, x', y, y', hx, hy, subset_rfl, subset_rfl, h.1, by simpa only [dist_comm] using h.2⟩
  by_cases h' : G.dist x y' = G.dist x' y' + 1 ∧ G.dist x y' = G.dist x y + 1
  · exact ⟨x, x', y', y, hx, hy.symm, subset_rfl, (Set.pair_comm _ _).subset, h'.1,
      by simpa only [dist_comm] using h'.2⟩
  by_cases h'' : G.dist x' y = G.dist x y + 1 ∧ G.dist x' y = G.dist x' y' + 1
  · exact ⟨x', x, y, y', hx.symm, hy, (Set.pair_comm _ _).subset, subset_rfl, h''.1,
      by simpa only [dist_comm] using h''.2⟩
  exact ⟨x', x, y', y, hx.symm, hy.symm, (Set.pair_comm _ _).subset, (Set.pair_comm _ _).subset,
    by omega, by rw [dist_comm, dist_comm (u := y)]; omega⟩

/-- A curve that measures distances as `ℤ` does is a line. -/
theorem exists_iso_hasse {A : Set V} {φ : ℤ → V} (hA : Set.range φ = A)
    (hφ : ∀ i j, G.dist (φ i) (φ j) = (i - j).natAbs) :
    ∃ e : hasse ℤ ≃g G.induce A, ∀ i, (e i).1 = φ i := by
  have hinj : Function.Injective φ := fun i j h => by
    have := hφ i j
    rw [h, dist_self] at this
    omega
  refine ⟨⟨(Equiv.ofInjective φ hinj).trans (Equiv.setCongr hA), fun {i j} => ?_⟩, fun i => rfl⟩
  change G.Adj (φ i) (φ j) ↔ _
  rw [← dist_eq_one_iff_adj, hφ, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
  omega

end Tree

/-- A partial map of `ℤ` that keeps distances is a reflection or a translation. -/
theorem exists_equiv_int (r : ℤ → ℤ → Prop)
    (hr : ∀ i j i' j', r i j → r i' j' → (i - i').natAbs = (j - j').natAbs) :
    ∃ e : ℤ ≃ ℤ, (∀ i j, (e i - e j).natAbs = (i - j).natAbs) ∧ ∀ i j, r i j → e i = j := by
  by_cases h : ∃ i₀ j₀, r i₀ j₀
  swap
  · push Not at h
    exact ⟨Equiv.refl ℤ, fun _ _ => rfl, fun i j hij => (h i j hij).elim⟩
  obtain ⟨i₀, j₀, h₀⟩ := h
  by_cases h : ∃ i₁ j₁, r i₁ j₁ ∧ i₁ - i₀ ≠ j₁ - j₀
  · obtain ⟨i₁, j₁, h₁, hne⟩ := h
    have h01 := hr _ _ _ _ h₁ h₀
    refine ⟨Equiv.subLeft (i₀ + j₀), fun i j => ?_, fun i j hij => ?_⟩
    · simp only [Equiv.subLeft_apply]
      omega
    · have h0 := hr _ _ _ _ hij h₀
      have h1 := hr _ _ _ _ hij h₁
      simp only [Equiv.subLeft_apply]
      omega
  · push Not at h
    refine ⟨Equiv.addRight (j₀ - i₀), fun i j => ?_, fun i j hij => ?_⟩
    · simp only [Equiv.coe_addRight]
      omega
    · have := h i j hij
      simp only [Equiv.coe_addRight]
      omega

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The apartment of the basis `f₁`, `f₂` of the plane: the classes of the lattices
`R ϖ^a f₁ + R ϖ^b f₂`, for all integers `a` and `b`. -/
def apartment (ϖ : R) (f₁ f₂ : Fin 2 → K) : Set (Vertex R K) :=
  {x | ∃ (a b : ℤ) (L : Lattice R K), Vertex.mk L = x ∧
    L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂}}

/-- An apartment is a line: its vertices are numbered by the integers, and the distance of two of
them is the difference of their numbers. -/
theorem exists_range_eq_apartment {ϖ : R} (hϖ : Irreducible ϖ) {f₁ f₂ : Fin 2 → K}
    (hf : LinearIndependent K ![f₁, f₂]) :
    ∃ φ : ℤ → Vertex R K, Set.range φ = apartment ϖ f₁ f₂ ∧
      ∀ i j, (tree R K).dist (φ i) (φ j) = (i - j).natAbs := by
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  choose L hL using fun i : ℤ => exists_lattice_span_pair (K := K) hϖ hf 0 i
  have h (a b : ℤ) (M : Lattice R K)
      (hM : M.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂}) (i : ℤ) :
      (tree R K).dist (Vertex.mk M) (Vertex.mk (L i)) = ((b - a) - (i - 0)).natAbs := by
    have hLi := hL i
    rw [span_pair_smul_eq_mapMat, ← hg] at hM hLi
    exact tree_dist_mk_mapMat_diagLattice hϖ g M (L i) hM hLi
  refine ⟨fun i => Vertex.mk (L i), Set.ext fun x => ⟨?_, ?_⟩, fun i j => ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨0, i, L i, rfl, hL i⟩
  · rintro ⟨a, b, M, rfl, hM⟩
    refine ⟨b - a, (tree_connected.dist_eq_zero_iff.1 ?_).symm⟩
    rw [h a b M hM]
    simp
  · rw [h 0 i (L i) (hL i) j]
    simp

/-- **The Bruhat–Tits tree is a building of dimension one**, with the apartments of the bases of
the plane: apartments are lines, every vertex lies on at least three edges, two simplices lie in
one apartment, and any two apartments are isomorphic by a map that fixes their common vertices. -/
theorem tree_building {ϖ : R} (hϖ : Irreducible ϖ) :
    (∀ f₁ f₂ : Fin 2 → K, LinearIndependent K ![f₁, f₂] →
      Nonempty (hasse ℤ ≃g (tree R K).induce (apartment ϖ f₁ f₂))) ∧
    (∀ x : Vertex R K, 3 ≤ ((tree R K).neighborSet x).encard) ∧
    (∀ s t : Set (Vertex R K), (tree R K).IsClique s → (tree R K).IsClique t →
      ∃ f₁ f₂ : Fin 2 → K, LinearIndependent K ![f₁, f₂] ∧ s ∪ t ⊆ apartment ϖ f₁ f₂) ∧
    ∀ f₁ f₂ f₁' f₂' : Fin 2 → K, LinearIndependent K ![f₁, f₂] → LinearIndependent K ![f₁', f₂'] →
      ∃ e : (tree R K).induce (apartment ϖ f₁ f₂) ≃g (tree R K).induce (apartment ϖ f₁' f₂'),
        ∀ x, x.1 ∈ apartment ϖ f₁' f₂' → (e x).1 = x.1 := by
  have hT : (tree R K).IsTree := tree_isTree
  refine ⟨fun f₁ f₂ hf => ?_, fun x => ?_, fun s t hs ht => ?_, fun f₁ f₂ f₁' f₂' hf hf' => ?_⟩
  · obtain ⟨φ, hA, hφ⟩ := exists_range_eq_apartment hϖ hf
    exact ⟨(exists_iso_hasse hA hφ).choose⟩
  · obtain ⟨y₁, y₂, y₃, h₁, h₂, h₃, h12, h13, h23⟩ := exists_three_adj x
    rw [← Set.encard_eq_three.2 ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩]
    refine Set.encard_le_encard ?_
    rintro y (rfl | rfl | rfl)
    exacts [h₁.symm, h₂.symm, h₃.symm]
  · have : Nontrivial (Vertex R K) := by
      obtain ⟨x⟩ := hT.connected.nonempty
      obtain ⟨y, _, _, h, _⟩ := exists_three_adj x
      exact ⟨y, x, h.ne⟩
    obtain ⟨x, x', hx, hs⟩ := exists_edge_of_isClique hT hs
    obtain ⟨y, y', hy, ht⟩ := exists_edge_of_isClique hT ht
    obtain ⟨u, u', v, v', hu, hv, hxu, hyv, h, h'⟩ := exists_ends hT hx hy
    obtain ⟨f₁, f₂, n, L, L', hf, rfl, rfl, hL, hL'⟩ := exists_apartment hϖ u v
    obtain ⟨φ, hA, hφ⟩ := exists_range_eq_apartment hϖ hf
    obtain ⟨i, hi⟩ : Vertex.mk L ∈ Set.range φ := hA ▸ ⟨0, 0, L, rfl, by simpa using hL⟩
    obtain ⟨j, hj⟩ : Vertex.mk L' ∈ Set.range φ := hA ▸ ⟨0, n, L', rfl, by simpa using hL'⟩
    rw [← hi, ← hj] at h h'
    refine ⟨f₁, f₂, hf, hA ▸ Set.union_subset ((hs.trans hxu).trans ?_) ((ht.trans hyv).trans ?_)⟩
    · rintro _ (rfl | rfl)
      exacts [⟨i, hi⟩, mem_range_of_dist hT hφ (hi ▸ hu) h]
    · rintro _ (rfl | rfl)
      exacts [⟨j, hj⟩, mem_range_of_dist hT hφ (hj ▸ hv) h']
  · obtain ⟨φ, hA, hφ⟩ := exists_range_eq_apartment hϖ hf
    obtain ⟨ψ, hB, hψ⟩ := exists_range_eq_apartment hϖ hf'
    obtain ⟨e, he⟩ := exists_iso_hasse hA hφ
    obtain ⟨e', he'⟩ := exists_iso_hasse hB hψ
    obtain ⟨σ, hσ, hr⟩ := exists_equiv_int (fun i j => φ i = ψ j) fun i j i' j' h h' => by
      rw [← hφ, ← hψ, h, h']
    refine ⟨e.symm.trans (RelIso.trans ⟨σ, fun {i j} => ?_⟩ e'), fun x hx => ?_⟩
    · have := hσ i j
      simp only [hasse_adj, Order.covBy_iff_add_one_eq]
      omega
    · obtain ⟨i, rfl⟩ := e.surjective x
      rw [← hB] at hx
      obtain ⟨j, hj⟩ := hx
      have h := hr i j (by rw [← he, hj])
      simp [he', he, h, hj]

end Checks.BruhatTits
