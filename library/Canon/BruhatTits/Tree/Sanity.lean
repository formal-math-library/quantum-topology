/-
Tests for the Bruhat–Tits tree.
-/
import Canon.BruhatTits.Tree
import Canon.Lemmas.BruhatTits.Vertex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Tests for `Canon.BruhatTits.Tree`

Throughout, `R` is a discrete valuation ring with fraction field `K`, and `ϖ` a uniformiser.
Lattices are given by generators: the standard lattice `R²` is `Submodule.span R {![1, 0],
![0, 1]}`, and for a basis `f₁`, `f₂` of the plane and integers `a`, `b` the lattice
`R ϖ^a f₁ + R ϖ^b f₂` is `Submodule.span R {ϖ^a • f₁, ϖ^b • f₂}`.

* Vertices: every vertex is the class of a lattice, a free module of rank two; classes agree
  exactly for homothetic lattices; `K²`, `0` and a line are not lattices; the classes of the
  lattices `R ϖ^a f₁ + R ϖ^b f₂`, for a basis `f`, are told apart by `b - a`; there are
  infinitely many vertices.
* Adjacency: in terms of a uniformiser, of representatives, and of the covering relation; the
  representative of a neighbour below a given lattice is unique; the classes of
  `R ϖ^a f₁ + R ϖ^b f₂` are adjacent exactly when their numbers `b - a` differ by one, and
  their distance is the absolute value of the difference of their numbers; the graph is a
  tree, every vertex has at least three neighbours, and any two vertices lie in a common
  apartment.
* Action: `g [L]` is the class of the lattice spanned by the images of a basis; it preserves
  adjacency, moves no vertex to a neighbour, and fixes both ends of an edge that it maps to
  itself; the stabiliser of the standard vertex is `SL₂(R)`, and that of the class of
  `R e₁ + R ϖ e₂` consists of the matrices with `a`, `ϖ b`, `ϖ⁻¹ c`, `d` in `R`: the matrix
  with rows `(1, ϖ⁻¹)`, `(0, 1)` fixes this class and moves the standard vertex, and its
  transpose moves both; an element fixes a vertex exactly when its trace lies in `R`; the diagonal matrix with entries `ϖ`, `ϖ⁻¹` fixes no vertex;
  `GL₂(K)` is transitive on vertices and moves vertices to neighbours; `SL₂(K)` is transitive
  on edges, and on the pairs of an apartment of a basis and an edge in it; the valuation of
  the determinant modulo `2` is a type function, preserved by `SL₂(K)`; an invertible matrix
  moves every vertex by a distance of the parity of the valuation of its determinant.
* The 2-adic tree, and the tree of a valuation subring.
-/

namespace BruhatTitsB.TreeSanity

open scoped Pointwise

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### Vertices -/

/-- Every vertex is the class of a lattice. -/
theorem exists_rep (x : Vertex R K) : ∃ L : Lattice R K, Vertex.mk L = x :=
  Vertex.exists_mk_eq x

/-- A lattice representing a vertex is a free `R`-module of rank two. -/
theorem rep_free_of_rank_two (x : Vertex R K) (L : Lattice R K) (_h : Vertex.mk L = x) :
    Module.Free R L.1 ∧ Module.finrank R L.1 = 2 := by
  have hL := L.2
  exact ⟨inferInstance, by simpa using Submodule.IsLattice.finrank_of_pi K L.1⟩

/-- Two lattices have the same class exactly when they are homothetic: one is the multiple of
the other by a non-zero scalar of `K`. -/
theorem mk_eq_mk_iff_homothetic (L L' : Lattice R K) :
    Vertex.mk L = Vertex.mk L' ↔ ∃ a : K, a ≠ 0 ∧ L.1 = a • L'.1 :=
  Vertex.mk_eq_mk_iff

/-- The standard vertex: there is a vertex represented by the standard lattice `R²`, spanned
by `(1, 0)` and `(0, 1)`. -/
theorem exists_vertex_std : ∃ (x : Vertex R K) (L : Lattice R K),
    Vertex.mk L = x ∧ L.1 = Submodule.span R {![1, 0], ![0, 1]} :=
  ⟨_, ⟨stdLattice R K, isLattice_stdLattice⟩, rfl, span_pair_eq_stdLattice.symm⟩

/-- For a basis `f₁`, `f₂` of the plane and integers `a`, `b`, there is a vertex represented
by the lattice `R ϖ^a f₁ + R ϖ^b f₂`. -/
theorem exists_vertex_diag {ϖ : R} (hϖ : Irreducible ϖ) (f₁ f₂ : Fin 2 → K)
    (hf : LinearIndependent K ![f₁, f₂]) (a b : ℤ) :
    ∃ (x : Vertex R K) (L : Lattice R K), Vertex.mk L = x ∧
      L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} := by
  obtain ⟨L, hL⟩ := exists_lattice_span_pair (R := R) hϖ hf a b
  exact ⟨_, L, rfl, hL⟩

/-- The plane `K²`, the zero submodule and the line `R e₁` represent no vertex: the first is
not finitely generated, the others do not span the plane. -/
theorem rep_ne_top_bot_line (x : Vertex R K) (L : Lattice R K) (_h : Vertex.mk L = x) :
    L.1 ≠ ⊤ ∧ L.1 ≠ ⊥ ∧ L.1 ≠ Submodule.span R {Pi.single 0 1} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hspan := L.2.span_eq_top
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : (algebraMap R K ϖ)⁻¹ • L.1 ≤ L.1 := by
      rw [h]
      exact le_top
    have h2 := (smul_le_self_iff L.2).1 h1
    rw [← zpow_neg_one, zpow_mem_range_iff hϖ] at h2
    omega
  · rw [h] at hspan
    simp at hspan
  · rw [h, Submodule.span_span_of_tower] at hspan
    have h1 : (Pi.single 1 1 : Fin 2 → K) ∈ Submodule.span K {(Pi.single 0 1 : Fin 2 → K)} := by
      rw [hspan]
      trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    have := congrFun hc 1
    simp at this

/-- The standard vertex and the class of `R e₁ + R ϖ e₂` are distinct vertices. -/
theorem mk_std_ne_mk_diag {ϖ : R} (hϖ : Irreducible ϖ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {![1, 0], ![0, 1]})
    (hL' : L'.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ]}) :
    Vertex.mk L ≠ Vertex.mk L' := by
  rw [span_pair_eq_stdLattice] at hL
  rw [span_pair_eq_diagLattice_zero_one] at hL'
  rw [Ne, Vertex.mk_eq_mk_iff, hL, hL', ← diagLattice_zero_zero ϖ,
    exists_smul_diagLattice_eq_iff hϖ]
  omega

/-- The classes of the lattices `R ϖ^a f₁ + R ϖ^b f₂`, for a basis `f₁`, `f₂` of the plane,
are told apart by the integer `b - a`. -/
theorem apartment_mk_eq_iff {ϖ : R} (hϖ : Irreducible ϖ) (f₁ f₂ : Fin 2 → K)
    (hf : LinearIndependent K ![f₁, f₂]) (a b a' b' : ℤ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂})
    (hL' : L'.1 = Submodule.span R {algebraMap R K ϖ ^ a' • f₁, algebraMap R K ϖ ^ b' • f₂}) :
    Vertex.mk L = Vertex.mk L' ↔ b - a = b' - a' := by
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  rw [span_pair_smul_eq_mapMat, ← hg] at hL hL'
  rw [Vertex.mk_eq_mk_iff, hL, hL', exists_smul_mapMat_diagLattice_eq_iff hϖ]

/-- There are infinitely many vertices. -/
theorem infinite_vertex : Infinite (Vertex R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  refine Infinite.of_injective
    (fun n : ℤ => Vertex.mk (⟨diagLattice ϖ 0 n, isLattice_diagLattice hϖ' 0 n⟩ : Lattice R K))
    fun n m h => ?_
  have h' := (exists_smul_diagLattice_eq_iff (K := K) hϖ (a := 0) (b := n) (a' := 0)
    (b' := m)).1 (Vertex.mk_eq_mk_iff.1 h)
  omega

/-! ### Adjacency -/

/-- Adjacency of the classes of two lattices `L`, `L'`, in terms of a uniformiser `ϖ`: some
multiple of `L` lies strictly between `ϖ L'` and `L'`. -/
theorem adj_mk_iff {ϖ : R} (hϖ : Irreducible ϖ) (L L' : Lattice R K) :
    (tree R K).Adj (Vertex.mk L) (Vertex.mk L') ↔
      ∃ a : K, a ≠ 0 ∧ algebraMap R K ϖ • L'.1 < a • L.1 ∧ a • L.1 < L'.1 :=
  tree_adj_mk_iff hϖ

/-- Two vertices are adjacent exactly when they have representatives `L`, `L'` with
`ϖ L' < L < L'`, for a uniformiser `ϖ`: such vertices are distinct, and the relation is
symmetric. -/
theorem adj_iff_exists_between {ϖ : R} (hϖ : Irreducible ϖ) (x y : Vertex R K) :
    (tree R K).Adj x y ↔ ∃ L L' : Lattice R K, Vertex.mk L = x ∧ Vertex.mk L' = y ∧
      algebraMap R K ϖ • L'.1 < L.1 ∧ L.1 < L'.1 := by
  constructor
  · intro h
    obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
    obtain ⟨L', rfl⟩ := Vertex.exists_mk_eq y
    obtain ⟨c, hc, h1, h2⟩ := (tree_adj_mk_iff hϖ).1 h
    exact ⟨Units.mk0 c hc • L, L', Vertex.mk_smul _ _, rfl, h1, h2⟩
  · rintro ⟨L, L', rfl, rfl, h1, h2⟩
    exact tree_adj_mk_of_lt hϖ h1 h2

/-- Two vertices are adjacent exactly when they have representatives `L`, `L'` such that `L`
is a maximal proper submodule of `L'`. -/
theorem adj_iff_exists_covBy (x y : Vertex R K) :
    (tree R K).Adj x y ↔
      ∃ L L' : Lattice R K, Vertex.mk L = x ∧ Vertex.mk L' = y ∧ L.1 ⋖ L'.1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [adj_iff_exists_between hϖ]
  constructor
  · rintro ⟨L, L', hx, hy, h1, h2⟩
    exact ⟨L, L', hx, hy, covBy_of_smul_lt_of_lt hϖ L'.2 h1 h2⟩
  · rintro ⟨L, L', hx, hy, h⟩
    exact ⟨L, L', hx, hy, smul_lt_of_covBy hϖ L'.2 h, h.lt⟩

/-- For a neighbour `x` of the class of a lattice `L'`, exactly one lattice `L` represents `x`
and satisfies `ϖ L' < L < L'`. -/
theorem existsUnique_rep_of_adj {ϖ : R} (hϖ : Irreducible ϖ) (x : Vertex R K) (L' : Lattice R K)
    (h : (tree R K).Adj x (Vertex.mk L')) :
    ∃! L : Lattice R K, Vertex.mk L = x ∧ algebraMap R K ϖ • L'.1 < L.1 ∧ L.1 < L'.1 := by
  obtain ⟨L₀, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨c, hc, h1, h2⟩ := (tree_adj_mk_iff hϖ).1 h
  refine ⟨Units.mk0 c hc • L₀, ⟨Vertex.mk_smul _ _, h1, h2⟩, ?_⟩
  rintro N ⟨hN, hN1, hN2⟩
  rw [← Vertex.mk_smul (Units.mk0 c hc) L₀] at hN
  obtain ⟨d, hd, hNd⟩ := Vertex.mk_eq_mk_iff.1 hN
  refine Subtype.ext ?_
  rw [hNd]
  refine smul_eq_of_between hϖ (Units.mk0 c hc • L₀).2 hd h1 h2 ?_ ?_
  · rw [← hNd]
    exact hN1
  · rw [← hNd]
    exact hN2

/-- The class of `R e₁ + R ϖ e₂` is adjacent to the standard vertex. -/
theorem adj_diag_std {ϖ : R} (hϖ : Irreducible ϖ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {![1, 0], ![0, 1]})
    (hL' : L'.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ]}) :
    (tree R K).Adj (Vertex.mk L') (Vertex.mk L) := by
  rw [span_pair_eq_stdLattice] at hL
  rw [span_pair_eq_diagLattice_zero_one] at hL'
  rw [tree_adj_mk_iff hϖ, hL, hL', ← diagLattice_zero_zero ϖ,
    exists_smul_diagLattice_between_iff hϖ]
  omega

/-- The class of `R e₁ + R ϖ² e₂` is not adjacent to the standard vertex. -/
theorem not_adj_std_diag_two {ϖ : R} (hϖ : Irreducible ϖ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {![1, 0], ![0, 1]})
    (hL' : L'.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ ^ 2]}) :
    ¬(tree R K).Adj (Vertex.mk L) (Vertex.mk L') := by
  rw [span_pair_eq_stdLattice] at hL
  rw [span_pair_eq_diagLattice_zero_two] at hL'
  rw [tree_adj_mk_iff hϖ, hL, hL', ← diagLattice_zero_zero ϖ,
    exists_smul_diagLattice_between_iff hϖ]
  omega

/-- The classes of the lattices `R ϖ^a f₁ + R ϖ^b f₂`, for a basis `f₁`, `f₂` of the plane,
form a line in the tree: two of them are adjacent exactly when their integers `b - a` differ
by one. -/
theorem apartment_adj_iff {ϖ : R} (hϖ : Irreducible ϖ) (f₁ f₂ : Fin 2 → K)
    (hf : LinearIndependent K ![f₁, f₂]) (a b a' b' : ℤ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂})
    (hL' : L'.1 = Submodule.span R {algebraMap R K ϖ ^ a' • f₁, algebraMap R K ϖ ^ b' • f₂}) :
    (tree R K).Adj (Vertex.mk L) (Vertex.mk L') ↔
      (b - a) - (b' - a') = 1 ∨ (b - a) - (b' - a') = -1 := by
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  rw [span_pair_smul_eq_mapMat, ← hg] at hL hL'
  rw [tree_adj_mk_iff hϖ, hL, hL', exists_smul_mapMat_diagLattice_between_iff hϖ]

/-- The graph is connected. -/
theorem connected : (tree R K).Connected :=
  tree_connected

/-- The graph has no circuits. -/
theorem isAcyclic : (tree R K).IsAcyclic :=
  tree_isAcyclic

/-- The graph is a tree. -/
theorem isTree : (tree R K).IsTree :=
  tree_isTree

/-- Every vertex has at least three neighbours. -/
theorem exists_three_adj (x : Vertex R K) :
    ∃ y₁ y₂ y₃ : Vertex R K, (tree R K).Adj y₁ x ∧ (tree R K).Adj y₂ x ∧ (tree R K).Adj y₃ x ∧
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ :=
  BruhatTitsB.exists_three_adj x

/-- Any two vertices lie in a common apartment: they are the classes of the lattices
`R f₁ + R f₂` and `R f₁ + R ϖ^n f₂`, for some basis `f₁`, `f₂` of the plane and some natural
number `n`. -/
theorem exists_apartment {ϖ : R} (hϖ : Irreducible ϖ) (x y : Vertex R K) :
    ∃ (f₁ f₂ : Fin 2 → K) (n : ℕ) (L L' : Lattice R K), LinearIndependent K ![f₁, f₂] ∧
      Vertex.mk L = x ∧ Vertex.mk L' = y ∧ L.1 = Submodule.span R {f₁, f₂} ∧
      L'.1 = Submodule.span R {f₁, algebraMap R K ϖ ^ n • f₂} :=
  BruhatTitsB.exists_apartment hϖ x y

/-- Distances in an apartment: the classes of the lattices `R ϖ^a f₁ + R ϖ^b f₂`, for a basis
`f₁`, `f₂` of the plane, lie on a line at the places `b - a`; the distance between two of them
is the absolute value of the difference of their places. -/
theorem apartment_dist {ϖ : R} (hϖ : Irreducible ϖ) (f₁ f₂ : Fin 2 → K)
    (hf : LinearIndependent K ![f₁, f₂]) (a b a' b' : ℤ) (L L' : Lattice R K)
    (hL : L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂})
    (hL' : L'.1 = Submodule.span R {algebraMap R K ϖ ^ a' • f₁, algebraMap R K ϖ ^ b' • f₂}) :
    (tree R K).dist (Vertex.mk L) (Vertex.mk L') = ((b - a) - (b' - a')).natAbs := by
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  rw [span_pair_smul_eq_mapMat, ← hg] at hL hL'
  exact tree_dist_mk_mapMat_diagLattice hϖ g L L' hL hL'

/-! ### The action of `SL₂(K)` -/

/-- A matrix `g` of determinant one sends the class of the lattice with basis `f₁`, `f₂` to
the class of the lattice spanned by `g f₁`, `g f₂`. -/
theorem smul_mk_span (g : Matrix.SpecialLinearGroup (Fin 2) K) (f₁ f₂ : Fin 2 → K)
    (L L' : Lattice R K) (hL : L.1 = Submodule.span R {f₁, f₂})
    (hL' : L'.1 = Submodule.span R
      {(g : Matrix (Fin 2) (Fin 2) K).mulVec f₁, (g : Matrix (Fin 2) (Fin 2) K).mulVec f₂}) :
    g • Vertex.mk L = Vertex.mk L' := by
  rw [Vertex.smul_mk]
  congr 1
  refine Subtype.ext ?_
  rw [Lattice.val_smul_gl, hL, hL', mapMat_span, Set.image_pair]
  rfl

/-- The action of `SL₂(K)` preserves adjacency. -/
theorem smul_adj_smul_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) (x y : Vertex R K) :
    (tree R K).Adj (g • x) (g • y) ↔ (tree R K).Adj x y :=
  smul_adj_iff g

/-- A matrix of determinant one moves no vertex to a neighbour. -/
theorem not_adj_smul_self (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : Vertex R K) :
    ¬(tree R K).Adj (g • x) x :=
  not_adj_smul g x

/-- A matrix of determinant one that maps an edge to itself fixes both of its ends: the
action has no inversions. -/
theorem smul_eq_of_edge_eq (g : Matrix.SpecialLinearGroup (Fin 2) K) (x y : Vertex R K)
    (h : (tree R K).Adj x y) (hg : s(g • x, g • y) = s(x, y)) : g • x = x ∧ g • y = y := by
  rcases Sym2.eq_iff.1 hg with h' | ⟨h1, -⟩
  · exact h'
  · rw [← h1] at h
    exact absurd h.symm (not_adj_smul g x)

/-- The stabiliser of the standard vertex in `SL₂(K)` is `SL₂(R)`: a matrix of determinant one
fixes it exactly when its entries lie in `R`. -/
theorem smul_mk_std_eq_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) (L : Lattice R K)
    (hL : L.1 = Submodule.span R {![1, 0], ![0, 1]}) :
    g • Vertex.mk L = Vertex.mk L ↔
      ∀ i j, (g : Matrix (Fin 2) (Fin 2) K) i j ∈ Set.range (algebraMap R K) := by
  rw [span_pair_eq_stdLattice] at hL
  rw [Vertex.smul_mk_eq_mk_iff, hL, mapMat_stdLattice_eq_iff]

/-- The stabiliser of the class of `R e₁ + R ϖ e₂` in `SL₂(K)`: a matrix of determinant one
with rows `(a, b)` and `(c, d)` fixes this vertex exactly when `a`, `ϖ b`, `ϖ⁻¹ c` and `d`
lie in `R`. -/
theorem smul_mk_diag_eq_iff {ϖ : R} (hϖ : Irreducible ϖ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (L : Lattice R K)
    (hL : L.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ]}) :
    g • Vertex.mk L = Vertex.mk L ↔
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ Set.range (algebraMap R K) ∧
        algebraMap R K ϖ * (g : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ Set.range (algebraMap R K) ∧
        (algebraMap R K ϖ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) 1 0 ∈ Set.range (algebraMap R K) ∧
        (g : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ Set.range (algebraMap R K) := by
  rw [span_pair_eq_diagLattice_zero_one] at hL
  rw [Vertex.smul_mk_eq_mk_iff, hL,
    mapMat_diagLattice_zero_one_eq_iff (algebraMap_irreducible_ne_zero hϖ)]

/-- The matrix with rows `(1, ϖ⁻¹)` and `(0, 1)` fixes the class of `R e₁ + R ϖ e₂`, which it
maps onto itself, and moves the standard vertex; its transpose, with rows `(1, 0)` and
`(ϖ⁻¹, 1)`, moves both. -/
theorem smul_mk_diag_unipotent {ϖ : R} (hϖ : Irreducible ϖ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, (algebraMap R K ϖ)⁻¹; 0, 1])
    (L L' : Lattice R K) (hL : L.1 = Submodule.span R {![1, 0], ![0, 1]})
    (hL' : L'.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ]}) :
    g • Vertex.mk L' = Vertex.mk L' ∧ g • Vertex.mk L ≠ Vertex.mk L ∧
      g.transpose • Vertex.mk L' ≠ Vertex.mk L' ∧ g.transpose • Vertex.mk L ≠ Vertex.mk L := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have h1 : (algebraMap R K ϖ)⁻¹ ∉ Set.range (algebraMap R K) := by
    rw [← zpow_neg_one, zpow_mem_range_iff hϖ]
    omega
  have h2 : (algebraMap R K ϖ)⁻¹ * (algebraMap R K ϖ)⁻¹ ∉ Set.range (algebraMap R K) := by
    rw [← zpow_neg_one, ← zpow_add₀ hϖ', zpow_mem_range_iff hϖ]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_mk_diag_eq_iff hϖ g L' hL', hg]
    exact ⟨⟨1, by simp⟩, ⟨1, by simp [hϖ']⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · rw [Ne, smul_mk_std_eq_iff g L hL, hg]
    intro h
    exact h1 (by simpa using h 0 1)
  · rw [Ne, smul_mk_diag_eq_iff hϖ g.transpose L' hL', Matrix.SpecialLinearGroup.coe_transpose,
      hg]
    intro h
    exact h2 (by simpa using h.2.2.1)
  · rw [Ne, smul_mk_std_eq_iff g.transpose L hL, Matrix.SpecialLinearGroup.coe_transpose, hg]
    intro h
    exact h1 (by simpa using h 1 0)

/-- A matrix of determinant one fixes some vertex exactly when its trace lies in `R`. -/
theorem exists_smul_eq_iff_trace (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (∃ x : Vertex R K, g • x = x) ↔
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K) :=
  Vertex.exists_smul_eq_iff g

/-- The diagonal matrix with entries `ϖ` and `ϖ⁻¹` fixes no vertex. -/
theorem smul_ne_of_diagonal {ϖ : R} (hϖ : Irreducible ϖ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![algebraMap R K ϖ, (algebraMap R K ϖ)⁻¹])
    (x : Vertex R K) : g • x ≠ x := by
  intro h
  have h1 := (Vertex.exists_smul_eq_iff g).1 ⟨x, h⟩
  rw [hg, Matrix.trace_fin_two] at h1
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 : (algebraMap R K ϖ)⁻¹ ∈ Set.range (algebraMap R K) := by
    have := Subring.sub_mem (algebraMap R K).range h1 ⟨ϖ, rfl⟩
    simpa using this
  rw [← zpow_neg_one, zpow_mem_range_iff hϖ] at h2
  omega

/-- The group `GL₂(K)` acts transitively on the vertices. -/
theorem exists_gl_smul_eq (x y : Vertex R K) : ∃ g : GL (Fin 2) K, g • x = y := by
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨L', rfl⟩ := Vertex.exists_mk_eq y
  obtain ⟨a, ha⟩ := exists_mapMat_eq L.2
  obtain ⟨b, hb⟩ := exists_mapMat_eq L'.2
  refine ⟨b * a⁻¹, ?_⟩
  rw [Vertex.smul_mk_gl]
  congr 1
  refine Subtype.ext ?_
  rw [Lattice.val_smul_gl, ← ha, ← hb, Units.val_mul, mapMat_mul, mapMat_inv_mapMat]

/-- Unlike `SL₂(K)`, the group `GL₂(K)` moves vertices to neighbours. -/
theorem exists_gl_adj_smul (y : Vertex R K) : ∃ g : GL (Fin 2) K, (tree R K).Adj (g • y) y := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq y
  obtain ⟨a, ha⟩ := exists_mapMat_eq L.2
  have hdet : (Matrix.diagonal ![algebraMap R K ϖ ^ (0 : ℤ), algebraMap R K ϖ ^ (1 : ℤ)]).det ≠
      0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_ne_zero (zpow_ne_zero _ hϖ') (zpow_ne_zero _ hϖ')
  refine ⟨a * Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet * a⁻¹, ?_⟩
  rw [Vertex.smul_mk_gl, tree_adj_mk_iff hϖ]
  have h1 : (((a * Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet * a⁻¹ : GL (Fin 2) K) • L :
      Lattice R K)).1 = mapMat (a : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 1) := by
    rw [Lattice.val_smul_gl, ← ha, Units.val_mul, Units.val_mul, mapMat_mul, mapMat_mul,
      mapMat_inv_mapMat]
    rfl
  have h2 : L.1 = mapMat (a : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 0) := by
    rw [diagLattice_zero_zero, ha]
  rw [h1, h2, exists_smul_mapMat_diagLattice_between_iff hϖ]
  omega

/-- The group `SL₂(K)` acts transitively on the edges: every edge is the image, under a
matrix of determinant one, of the edge between the standard vertex and the class of
`R e₁ + R ϖ e₂`. -/
theorem exists_sl_smul_edge {ϖ : R} (hϖ : Irreducible ϖ) (x y : Vertex R K)
    (h : (tree R K).Adj x y) (L₀ L₁ : Lattice R K)
    (hL₀ : L₀.1 = Submodule.span R {![1, 0], ![0, 1]})
    (hL₁ : L₁.1 = Submodule.span R {![1, 0], ![0, algebraMap R K ϖ]}) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) K,
      (γ • Vertex.mk L₀ = x ∧ γ • Vertex.mk L₁ = y) ∨
        (γ • Vertex.mk L₀ = y ∧ γ • Vertex.mk L₁ = x) := by
  rw [span_pair_eq_stdLattice] at hL₀
  rw [span_pair_eq_diagLattice_zero_one] at hL₁
  exact BruhatTitsB.exists_sl_smul_edge hϖ h L₀ L₁ hL₀ hL₁

/-- Strict transitivity, by a formula: for two bases `f`, `f'` of the plane there is a matrix
of determinant one that sends the class of `R ϖ^a f₁ + R ϖ^b f₂` to the class of
`R ϖ^a f₁' + R ϖ^b f₂'` for all integers `a`, `b`, or to the class of
`R ϖ^b f₁' + R ϖ^(a + 1) f₂'` for all integers `a`, `b`. -/
theorem exists_sl_smul_apartment {ϖ : R} (hϖ : Irreducible ϖ) (f₁ f₂ f₁' f₂' : Fin 2 → K)
    (hf : LinearIndependent K ![f₁, f₂]) (hf' : LinearIndependent K ![f₁', f₂']) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) K,
      (∀ (a b : ℤ) (L L' : Lattice R K),
        L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} →
        L'.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁', algebraMap R K ϖ ^ b • f₂'} →
        γ • Vertex.mk L = Vertex.mk L') ∨
      (∀ (a b : ℤ) (L L' : Lattice R K),
        L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} →
        L'.1 = Submodule.span R
          {algebraMap R K ϖ ^ b • f₁', algebraMap R K ϖ ^ (a + 1) • f₂'} →
        γ • Vertex.mk L = Vertex.mk L') :=
  BruhatTitsB.exists_sl_smul_apartment hϖ hf hf'

/-- Strict transitivity: the matrices of determinant one act transitively on the pairs of an
apartment and an edge in it. For two bases `f`, `f'` of the plane, some matrix of determinant
one maps the edge between the classes of `R f₁ + R f₂` and `R f₁ + R ϖ f₂` onto the edge
between the classes of `R f₁' + R f₂'` and `R f₁' + R ϖ f₂'`, and a vertex is the class of some
`R ϖ^a f₁ + R ϖ^b f₂` exactly when its image is the class of some `R ϖ^a f₁' + R ϖ^b f₂'`. -/
theorem exists_sl_smul_apartment_chamber {ϖ : R} (hϖ : Irreducible ϖ)
    (f₁ f₂ f₁' f₂' : Fin 2 → K) (hf : LinearIndependent K ![f₁, f₂])
    (hf' : LinearIndependent K ![f₁', f₂']) (L₀ L₁ L₀' L₁' : Lattice R K)
    (hL₀ : L₀.1 = Submodule.span R {f₁, f₂})
    (hL₁ : L₁.1 = Submodule.span R {f₁, algebraMap R K ϖ • f₂})
    (hL₀' : L₀'.1 = Submodule.span R {f₁', f₂'})
    (hL₁' : L₁'.1 = Submodule.span R {f₁', algebraMap R K ϖ • f₂'}) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) K,
      ((γ • Vertex.mk L₀ = Vertex.mk L₀' ∧ γ • Vertex.mk L₁ = Vertex.mk L₁') ∨
        (γ • Vertex.mk L₀ = Vertex.mk L₁' ∧ γ • Vertex.mk L₁ = Vertex.mk L₀')) ∧
      ∀ x : Vertex R K,
        (∃ (a b : ℤ) (L : Lattice R K), L.1 = Submodule.span R
          {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} ∧ Vertex.mk L = x) ↔
        ∃ (a b : ℤ) (L : Lattice R K), L.1 = Submodule.span R
          {algebraMap R K ϖ ^ a • f₁', algebraMap R K ϖ ^ b • f₂'} ∧ Vertex.mk L = γ • x :=
  BruhatTitsB.exists_sl_smul_apartment_chamber hϖ hf hf' L₀ L₁ L₀' L₁' hL₀ hL₁ hL₀' hL₁'

/-- The type function: there is a function `τ` from the vertices to `ℤ/2` whose value at the
class of a lattice with basis `f₁`, `f₂` is `m` modulo `2`, when the determinant of `f₁`, `f₂`
is `u ϖ^m` with `u` a unit of `R`. It takes different values at the two ends of every edge; an
invertible matrix `g` shifts it by the valuation of `det g`, and the matrices of determinant
one preserve it. -/
theorem exists_type {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ τ : Vertex R K → ZMod 2,
      (∀ (f₁ f₂ : Fin 2 → K) (L : Lattice R K) (u : Rˣ) (m : ℤ),
          L.1 = Submodule.span R {f₁, f₂} →
          (Matrix.of ![f₁, f₂]).det = algebraMap R K u * algebraMap R K ϖ ^ m →
          τ (Vertex.mk L) = (m : ZMod 2)) ∧
      (∀ x y, (tree R K).Adj x y → τ y = τ x + 1) ∧
      (∀ (g : GL (Fin 2) K) (u : Rˣ) (m : ℤ),
          (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m →
          ∀ x, τ (g • x) = τ x + (m : ZMod 2)) ∧
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) x, τ (g • x) = τ x := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := BruhatTitsB.exists_type (K := K) hϖ
  refine ⟨τ, fun f₁ f₂ L u m hL hdet => ?_, h2, h3, h4⟩
  have hne : (Matrix.of ![f₁, f₂]).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (algebraMap_unit_ne_zero u)
      (zpow_ne_zero _ (algebraMap_irreducible_ne_zero hϖ))
  obtain ⟨g, hg⟩ := exists_gl_eq_of_det_ne_zero hne
  refine h1 g L u m ?_ ?_
  · rw [hL, span_pair_eq_mapMat, hg]
  · rw [hg, Matrix.det_transpose, hdet]

/-- An invertible matrix whose determinant is `u ϖ^m`, with `u` a unit of `R`, moves every
vertex by a distance of the parity of `m`. -/
theorem natCast_dist_smul_gl {ϖ : R} (hϖ : Irreducible ϖ) (g : GL (Fin 2) K) (u : Rˣ) (m : ℤ)
    (hg : (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m)
    (x : Vertex R K) : ((tree R K).dist x (g • x) : ZMod 2) = (m : ZMod 2) :=
  BruhatTitsB.natCast_dist_smul_gl hϖ g u m hg x

/-- A matrix of determinant one moves every vertex by an even distance. -/
theorem even_dist_smul (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : Vertex R K) :
    Even ((tree R K).dist x (g • x)) :=
  BruhatTitsB.even_dist_smul g x

/-! ### The 2-adic tree and the tree of a valuation subring -/

/-- The `ℤ₂`-modules `ℤ₂²`, `ℤ₂ e₁ + 2 ℤ₂ e₂` and `ℤ₂ e₁ + 4 ℤ₂ e₂` are lattices of `ℚ₂²`; in the
tree of `ℚ₂` the class of the second is adjacent to the class of the first, and the class of
the third is not. -/
theorem padic_adj : ∃ L L₁ L₂ : Lattice ℤ_[2] ℚ_[2],
    L.1 = Submodule.span ℤ_[2] {![1, 0], ![0, 1]} ∧
      L₁.1 = Submodule.span ℤ_[2] {![1, 0], ![0, 2]} ∧
      L₂.1 = Submodule.span ℤ_[2] {![1, 0], ![0, 4]} ∧
      (tree ℤ_[2] ℚ_[2]).Adj (Vertex.mk L₁) (Vertex.mk L) ∧
      ¬(tree ℤ_[2] ℚ_[2]).Adj (Vertex.mk L) (Vertex.mk L₂) := by
  have h2 : algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]) = 2 := by
    rw [map_natCast]
    rfl
  have h4 : algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]) ^ 2 = 4 := by
    rw [h2]
    norm_num
  have h0 : algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]) ≠ 0 := by
    rw [h2]
    norm_num
  have hL : (stdLattice ℤ_[2] ℚ_[2]) = Submodule.span ℤ_[2] {![1, 0], ![0, 1]} :=
    span_pair_eq_stdLattice.symm
  have hL₁ : diagLattice ((2 : ℕ) : ℤ_[2]) 0 1 =
      Submodule.span ℤ_[2] {![(1 : ℚ_[2]), 0], ![0, 2]} := by
    rw [← h2]
    exact (span_pair_eq_diagLattice_zero_one _).symm
  have hL₂ : diagLattice ((2 : ℕ) : ℤ_[2]) 0 2 =
      Submodule.span ℤ_[2] {![(1 : ℚ_[2]), 0], ![0, 4]} := by
    rw [← h4]
    exact (span_pair_eq_diagLattice_zero_two _).symm
  refine ⟨⟨stdLattice ℤ_[2] ℚ_[2], isLattice_stdLattice⟩,
    ⟨diagLattice ((2 : ℕ) : ℤ_[2]) 0 1, isLattice_diagLattice h0 0 1⟩,
    ⟨diagLattice ((2 : ℕ) : ℤ_[2]) 0 2, isLattice_diagLattice h0 0 2⟩, hL, hL₁, hL₂,
    adj_diag_std PadicInt.irreducible_p _ _ hL (hL₁.trans (by rw [h2])),
    not_adj_std_diag_two PadicInt.irreducible_p _ _ hL (hL₂.trans (by rw [h4]))⟩

/-- For a valuation subring `O` of a field `F` that is a discrete valuation ring, the graph on
the homothety classes of `O`-lattices of `F²` is a tree. -/
theorem valuationSubring_isTree (F : Type*) [Field F] (O : ValuationSubring F)
    [IsDiscreteValuationRing O] : (tree O F).IsTree :=
  tree_isTree

end BruhatTitsB.TreeSanity
