/-
Lemmas on the vertices of the Bruhat–Tits tree, its adjacency and the actions on it, and the
proof that it is a tree.
-/
import Canon.BruhatTits.Tree
import Canon.Lemmas.BruhatTits.Neighbour
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Vertices and adjacency of the Bruhat–Tits tree

The lemmas of `Canon.Lemmas.BruhatTits.Plane` and the files after it are about submodules of
the plane. Here they are brought to the vertices of `BruhatTitsB.tree R K`: equality of classes,
adjacency in terms of a uniformiser, the actions of `GL₂(K)` and `SL₂(K)`, the criterion for
an element of `SL₂(K)` to fix a vertex, the type function, apartments, and the transitivity of
`SL₂(K)` on the edges.

## The Bruhat–Tits tree is a tree

The graph `BruhatTitsB.tree R K` is connected and has no circuits (Serre, *Trees*, II.1.1,
Theorem 1).

* Connectedness: for lattices `L' ≤ L` with `ϖ^n L ≤ L'`, the lattice `L' + ϖ L` is `L`, or a
  neighbour of `L`, or `ϖ L`; induction on `n` joins the class of `L` to that of `L'`.
* No circuits: every edge is a bridge. For an edge between the classes of `L` and of `L'` with
  `ϖ L < L' < L`, the classes of the lattices `M ≤ L` with `M + ϖ L = L'` form a set of
  vertices that contains the class of `L'`, not that of `L`, and is closed under passing to
  neighbours along every other edge.
* Distances: in the apartment of a basis `f₁`, `f₂` the classes of `R ϖ^a f₁ + R ϖ^b f₂` lie on
  a line, at the places `b - a`; an invertible matrix moves every vertex by a distance of the
  parity of the valuation of its determinant.
-/

open scoped Pointwise

namespace BruhatTitsB

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace Lattice

/-- The submodule of a multiple `x L` of a lattice. -/
theorem val_smul (x : Kˣ) (L : Lattice R K) : (x • L).1 = (x : K) • L.1 :=
  rfl

/-- The submodule of the image `g L` of a lattice under an invertible matrix. -/
theorem val_smul_gl (g : GL (Fin 2) K) (L : Lattice R K) :
    (g • L).1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) L.1 :=
  rfl

end Lattice

namespace Vertex

/-- Two lattices have the same class exactly when one is a multiple of the other by a non-zero
scalar of `K`. -/
theorem mk_eq_mk_iff {L L' : Lattice R K} :
    mk L = mk L' ↔ ∃ c : K, c ≠ 0 ∧ L.1 = c • L'.1 := by
  refine (Quotient.eq'' (s₁ := MulAction.orbitRel Kˣ (Lattice R K))).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.ne_zero, (congrArg Subtype.val hx).symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, Subtype.ext h.symm⟩

/-- Every vertex is the class of a lattice. -/
theorem exists_mk_eq (x : Vertex R K) : ∃ L : Lattice R K, mk L = x :=
  Quotient.exists_rep x

/-- The class of a multiple of a lattice is the class of the lattice. -/
theorem mk_smul (x : Kˣ) (L : Lattice R K) : mk (x • L) = mk L :=
  mk_eq_mk_iff.2 ⟨x, x.ne_zero, rfl⟩

/-- An invertible matrix sends the class of `L` to the class of `g L`. -/
theorem smul_mk_gl (g : GL (Fin 2) K) (L : Lattice R K) : g • mk L = mk (g • L) :=
  rfl

/-- A matrix of determinant one sends the class of `L` to the class of `g L`. -/
theorem smul_mk (g : Matrix.SpecialLinearGroup (Fin 2) K) (L : Lattice R K) :
    g • mk L = mk (Matrix.SpecialLinearGroup.toGL g • L) :=
  rfl

/-- A matrix `g` of determinant one fixes the class of a lattice `L` exactly when
`g L = L`. -/
theorem smul_mk_eq_mk_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) (L : Lattice R K) :
    g • mk L = mk L ↔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L.1 = L.1 := by
  rw [smul_mk, mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact mapMat_eq_of_mapMat_eq_smul L.2 g hc h
  · intro h
    exact ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩

/-- The trace criterion: a matrix of determinant one fixes a vertex of the tree exactly when
its trace lies in the image of `R`. -/
theorem exists_smul_eq_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (∃ x : Vertex R K, g • x = x) ↔
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K) := by
  rw [← exists_isLattice_mapMat_eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨L, rfl⟩ := exists_mk_eq x
    exact ⟨L.1, L.2, (smul_mk_eq_mk_iff g L).1 hx⟩
  · rintro ⟨L, hL, h⟩
    exact ⟨mk ⟨L, hL⟩, (smul_mk_eq_mk_iff g ⟨L, hL⟩).2 h⟩

end Vertex

/-- Adjacency in the tree, for the classes of two lattices `L` and `L'`, in terms of a
uniformiser `ϖ`: some multiple `c L` lies strictly between `ϖ L'` and `L'`. -/
theorem tree_adj_mk_iff {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Lattice R K} :
    (tree R K).Adj (Vertex.mk L) (Vertex.mk L') ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap R K ϖ • L'.1 < c • L.1 ∧ c • L.1 < L'.1 := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  rw [tree, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨M, M', hM, hM', h1, h2⟩ | ⟨M, M', hM, hM', h1, h2⟩⟩
    · obtain ⟨a, ha, hMa⟩ := Vertex.mk_eq_mk_iff.1 hM
      obtain ⟨b, hb, hMb⟩ := Vertex.mk_eq_mk_iff.1 hM'
      rw [maximalIdeal_smul_eq hϖ, hMa, hMb] at h1
      rw [hMa, hMb] at h2
      refine ⟨b⁻¹ * a, mul_ne_zero (inv_ne_zero hb) ha, ?_, ?_⟩
      · rw [← smul_smul, lt_smul_iff₀ (inv_ne_zero hb), inv_inv, smul_comm]
        exact h1
      · rw [← smul_smul, smul_lt_iff₀ (inv_ne_zero hb), inv_inv]
        exact h2
    · obtain ⟨a, ha, hMa⟩ := Vertex.mk_eq_mk_iff.1 hM
      obtain ⟨b, hb, hMb⟩ := Vertex.mk_eq_mk_iff.1 hM'
      rw [maximalIdeal_smul_eq hϖ, hMa, hMb] at h1
      rw [hMa, hMb] at h2
      refine ⟨algebraMap R K ϖ * a⁻¹ * b,
        mul_ne_zero (mul_ne_zero hϖ' (inv_ne_zero ha)) hb, ?_, ?_⟩
      · rw [mul_assoc, ← smul_smul, smul_lt_smul_iff₀ hϖ', ← smul_smul,
          lt_smul_iff₀ (inv_ne_zero ha), inv_inv]
        exact h2
      · rw [mul_assoc, ← smul_smul, ← smul_smul, smul_comm, smul_lt_iff₀ (inv_ne_zero ha),
          inv_inv]
        exact h1
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨?_, Or.inl ⟨Units.mk0 c hc • L, L', Vertex.mk_smul _ _, rfl, ?_, h2⟩⟩
    · intro h
      obtain ⟨d, hd, hLd⟩ := Vertex.mk_eq_mk_iff.1 h
      rw [hLd, smul_smul] at h1 h2
      exact not_smul_lt_and_smul_lt hϖ L'.2 (mul_ne_zero hc hd) ⟨h1, h2⟩
    · rw [maximalIdeal_smul_eq hϖ]
      exact h1

/-- Two lattices `L`, `L'` with `ϖ L' < L < L'` give adjacent vertices of the tree. -/
theorem tree_adj_mk_of_lt {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Lattice R K}
    (h1 : algebraMap R K ϖ • L'.1 < L.1) (h2 : L.1 < L'.1) :
    (tree R K).Adj (Vertex.mk L) (Vertex.mk L') :=
  (tree_adj_mk_iff hϖ).2 ⟨1, one_ne_zero, by rwa [one_smul], by rwa [one_smul]⟩

/-- The action of `GL₂(K)` preserves adjacency in the tree. -/
theorem smul_gl_adj_iff (g : GL (Fin 2) K) {x y : Vertex R K} :
    (tree R K).Adj (g • x) (g • y) ↔ (tree R K).Adj x y := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨L', rfl⟩ := Vertex.exists_mk_eq y
  rw [Vertex.smul_mk_gl, Vertex.smul_mk_gl, tree_adj_mk_iff hϖ, tree_adj_mk_iff hϖ]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [Lattice.val_smul_gl, Lattice.val_smul_gl, ← mapMat_smul, ← mapMat_smul,
    mapMat_lt_mapMat_iff, mapMat_lt_mapMat_iff]

/-- The action of `SL₂(K)` preserves adjacency in the tree. -/
theorem smul_adj_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) {x y : Vertex R K} :
    (tree R K).Adj (g • x) (g • y) ↔ (tree R K).Adj x y :=
  smul_gl_adj_iff (Matrix.SpecialLinearGroup.toGL g)

/-- A matrix of determinant one does not move a vertex of the tree to an adjacent vertex. -/
theorem not_adj_smul (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : Vertex R K) :
    ¬(tree R K).Adj (g • x) x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  rw [Vertex.smul_mk, tree_adj_mk_iff hϖ]
  rintro ⟨c, hc, h1, h2⟩
  exact not_smul_mapMat_lt_and_lt hϖ L.2 g hc ⟨h1, h2⟩

/-- The type function of the Bruhat–Tits tree: the parity of the valuation of `det g` depends
only on the homothety class of the lattice `g R²`. It takes different values at the two ends of
every edge, an invertible matrix `g` shifts it by the valuation of `det g`, and the matrices of
determinant one preserve it. -/
theorem exists_type {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ τ : Vertex R K → ZMod 2,
      (∀ (g : GL (Fin 2) K) (L : Lattice R K) (u : Rˣ) (m : ℤ),
          L.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) →
          (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m →
          τ (Vertex.mk L) = (m : ZMod 2)) ∧
      (∀ x y, (tree R K).Adj x y → τ y = τ x + 1) ∧
      (∀ (g : GL (Fin 2) K) (u : Rˣ) (m : ℤ),
          (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m →
          ∀ x, τ (g • x) = τ x + (m : ZMod 2)) ∧
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) x, τ (g • x) = τ x := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have key : ∀ x : Vertex R K, ∃ (L : Lattice R K) (g : GL (Fin 2) K) (u : Rˣ) (m : ℤ),
      Vertex.mk L = x ∧ L.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) ∧
      (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m := by
    intro x
    obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
    obtain ⟨g, hg⟩ := exists_mapMat_eq L.2
    have hdet : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    obtain ⟨u, m, hm⟩ := exists_unit_mul_zpow_eq (K := K) hϖ hdet
    exact ⟨L, g, u, m, rfl, hg.symm, hm⟩
  choose Lx gx ux mx h1 h2 h3 using key
  have h2z : (2 : ZMod 2) = 0 := rfl
  have formula : ∀ (g : GL (Fin 2) K) (L : Lattice R K) (u : Rˣ) (m : ℤ),
      L.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) →
      (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m →
      (mx (Vertex.mk L) : ZMod 2) = (m : ZMod 2) := by
    intro g L u m hL hg
    obtain ⟨c, hc, hcL⟩ := Vertex.mk_eq_mk_iff.1 (h1 (Vertex.mk L))
    rw [h2, hL] at hcL
    obtain ⟨k, hk⟩ := exists_det_exponent_of_smul_eq hϖ _ _ hc hcL (h3 _) hg
    rw [hk]
    push_cast
    rw [h2z, zero_mul, add_zero]
  refine ⟨fun x => (mx x : ZMod 2), formula, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [← h1 x, ← h1 y, tree_adj_mk_iff hϖ] at hxy
    obtain ⟨c, hc, hlt1, hlt2⟩ := hxy
    rw [h2 x, h2 y] at hlt1 hlt2
    obtain ⟨k, hk⟩ := exists_det_exponent_of_between hϖ _ _ hc hlt1 hlt2 (h3 x) (h3 y)
    have hk' := congrArg (Int.cast : ℤ → ZMod 2) hk
    push_cast at hk'
    show (mx y : ZMod 2) = (mx x : ZMod 2) + 1
    linear_combination (-1 : ZMod 2) * hk' + ((k : ZMod 2) - 1) * h2z
  · intro g u m hg x
    have hx : g • x = Vertex.mk (g • Lx x) := by
      rw [← Vertex.smul_mk_gl, h1]
    show (mx (g • x) : ZMod 2) = (mx x : ZMod 2) + (m : ZMod 2)
    rw [hx, formula (g * gx x) (g • Lx x) (u * ux x) (m + mx x)
      (by rw [Lattice.val_smul_gl, h2 x, Units.val_mul, mapMat_mul])
      (by
        rw [Units.val_mul, Matrix.det_mul, hg, h3 x, Units.val_mul, map_mul, zpow_add₀ hϖ']
        ring)]
    push_cast
    ring
  · intro g x
    have hg : ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).det =
        algebraMap R K ((1 : Rˣ) : R) * algebraMap R K ϖ ^ (0 : ℤ) := by
      rw [Units.val_one, map_one, zpow_zero, mul_one]
      exact g.2
    have hx : g • x = Vertex.mk (Matrix.SpecialLinearGroup.toGL g • Lx x) := by
      rw [← Vertex.smul_mk, h1]
    show (mx (g • x) : ZMod 2) = (mx x : ZMod 2)
    rw [hx, formula (Matrix.SpecialLinearGroup.toGL g * gx x)
      (Matrix.SpecialLinearGroup.toGL g • Lx x) (1 * ux x) (0 + mx x)
      (by rw [Lattice.val_smul_gl, h2 x, Units.val_mul, mapMat_mul])
      (by
        rw [Units.val_mul, Matrix.det_mul, hg, h3 x, Units.val_mul, map_mul, zpow_add₀ hϖ']
        ring)]
    push_cast
    ring

/-- Every vertex of the Bruhat–Tits tree has at least three neighbours. -/
theorem exists_three_adj (x : Vertex R K) :
    ∃ y₁ y₂ y₃ : Vertex R K, (tree R K).Adj y₁ x ∧ (tree R K).Adj y₂ x ∧ (tree R K).Adj y₃ x ∧
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨N₁, N₂, N₃, ⟨hN₁, h1, h1'⟩, ⟨hN₂, h2, h2'⟩, ⟨hN₃, h3, h3'⟩, h12, h13, h23⟩ :=
    exists_three_between (K := K) hϖ L.2
  have key : ∀ {N N' : Submodule R (Fin 2 → K)} (hN : N.IsLattice K) (hN' : N'.IsLattice K),
      algebraMap R K ϖ • L.1 < N → N < L.1 → algebraMap R K ϖ • L.1 < N' → N' < L.1 →
      N ≠ N' → Vertex.mk (⟨N, hN⟩ : Lattice R K) ≠ Vertex.mk ⟨N', hN'⟩ := by
    intro N N' hN hN' hlt hlt' hlt2 hlt2' hne h
    obtain ⟨c, hc, hcN⟩ := Vertex.mk_eq_mk_iff.1 h
    change N = c • N' at hcN
    exact hne (hcN.trans (smul_eq_of_between hϖ hN' hc hlt2 hlt2' (hcN ▸ hlt) (hcN ▸ hlt')))
  exact ⟨Vertex.mk ⟨N₁, hN₁⟩, Vertex.mk ⟨N₂, hN₂⟩, Vertex.mk ⟨N₃, hN₃⟩,
    tree_adj_mk_of_lt hϖ h1 h1', tree_adj_mk_of_lt hϖ h2 h2', tree_adj_mk_of_lt hϖ h3 h3',
    key hN₁ hN₂ h1 h1' h2 h2' h12, key hN₁ hN₃ h1 h1' h3 h3' h13,
    key hN₂ hN₃ h2 h2' h3 h3' h23⟩

/-- Any two vertices of the Bruhat–Tits tree lie in a common apartment: they are the classes
of the lattices `R f₁ + R f₂` and `R f₁ + R ϖ^n f₂`, for some basis `f₁`, `f₂` of the plane
and some natural number `n`. -/
theorem exists_apartment {ϖ : R} (hϖ : Irreducible ϖ) (x y : Vertex R K) :
    ∃ (f₁ f₂ : Fin 2 → K) (n : ℕ) (L L' : Lattice R K), LinearIndependent K ![f₁, f₂] ∧
      Vertex.mk L = x ∧ Vertex.mk L' = y ∧ L.1 = Submodule.span R {f₁, f₂} ∧
      L'.1 = Submodule.span R {f₁, algebraMap R K ϖ ^ n • f₂} := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨M, rfl⟩ := Vertex.exists_mk_eq y
  obtain ⟨v, w, k, j, hind, hL, hM⟩ := exists_span_pair_of_isLattice hϖ L.2 M.2
  exact ⟨v, w, j, L, Units.mk0 _ (zpow_ne_zero k hϖ') • M, hind, rfl, Vertex.mk_smul _ _, hL, hM⟩

/-- The group `SL₂(K)` acts transitively on the edges of the Bruhat–Tits tree: every edge is
the image of the edge between the classes of `R²` and `R e₁ + R ϖ e₂` under a matrix of
determinant one. -/
theorem exists_sl_smul_edge {ϖ : R} (hϖ : Irreducible ϖ) {x y : Vertex R K}
    (h : (tree R K).Adj x y) (L₀ L₁ : Lattice R K) (hL₀ : L₀.1 = stdLattice R K)
    (hL₁ : L₁.1 = diagLattice ϖ 0 1) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) K,
      (γ • Vertex.mk L₀ = x ∧ γ • Vertex.mk L₁ = y) ∨
        (γ • Vertex.mk L₀ = y ∧ γ • Vertex.mk L₁ = x) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨f₁, f₂, n, L, L', hind, rfl, rfl, hL, hL'⟩ := exists_apartment hϖ x y
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hind
  have hL2 : L.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 0) := by
    rw [hL, span_pair_eq_mapMat, ← hg, diagLattice_zero_zero]
  have hL'2 : L'.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 n) := by
    have := span_pair_smul_eq_mapMat (K := K) ϖ 0 n f₁ f₂
    rw [zpow_zero, one_smul, zpow_natCast] at this
    rw [hL', this, hg]
  have hn : n = 1 := by
    rw [tree_adj_mk_iff hϖ, hL2, hL'2, exists_smul_mapMat_diagLattice_between_iff hϖ] at h
    omega
  subst hn
  rw [← diagLattice_zero_zero ϖ] at hL₀
  have key : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) K) (N N' : Lattice R K) (c : K),
      c ≠ 0 → mapMat (γ : Matrix (Fin 2) (Fin 2) K) N.1 = c • N'.1 →
      γ • Vertex.mk N = Vertex.mk N' := by
    intro γ N N' c hc hγ
    rw [Vertex.smul_mk, Vertex.mk_eq_mk_iff]
    exact ⟨c, hc, hγ⟩
  obtain ⟨γ, k, h | h⟩ := exists_sl_mapMat_apartment hϖ 1 g
  · simp only [Units.val_one, mapMat_one] at h
    refine ⟨γ, Or.inl ⟨key γ L₀ L _ (zpow_ne_zero k hϖ') ?_,
      key γ L₁ L' _ (zpow_ne_zero k hϖ') ?_⟩⟩
    · rw [hL₀, hL2, h]
    · rw [hL₁, hL'2, h]
      rfl
  · simp only [Units.val_one, mapMat_one] at h
    refine ⟨γ, Or.inr ⟨key γ L₀ L' _ (zpow_ne_zero k hϖ') ?_,
      key γ L₁ L _ (mul_ne_zero (zpow_ne_zero k hϖ') (zpow_ne_zero 1 hϖ')) ?_⟩⟩
    · rw [hL₀, hL'2, h]
      rfl
    · rw [hL₁, hL2, h, ← smul_smul, ← mapMat_smul _ (algebraMap R K ϖ ^ (1 : ℤ)),
        zpow_smul_diagLattice hϖ']
      rfl

/-- For a basis `f₁`, `f₂` of the plane and integers `a`, `b`, the module
`R ϖ^a f₁ + R ϖ^b f₂` is a lattice. -/
theorem exists_lattice_span_pair {ϖ : R} (hϖ : Irreducible ϖ) {f₁ f₂ : Fin 2 → K}
    (hf : LinearIndependent K ![f₁, f₂]) (a b : ℤ) :
    ∃ L : Lattice R K,
      L.1 = Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} := by
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  refine ⟨⟨mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b),
    isLattice_mapMat g (isLattice_diagLattice (algebraMap_irreducible_ne_zero hϖ) a b)⟩, ?_⟩
  rw [span_pair_smul_eq_mapMat, ← hg]

/-- Strict transitivity of `SL₂(K)` on the Bruhat–Tits tree: for two bases `f`, `f'` of the
plane there is a matrix `γ` of determinant one that sends the class of `R ϖ^a f₁ + R ϖ^b f₂` to
the class of `R ϖ^a f₁' + R ϖ^b f₂'` for all integers `a`, `b`, or to the class of
`R ϖ^b f₁' + R ϖ^(a + 1) f₂'` for all integers `a`, `b`. -/
theorem exists_sl_smul_apartment {ϖ : R} (hϖ : Irreducible ϖ) {f₁ f₂ f₁' f₂' : Fin 2 → K}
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
        γ • Vertex.mk L = Vertex.mk L') := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  obtain ⟨g', hg'⟩ := exists_gl_eq_of_linearIndependent hf'
  obtain ⟨γ, k, h | h⟩ := exists_sl_mapMat_apartment hϖ g g'
  · refine ⟨γ, Or.inl fun a b L L' hL hL' => ?_⟩
    rw [Vertex.smul_mk, Vertex.mk_eq_mk_iff]
    refine ⟨algebraMap R K ϖ ^ k, zpow_ne_zero _ hϖ', ?_⟩
    rw [Lattice.val_smul_gl, hL, hL', span_pair_smul_eq_mapMat, span_pair_smul_eq_mapMat,
      ← hg, ← hg']
    exact h a b
  · refine ⟨γ, Or.inr fun a b L L' hL hL' => ?_⟩
    rw [Vertex.smul_mk, Vertex.mk_eq_mk_iff]
    refine ⟨algebraMap R K ϖ ^ k, zpow_ne_zero _ hϖ', ?_⟩
    rw [Lattice.val_smul_gl, hL, hL', span_pair_smul_eq_mapMat, span_pair_smul_eq_mapMat,
      ← hg, ← hg']
    exact h a b

/-- Strict transitivity of `SL₂(K)` on the Bruhat–Tits tree, in terms of apartments and
chambers: for two bases `f`, `f'` of the plane some matrix of determinant one maps the edge
between the classes of `R f₁ + R f₂` and `R f₁ + R ϖ f₂` onto the edge between the classes of
`R f₁' + R f₂'` and `R f₁' + R ϖ f₂'`, and the set of the classes of the lattices
`R ϖ^a f₁ + R ϖ^b f₂` onto the set of the classes of the lattices `R ϖ^a f₁' + R ϖ^b f₂'`. -/
theorem exists_sl_smul_apartment_chamber {ϖ : R} (hϖ : Irreducible ϖ)
    {f₁ f₂ f₁' f₂' : Fin 2 → K} (hf : LinearIndependent K ![f₁, f₂])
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
          {algebraMap R K ϖ ^ a • f₁', algebraMap R K ϖ ^ b • f₂'} ∧ Vertex.mk L = γ • x := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have e00 : ∀ v w : Fin 2 → K, Submodule.span R {v, w} =
      Submodule.span R {algebraMap R K ϖ ^ (0 : ℤ) • v, algebraMap R K ϖ ^ (0 : ℤ) • w} := by
    intro v w
    rw [zpow_zero, one_smul, one_smul]
  have e01 : ∀ v w : Fin 2 → K, Submodule.span R {v, algebraMap R K ϖ • w} =
      Submodule.span R {algebraMap R K ϖ ^ (0 : ℤ) • v, algebraMap R K ϖ ^ (1 : ℤ) • w} := by
    intro v w
    rw [zpow_zero, one_smul, zpow_one]
  obtain ⟨γ, h | h⟩ := exists_sl_smul_apartment (R := R) hϖ hf hf'
  · refine ⟨γ, Or.inl ⟨h 0 0 L₀ L₀' (hL₀.trans (e00 _ _)) (hL₀'.trans (e00 _ _)),
      h 0 1 L₁ L₁' (hL₁.trans (e01 _ _)) (hL₁'.trans (e01 _ _))⟩, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, L, hL, rfl⟩
      obtain ⟨L', hL'⟩ := exists_lattice_span_pair (R := R) hϖ hf' a b
      exact ⟨a, b, L', hL', (h a b L L' hL hL').symm⟩
    · rintro ⟨a, b, L', hL', hx⟩
      obtain ⟨L, hL⟩ := exists_lattice_span_pair (R := R) hϖ hf a b
      exact ⟨a, b, L, hL, MulAction.injective γ ((h a b L L' hL hL').trans hx)⟩
  · have h11 : γ • Vertex.mk L₁ = Vertex.mk L₀' := by
      obtain ⟨N, hN⟩ := exists_lattice_span_pair (R := R) hϖ hf' 1 (0 + 1)
      rw [h 0 1 L₁ N (hL₁.trans (e01 _ _)) hN, Vertex.mk_eq_mk_iff]
      exact ⟨algebraMap R K ϖ, hϖ', by rw [hN, span_pair_zpow_one_smul, hL₀']⟩
    refine ⟨γ, Or.inr ⟨h 0 0 L₀ L₁' (hL₀.trans (e00 _ _)) (hL₁'.trans (e01 _ _)), h11⟩,
      fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, L, hL, rfl⟩
      obtain ⟨L', hL'⟩ := exists_lattice_span_pair (R := R) hϖ hf' b (a + 1)
      exact ⟨b, a + 1, L', hL', (h a b L L' hL hL').symm⟩
    · rintro ⟨a, b, L', hL', hx⟩
      obtain ⟨L, hL⟩ := exists_lattice_span_pair (R := R) hϖ hf (b - 1) a
      refine ⟨b - 1, a, L, hL, MulAction.injective γ ((h (b - 1) a L L' hL ?_).trans hx)⟩
      rw [hL', sub_add_cancel]

/-! ### Connectedness and the absence of circuits -/

/-- If `L' ≤ L` and `ϖ^n L ≤ L'`, the classes of `L` and `L'` are joined by a walk in the
tree. -/
theorem reachable_mk_of_pow_smul_le {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    ∀ L L' : Lattice R K, L'.1 ≤ L.1 → algebraMap R K ϖ ^ n • L.1 ≤ L'.1 →
      (tree R K).Reachable (Vertex.mk L) (Vertex.mk L') := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  induction n with
  | zero =>
    intro L L' hle hpow
    rw [pow_zero, one_smul] at hpow
    rw [show L = L' from Subtype.ext (le_antisymm hpow hle)]
  | succ n ih =>
    intro L L' hle hpow
    rcases sup_smul_cases hϖ L.2 hle with h | h | ⟨h1, h2⟩
    · rw [show L = L' from Subtype.ext (le_antisymm h hle)]
    · -- `L' ≤ ϖ L`: pass to `ϖ⁻¹ L'`
      have h3 := ih L (Units.mk0 (algebraMap R K ϖ)⁻¹ (inv_ne_zero hϖ') • L') (by
          rw [Lattice.val_smul, Units.val_mk0, smul_le_iff₀ (inv_ne_zero hϖ'), inv_inv]
          exact h) (by
          rw [Lattice.val_smul, Units.val_mk0, le_smul_iff₀ (inv_ne_zero hϖ'), inv_inv, smul_smul,
            ← pow_succ']
          exact hpow)
      rwa [Vertex.mk_smul] at h3
    · -- `L' + ϖ L` is a neighbour of `L`
      have hlat : (L'.1 ⊔ algebraMap R K ϖ • L.1).IsLattice K := by
        have h3 := L'.2
        have h4 := (Units.mk0 (algebraMap R K ϖ) hϖ' • L).2
        rw [Lattice.val_smul, Units.val_mk0] at h4
        infer_instance
      have hadj : (tree R K).Adj (Vertex.mk ⟨L'.1 ⊔ algebraMap R K ϖ • L.1, hlat⟩)
          (Vertex.mk L) := tree_adj_mk_of_lt hϖ h1 h2
      refine hadj.symm.reachable.trans (ih ⟨L'.1 ⊔ algebraMap R K ϖ • L.1, hlat⟩ L' le_sup_left ?_)
      rw [smul_sup₀]
      refine sup_le ?_ ?_
      · rw [← map_pow]
        exact algebraMap_smul_le _ _
      · rw [smul_smul, ← pow_succ]
        exact hpow

/-- The Bruhat–Tits tree is connected. -/
theorem tree_connected : (tree R K).Connected := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hne : Nonempty (Vertex R K) := ⟨Vertex.mk ⟨stdLattice R K, isLattice_stdLattice⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨L', rfl⟩ := Vertex.exists_mk_eq y
  obtain ⟨m, hm⟩ := exists_pow_smul_le hϖ L'.2 L.2
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ L.2
    (Units.mk0 (algebraMap R K ϖ ^ m) (pow_ne_zero m hϖ') • L').2
  have h := reachable_mk_of_pow_smul_le hϖ n L
    (Units.mk0 (algebraMap R K ϖ ^ m) (pow_ne_zero m hϖ') • L') hm hn
  rwa [Vertex.mk_smul] at h

/-- The Bruhat–Tits tree has no circuits. -/
theorem tree_isAcyclic : (tree R K).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  rw [SimpleGraph.isBridge_iff]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq x
  obtain ⟨L₀, rfl⟩ := Vertex.exists_mk_eq y
  obtain ⟨c, hc, h1, h2⟩ := (tree_adj_mk_iff hϖ).1 hxy.symm
  -- a representative `L'` of the second vertex with `ϖ L < L' < L`
  obtain ⟨L', hL', hy⟩ : ∃ L' : Lattice R K, L'.1 = c • L₀.1 ∧ Vertex.mk L₀ = Vertex.mk L' :=
    ⟨Units.mk0 c hc • L₀, rfl, (Vertex.mk_smul _ _).symm⟩
  rw [← hL'] at h1 h2
  rw [hy]
  -- the vertices on the side of `L'`
  set T : Set (Vertex R K) := {v | ∃ M : Lattice R K, Vertex.mk M = v ∧ M.1 ≤ L.1 ∧
    M.1 ⊔ algebraMap R K ϖ • L.1 = L'.1} with hT
  have hyT : Vertex.mk L' ∈ T := ⟨L', rfl, h2.le, sup_eq_left.2 h1.le⟩
  have hxT : Vertex.mk L ∉ T := by
    rintro ⟨M, hM, hM1, hM2⟩
    obtain ⟨d, hd, hMd⟩ := Vertex.mk_eq_mk_iff.1 hM
    rw [hMd] at hM1 hM2
    exact not_smul_le_and_sup_eq hϖ L.2 h1 h2 hd ⟨hM1, hM2⟩
  have hstep : ∀ v w, v ∈ T →
      ((tree R K).deleteEdges {s(Vertex.mk L, Vertex.mk L')}).Adj v w → w ∈ T := by
    rintro v w ⟨M, rfl, hM1, hM2⟩ hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨hadj, hne⟩ := hadj
    obtain ⟨N₀, rfl⟩ := Vertex.exists_mk_eq w
    obtain ⟨e, he, hN1, hN2⟩ := (tree_adj_mk_iff hϖ).1 hadj.symm
    rcases sup_smul_eq_step hϖ L.2 h1 h2 hM1 hM2 hN1 hN2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨Units.mk0 e he • N₀, Vertex.mk_smul _ _, hA, hB⟩
    · refine ⟨Units.mk0 ((algebraMap R K ϖ)⁻¹ * e) (mul_ne_zero (inv_ne_zero hϖ') he) • N₀,
        Vertex.mk_smul _ _, ?_, ?_⟩
      · rw [Lattice.val_smul, Units.val_mk0, ← smul_smul]
        exact hA
      · rw [Lattice.val_smul, Units.val_mk0, ← smul_smul]
        exact hB
    · exfalso
      apply hne
      have e1 : Vertex.mk N₀ = Vertex.mk L := by
        have : Vertex.mk (Units.mk0 ((algebraMap R K ϖ)⁻¹ * e)
            (mul_ne_zero (inv_ne_zero hϖ') he) • N₀) = Vertex.mk L := by
          congr 1
          refine Subtype.ext ?_
          rw [Lattice.val_smul, Units.val_mk0, ← smul_smul]
          exact hA
        rwa [Vertex.mk_smul] at this
      have e2 : Vertex.mk M = Vertex.mk L' := congrArg Vertex.mk (Subtype.ext hB)
      rw [e1, e2]
      simp [Sym2.eq_swap]
  intro hreach
  rw [SimpleGraph.reachable_comm, SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hall : ∀ w, Relation.ReflTransGen
      ((tree R K).deleteEdges {s(Vertex.mk L, Vertex.mk L')}).Adj (Vertex.mk L') w → w ∈ T := by
    intro w hw
    induction hw with
    | refl => exact hyT
    | tail _ hbc ih => exact hstep _ _ ih hbc
  exact hxT (hall _ hreach)

/-- The Bruhat–Tits tree is a tree: a connected graph without circuits. -/
theorem tree_isTree : (tree R K).IsTree :=
  ⟨tree_connected, tree_isAcyclic⟩

/-! ### Distances -/

/-- In a graph without circuits, the distance along an injective sequence of successive
neighbours is the difference of the indices. -/
theorem dist_of_injective_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : ℕ → V) (hφ : Function.Injective φ) (hadj : ∀ i, G.Adj (φ i) (φ (i + 1))) (n : ℕ) :
    G.dist (φ 0) (φ n) = n := by
  classical
  -- the path along the sequence
  have key : ∀ n : ℕ, ∃ p : G.Walk (φ 0) (φ n), p.IsPath ∧ p.length = n ∧
      ∀ v ∈ p.support, ∃ i ≤ n, v = φ i := by
    intro n
    induction n with
    | zero =>
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun v hv => ⟨0, le_rfl, ?_⟩⟩
      simpa using hv
    | succ n ih =>
      obtain ⟨p, hp, hlen, hsupp⟩ := ih
      refine ⟨p.concat (hadj n), hp.concat ?_ (hadj n), ?_, ?_⟩
      · intro hmem
        obtain ⟨i, hi, hφi⟩ := hsupp _ hmem
        have := hφ hφi
        omega
      · rw [SimpleGraph.Walk.length_concat, hlen]
      · intro v hv
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · obtain ⟨i, hi, rfl⟩ := hsupp v hv
          exact ⟨i, by omega, rfl⟩
        · exact ⟨n + 1, le_rfl, rfl⟩
  obtain ⟨p, hp, hlen, -⟩ := key n
  refine le_antisymm ((SimpleGraph.dist_le p).trans hlen.le) ?_
  obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
  have h1 : (⟨q.bypass, q.bypass_isPath⟩ : G.Path (φ 0) (φ n)) = ⟨p, hp⟩ :=
    (hG.subsingleton_path _ _).elim _ _
  have h2 : q.bypass.length = p.length := congrArg (fun r : G.Path (φ 0) (φ n) => r.1.length) h1
  calc n = q.bypass.length := by rw [h2, hlen]
    _ ≤ q.length := q.length_bypass_le_length
    _ = G.dist (φ 0) (φ n) := hq

/-- Distances in an apartment of the Bruhat–Tits tree: the distance between the classes of the
lattices `g (R ϖ^a e₁ + R ϖ^b e₂)` and `g (R ϖ^a' e₁ + R ϖ^b' e₂)`, for an invertible matrix
`g`, is the absolute value of `(b - a) - (b' - a')`. -/
theorem tree_dist_mk_mapMat_diagLattice {ϖ : R} (hϖ : Irreducible ϖ) (g : GL (Fin 2) K)
    {a b a' b' : ℤ} (L L' : Lattice R K)
    (hL : L.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b))
    (hL' : L'.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a' b')) :
    (tree R K).dist (Vertex.mk L) (Vertex.mk L') = ((b - a) - (b' - a')).natAbs := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  -- the half-line of the apartment that starts at the vertex with difference `m`
  have key : ∀ (m : ℤ) (n : ℕ) (N N' : Lattice R K) {c d c' d' : ℤ},
      N.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ c d) →
      N'.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ c' d') →
      d - c = m → d' - c' = m + n →
      (tree R K).dist (Vertex.mk N) (Vertex.mk N') = n := by
    intro m n N N' c d c' d' hN hN' hm hn
    have hlat : ∀ i : ℕ, ∃ M : Lattice R K,
        M.1 = mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 (m + i)) := fun i =>
      ⟨⟨_, isLattice_mapMat g (isLattice_diagLattice hϖ' 0 (m + i))⟩, rfl⟩
    choose M hM using hlat
    have hinj : Function.Injective fun i => Vertex.mk (M i) := by
      intro i j hij
      simp only at hij
      rw [Vertex.mk_eq_mk_iff, hM, hM, exists_smul_mapMat_diagLattice_eq_iff hϖ] at hij
      omega
    have hadj : ∀ i, (tree R K).Adj (Vertex.mk (M i)) (Vertex.mk (M (i + 1))) := by
      intro i
      rw [tree_adj_mk_iff hϖ, hM, hM, exists_smul_mapMat_diagLattice_between_iff hϖ]
      push_cast
      omega
    have h0 : Vertex.mk N = Vertex.mk (M 0) := by
      rw [Vertex.mk_eq_mk_iff, hN, hM, exists_smul_mapMat_diagLattice_eq_iff hϖ]
      push_cast
      omega
    have hn' : Vertex.mk N' = Vertex.mk (M n) := by
      rw [Vertex.mk_eq_mk_iff, hN', hM, exists_smul_mapMat_diagLattice_eq_iff hϖ]
      omega
    rw [h0, hn']
    exact dist_of_injective_of_adj tree_isAcyclic (fun i => Vertex.mk (M i)) hinj hadj n
  rcases le_total (b - a) (b' - a') with h | h
  · rw [key (b - a) ((b' - a') - (b - a)).toNat L L' hL hL' rfl (by omega)]
    omega
  · rw [SimpleGraph.dist_comm, key (b' - a') ((b - a) - (b' - a')).toNat L' L hL' hL rfl (by omega)]
    omega

/-- The type function and distances: a function on the vertices with values in `ℤ/2` that
changes across every edge differs at two vertices by their distance. -/
theorem type_eq_add_dist {τ : Vertex R K → ZMod 2}
    (hτ : ∀ x y, (tree R K).Adj x y → τ y = τ x + 1) (x y : Vertex R K) :
    τ y = τ x + ((tree R K).dist x y : ZMod 2) := by
  have key : ∀ {u v : Vertex R K} (p : (tree R K).Walk u v), τ v = τ u + (p.length : ZMod 2) := by
    intro u v p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [ih, hτ _ _ h, SimpleGraph.Walk.length_cons]
      push_cast
      ring
  obtain ⟨p, hp⟩ := (tree_connected x y).exists_walk_length_eq_dist
  rw [key p, hp]

/-- An invertible matrix moves every vertex of the Bruhat–Tits tree by a distance of the
parity of the valuation of its determinant. -/
theorem natCast_dist_smul_gl {ϖ : R} (hϖ : Irreducible ϖ) (g : GL (Fin 2) K) (u : Rˣ) (m : ℤ)
    (hg : (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m)
    (x : Vertex R K) : ((tree R K).dist x (g • x) : ZMod 2) = (m : ZMod 2) := by
  obtain ⟨τ, -, hadj, hgl, -⟩ := exists_type (K := K) hϖ
  have h := type_eq_add_dist hadj x (g • x)
  rw [hgl g u m hg x] at h
  exact (add_left_cancel h).symm

/-- A matrix of determinant one moves every vertex of the Bruhat–Tits tree by an even
distance. -/
theorem even_dist_smul (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : Vertex R K) :
    Even ((tree R K).dist x (g • x)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨τ, -, hadj, -, hsl⟩ := exists_type (K := K) hϖ
  have h := type_eq_add_dist hadj x (g • x)
  rw [hsl g x, left_eq_add] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

end BruhatTitsB
