import Canon.Graph.Tutte
import Canon.Lemmas.Graph.EdgeListTutte
import Canon.Lemmas.Graph.TreeRank
import Canon.Lemmas.Graph.TutteActivities
import Canon.Lemmas.Graph.TutteDeletionContraction
import Canon.Lemmas.Graph.TutteValues
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Tests for the Tutte polynomial

* The three special graphs of the source: one vertex without edges has polynomial `1`, one vertex
  with a loop has `y`, two vertices with a bridge have `x`.
* Loops and parallel edges: `k` loops at one vertex give `y ^ k`; `k ≥ 1` parallel edges give
  `x + y + ⋯ + y ^ (k - 1)`, in particular `x + y` for two and `x + y + y ^ 2` for three.
* Graphs given by edge lists: the triangle has `x ^ 2 + x + y`; the complete graph on four
  vertices minus an edge, the worked example of the source, has
  `x ^ 3 + 2 x ^ 2 + x + 2 x y + y + y ^ 2`; a path, a square, two disjoint edges, a bridge with a
  loop, two digons with a common vertex.
* On a finite multigraph the polynomial is the sum of the source with rank and nullity written
  out through numbers of components, also in a form cleared of subtractions.
* The reduction rules of the source, for every finite multigraph: deletion and contraction of an
  ordinary edge, the factor `x` for a bridge and the factor `y` for a loop; a graph of `i` bridges
  and `j` loops has `x ^ i * y ^ j`; the coefficients are non-negative.
* Products: the polynomial of a disjoint union and of a one-point join of two multigraphs is the
  product of their polynomials; such unions exist; two common vertices are too many.
* Instances of the properties stated in the source: deletion and contraction of an ordinary edge
  of the triangle and of the worked example; products for a disjoint union and for a one-point
  join; the exchange of the variables for the triangle and its planar dual.
* Duality: two graphs with dual rank functions have polynomials that differ by the exchange of the
  variables; this gives the polynomial of the plane dual of the worked example.
* Evaluations: `2 ^ |E|` at `x = y = 2`; at `x = y = 1` the number of spanning forests of full
  rank, which is `8` for the worked example; at `(2, 1)` the number of spanning forests and at
  `(1, 2)` the number of spanning subgraphs of full rank, which are `24` and `14` there; for a
  connected graph these are the spanning trees and the connected spanning subgraphs.
* The spanning tree expansion of the source, for every total order on the edges: the polynomial
  is the sum of `x ^ i * y ^ j` over the spanning trees, `i` and `j` being the internal and the
  external activity of the tree.
* Link: for a connected graph it is the sum `Graph.tuttePolynomial` over the spanning trees.
* Conventions: finite edgeless graphs have polynomial `1`; infinitely many vertices or edges give
  `0`.
-/

namespace Graph.TutteSanity

variable {α α' β : Type*}

open MvPolynomial

/-! ### The three special graphs -/

/-- One vertex without edges has Tutte polynomial `1`. -/
theorem tuttePolynomial_single_vertex : (noEdge ({0} : Set ℕ) ℕ).tuttePolynomialB = 1 :=
  tuttePolynomial_noEdge (Set.finite_singleton 0) ℕ

/-- One vertex with one loop has Tutte polynomial `y`. -/
theorem tuttePolynomial_loop : (bouquet (0 : ℕ) ({0} : Set ℕ)).tuttePolynomialB = X 1 := by
  rw [tuttePolynomial_bouquet 0 (Set.finite_singleton 0), Set.ncard_singleton, pow_one]

/-- Two vertices with one edge between them have Tutte polynomial `x`. -/
theorem tuttePolynomial_bridge : (banana (0 : ℕ) 1 ({0} : Set ℕ)).tuttePolynomialB = X 0 := by
  rw [tuttePolynomial_banana (by decide) (Set.finite_singleton 0) (Set.singleton_nonempty 0),
    Set.ncard_singleton]
  simp

/-! ### Loops and parallel edges -/

/-- Two loops at one vertex have Tutte polynomial `y ^ 2`. -/
theorem tuttePolynomial_two_loops :
    (bouquet (0 : ℕ) ({0, 1} : Set ℕ)).tuttePolynomialB = X 1 ^ 2 := by
  rw [tuttePolynomial_bouquet 0 (Set.toFinite {0, 1}), Set.ncard_pair (by decide)]

/-- Two parallel edges have Tutte polynomial `x + y`. -/
theorem tuttePolynomial_two_parallel :
    (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).tuttePolynomialB = X 0 + X 1 := by
  rw [tuttePolynomial_banana (by decide) (Set.toFinite {0, 1}) ⟨0, by simp⟩,
    Set.ncard_pair (by decide)]
  simp [Finset.sum_range_succ]
  ring

/-- Three parallel edges have Tutte polynomial `x + y + y ^ 2`. -/
theorem tuttePolynomial_three_parallel :
    (banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)).tuttePolynomialB = X 0 + X 1 + X 1 ^ 2 := by
  rw [tuttePolynomial_banana (by decide) (Set.toFinite {0, 1, 2}) ⟨0, by simp⟩,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  simp [Finset.sum_range_succ]
  ring

/-- One vertex with `k` loops has Tutte polynomial `y ^ k`. -/
theorem tuttePolynomial_loops (v : α) (S : Set β) (hS : S.Finite) :
    (bouquet v S).tuttePolynomialB = X 1 ^ S.ncard :=
  tuttePolynomial_bouquet v hS

/-- Two distinct vertices joined by `k ≥ 1` parallel edges have Tutte polynomial
`x + y + ⋯ + y ^ (k - 1)`. -/
theorem tuttePolynomial_parallel (u v : α) (huv : u ≠ v) (S : Set β) (hS : S.Finite)
    (hne : S.Nonempty) :
    (banana u v S).tuttePolynomialB = X 0 - 1 + ∑ i ∈ Finset.range S.ncard, X 1 ^ i :=
  tuttePolynomial_banana huv hS hne

/-! ### Graphs given by edge lists -/

/-- The triangle has Tutte polynomial `x ^ 2 + x + y`. -/
theorem tuttePolynomial_triangle :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomialB = X 0 ^ 2 + X 0 + X 1 :=
  tuttePolynomial_toGraph_triangle

/-- The complete graph on four vertices minus one edge (a square with one diagonal), the worked
example of the source, has Tutte polynomial `x ^ 3 + 2 x ^ 2 + x + 2 x y + y + y ^ 2`. -/
theorem tuttePolynomial_square_diagonal :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB =
      X 0 ^ 3 + 2 * X 0 ^ 2 + X 0 + 2 * X 0 * X 1 + X 1 + X 1 ^ 2 :=
  tuttePolynomial_toGraph_square_diagonal

/-- A path with two edges, that is two bridges, has Tutte polynomial `x ^ 2`. -/
theorem tuttePolynomial_path :
    (Code.toGraph (n := 3) [(0, 1), (1, 2)]).tuttePolynomialB = X 0 ^ 2 :=
  tuttePolynomial_toGraph_path

/-- A bridge with a loop at one end has Tutte polynomial `x y`. -/
theorem tuttePolynomial_bridge_loop :
    (Code.toGraph (n := 2) [(0, 1), (1, 1)]).tuttePolynomialB = X 0 * X 1 :=
  tuttePolynomial_toGraph_bridge_loop

/-- The square has Tutte polynomial `x ^ 3 + x ^ 2 + x + y`. -/
theorem tuttePolynomial_square :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)]).tuttePolynomialB =
      X 0 ^ 3 + X 0 ^ 2 + X 0 + X 1 :=
  tuttePolynomial_toGraph_square

/-- The two descriptions of two parallel edges, by an edge list and as a Mathlib graph on two
vertices, have the same Tutte polynomial. -/
theorem tuttePolynomial_two_parallel_edgeList :
    (Code.toGraph (n := 2) [(0, 1), (0, 1)]).tuttePolynomialB =
      (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_two_parallel, tuttePolynomial_two_parallel]

/-! ### The sum of the source on finite graphs -/

/-- On a finite multigraph the Tutte polynomial is the sum over all sets `A` of edges of
`(x - 1) ^ (c(A) - c(E)) * (y - 1) ^ (|A| + c(A) - |V|)`, where `c(A)` is the number of components
of the spanning subgraph with edge set `A`: the sum of the source, with the rank `|V| - c(A)` and
the nullity `|A| - (|V| - c(A))` written out. -/
theorem tuttePolynomial_finite (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    G.tuttePolynomialB = ∑ A ∈ hE.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
          ((G.restrict (A : Set β)).numComponentsB - G.numComponentsB) *
        (X 1 - 1) ^ (A.card + (G.restrict (A : Set β)).numComponentsB - V(G).ncard) :=
  tuttePolynomial_eq_sum_numComponents hV hE

/-- The same sum cleared of subtractions, so that no truncated difference of natural numbers is
left: `(x - 1) ^ c(E) * (y - 1) ^ |V|` times the Tutte polynomial of a finite multigraph is the sum
over all sets `A` of edges of `(x - 1) ^ c(A) * (y - 1) ^ (|A| + c(A))`. -/
theorem tuttePolynomial_finite_cleared (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ G.numComponentsB * (X 1 - 1) ^ V(G).ncard *
        G.tuttePolynomialB =
      ∑ A ∈ hE.toFinset.powerset,
        (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.restrict (A : Set β)).numComponentsB *
          (X 1 - 1) ^ (A.card + (G.restrict (A : Set β)).numComponentsB) :=
  pow_mul_pow_mul_tuttePolynomial hV hE

/-! ### The reduction rules -/

/-- Deletion and contraction: for an edge `e` with distinct ends `u`, `v` whose deletion does not
raise the number of components (an edge that is neither a loop nor a bridge), the Tutte polynomial
is the sum of those of the graph without `e` and of the graph with `e` contracted; the
contraction is taken along any map `f` of the vertices that identifies `u` with `v` and nothing
else. -/
theorem tuttePolynomial_deletion_contraction (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (e : β) (u v : α) (h : G.IsLink e u v) (huv : u ≠ v) (f : α → α')
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB) :
    G.tuttePolynomialB =
      (G.deleteEdges {e}).tuttePolynomialB + ((G.map f).deleteEdges {e}).tuttePolynomialB :=
  tuttePolynomial_eq_deleteEdges_add_contract hV hE h huv hf hb

/-- A bridge, that is an edge whose deletion raises the number of components by one, contributes
the factor `x`: the Tutte polynomial is `x` times that of the graph without the bridge. -/
theorem tuttePolynomial_bridge_deletion (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (e : β) (u v : α) (h : G.IsLink e u v)
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB = X 0 * (G.deleteEdges {e}).tuttePolynomialB :=
  tuttePolynomial_eq_X_mul_deleteEdges_of_bridge hV hE h hb

/-- A bridge contributes the factor `x` also in the contraction form: the Tutte polynomial is `x`
times that of the graph with the bridge contracted. -/
theorem tuttePolynomial_bridge_contraction (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (e : β) (u v : α) (h : G.IsLink e u v) (f : α → α')
    (hf : ∀ x ∈ V(G), ∀ y ∈ V(G), f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hb : (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB = X 0 * ((G.map f).deleteEdges {e}).tuttePolynomialB :=
  tuttePolynomial_eq_X_mul_contract_of_bridge hV hE h hf hb

/-- A loop contributes the factor `y`: the Tutte polynomial is `y` times that of the graph
without the loop. -/
theorem tuttePolynomial_loop_deletion (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (e : β) (u : α) (h : G.IsLoopAt e u) :
    G.tuttePolynomialB = X 1 * (G.deleteEdges {e}).tuttePolynomialB :=
  tuttePolynomial_eq_X_mul_deleteEdges_of_isLoopAt hV hE h

/-- A finite multigraph made of bridges and loops: if every edge is a loop or a bridge (an edge
whose deletion raises the number of components), the Tutte polynomial is `x ^ i * y ^ j` for `i`
bridges and `j` loops. -/
theorem tuttePolynomial_bridges_loops (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (h : ∀ e ∈ E(G), (∃ u, G.IsLoopAt e u) ∨
      (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1) :
    G.tuttePolynomialB =
      X 0 ^ {e | e ∈ E(G) ∧ (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1}.ncard *
        X 1 ^ {e | ∃ u, G.IsLoopAt e u}.ncard := by
  have hset : {e | e ∈ E(G) ∧ (G.deleteEdges {e}).numComponentsB = G.numComponentsB + 1} =
      {e | e ∈ E(G) ∧ ¬ ∃ u, G.IsLoopAt e u} := by
    ext e
    constructor
    · rintro ⟨he, hb⟩
      refine ⟨he, ?_⟩
      rintro ⟨u, hu⟩
      have := numComponents_deleteEdges_of_isLoopAt hu
      omega
    · rintro ⟨he, hnl⟩
      exact ⟨he, (h e he).resolve_left hnl⟩
  rw [hset]
  exact tuttePolynomial_of_forall_isLoopAt_or_bridge hV hE h

/-- The coefficients of the Tutte polynomial of a multigraph are non-negative. -/
theorem tuttePolynomial_coeff_nonneg (G : Graph α β) (m : Fin 2 →₀ ℕ) :
    0 ≤ MvPolynomial.coeff m G.tuttePolynomialB :=
  coeff_tuttePolynomial_nonneg G m

/-! ### Products -/

/-- Disjoint unions: if the multigraph `K` has the vertices and the links of two multigraphs `G`
and `H` without a common vertex or edge, then `T(K) = T(G) T(H)`. -/
theorem tuttePolynomial_disjoint_union (G H K : Graph α β) (hV : V(K) = V(G) ∪ V(H))
    (hdV : Disjoint V(G) V(H)) (hdE : Disjoint E(G) E(H))
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y) :
    K.tuttePolynomialB = G.tuttePolynomialB * H.tuttePolynomialB := by
  refine tuttePolynomial_eq_mul_of_union hV ?_ hdE hK
  rw [Set.disjoint_iff_inter_eq_empty.mp hdV]
  exact Set.subsingleton_empty

/-- One-point joins: if the multigraph `K` has the vertices and the links of two multigraphs `G`
and `H` with exactly one common vertex and no common edge, then `T(K) = T(G) T(H)`. -/
theorem tuttePolynomial_one_point_join (G H K : Graph α β) (v : α) (hV : V(K) = V(G) ∪ V(H))
    (hv : V(G) ∩ V(H) = {v}) (hdE : Disjoint E(G) E(H))
    (hK : ∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y) :
    K.tuttePolynomialB = G.tuttePolynomialB * H.tuttePolynomialB := by
  refine tuttePolynomial_eq_mul_of_union hV ?_ hdE hK
  rw [hv]
  exact Set.subsingleton_singleton

/-- The unions in the two statements above exist: two multigraphs without a common edge and with
at most one common vertex have a union, and its Tutte polynomial is the product of theirs. -/
theorem tuttePolynomial_union_exists (G H : Graph α β) (hW : (V(G) ∩ V(H)).Subsingleton)
    (hdE : Disjoint E(G) E(H)) :
    ∃ K : Graph α β, V(K) = V(G) ∪ V(H) ∧
      (∀ e x y, K.IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y) ∧
      K.tuttePolynomialB = G.tuttePolynomialB * H.tuttePolynomialB := by
  obtain ⟨K, hV, hK⟩ := exists_union_of_disjoint_edgeSet G H hdE
  exact ⟨K, hV, hK, tuttePolynomial_eq_mul_of_union hV hW hdE hK⟩

/-- A one-point join through the general statement: the bridge from `0` to `1` and a loop at `1`
have a union, with polynomial `x y`. -/
theorem tuttePolynomial_bridge_loop_join :
    ∃ K : Graph ℕ ℕ, V(K) = V(banana (0 : ℕ) 1 ({0} : Set ℕ)) ∪ V(bouquet (1 : ℕ) ({1} : Set ℕ)) ∧
      (∀ e x y, K.IsLink e x y ↔ (banana (0 : ℕ) 1 ({0} : Set ℕ)).IsLink e x y ∨
        (bouquet (1 : ℕ) ({1} : Set ℕ)).IsLink e x y) ∧
      K.tuttePolynomialB = X 0 * X 1 := by
  have hW : (V(banana (0 : ℕ) 1 ({0} : Set ℕ)) ∩
      V(bouquet (1 : ℕ) ({1} : Set ℕ))).Subsingleton := by
    intro a ha b hb
    have h1 : a = 1 := by simpa using ha.2
    have h2 : b = 1 := by simpa using hb.2
    rw [h1, h2]
  have hE : Disjoint E(banana (0 : ℕ) 1 ({0} : Set ℕ)) E(bouquet (1 : ℕ) ({1} : Set ℕ)) := by
    simp
  obtain ⟨K, hV, hK, hT⟩ := tuttePolynomial_union_exists _ _ hW hE
  refine ⟨K, hV, hK, ?_⟩
  rw [hT, tuttePolynomial_bridge, tuttePolynomial_loops (1 : ℕ) ({1} : Set ℕ)
    (Set.finite_singleton 1), Set.ncard_singleton, pow_one]

/-- Two common vertices are too many: two parallel edges are the union of two bridges with the
same ends, and their polynomial `x + y` is not the product `x ^ 2` of the polynomials of the two
bridges. -/
theorem tuttePolynomial_two_parallel_ne_product :
    (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).tuttePolynomialB ≠
      (banana (0 : ℕ) 1 ({0} : Set ℕ)).tuttePolynomialB *
        (banana (0 : ℕ) 1 ({1} : Set ℕ)).tuttePolynomialB := by
  rw [tuttePolynomial_two_parallel, tuttePolynomial_bridge,
    tuttePolynomial_parallel (0 : ℕ) 1 (by decide) ({1} : Set ℕ) (Set.finite_singleton 1)
      (Set.singleton_nonempty 1)]
  intro h
  have h2 := congrArg (MvPolynomial.eval ![(0 : ℤ), 1]) h
  simp at h2

/-! ### Instances of the properties stated in the source -/

/-- Deletion and contraction of an edge of the triangle: deleting it leaves a path with two
edges, contracting it leaves two parallel edges, and the polynomials add up. -/
theorem tuttePolynomial_triangle_deletion_contraction :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomialB =
      (Code.toGraph (n := 3) [(0, 1), (1, 2)]).tuttePolynomialB +
        (Code.toGraph (n := 2) [(0, 1), (0, 1)]).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_triangle, tuttePolynomial_toGraph_path,
    tuttePolynomial_toGraph_two_parallel]
  ring

/-- Deletion and contraction of the diagonal of the square with one diagonal: deleting it leaves
the square, contracting it leaves two digons with a common vertex, and the polynomials add
up. -/
theorem tuttePolynomial_square_diagonal_deletion_contraction :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB =
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)]).tuttePolynomialB +
        (Code.toGraph (n := 3) [(0, 1), (0, 1), (0, 2), (0, 2)]).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_square_diagonal, tuttePolynomial_toGraph_square,
    tuttePolynomial_toGraph_two_digons]
  ring

/-- A disjoint union: two disjoint edges have the square of the polynomial of one edge. -/
theorem tuttePolynomial_two_disjoint_edges :
    (Code.toGraph (n := 4) [(0, 1), (2, 3)]).tuttePolynomialB =
      (banana (0 : ℕ) 1 ({0} : Set ℕ)).tuttePolynomialB *
        (banana (0 : ℕ) 1 ({0} : Set ℕ)).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_two_disjoint_edges, tuttePolynomial_bridge]
  ring

/-- A one-point join: a bridge with a loop at one end has the product of the polynomials of the
bridge and of the loop. -/
theorem tuttePolynomial_bridge_loop_product :
    (Code.toGraph (n := 2) [(0, 1), (1, 1)]).tuttePolynomialB =
      (banana (0 : ℕ) 1 ({0} : Set ℕ)).tuttePolynomialB *
        (bouquet (0 : ℕ) ({0} : Set ℕ)).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_bridge_loop, tuttePolynomial_bridge, tuttePolynomial_loop]

/-- A one-point join: two digons with a common vertex have the square of the polynomial of a
digon. -/
theorem tuttePolynomial_two_digons :
    (Code.toGraph (n := 3) [(0, 1), (0, 1), (0, 2), (0, 2)]).tuttePolynomialB =
      (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).tuttePolynomialB *
        (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_two_digons, tuttePolynomial_two_parallel]
  ring

/-- Planar duality: the triangle and its dual, three parallel edges, have Tutte polynomials that
differ by the exchange of the two variables. -/
theorem tuttePolynomial_triangle_dual :
    rename (Equiv.swap (0 : Fin 2) 1)
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomialB =
      (Code.toGraph (n := 2) [(0, 1), (0, 1), (0, 1)]).tuttePolynomialB := by
  rw [tuttePolynomial_toGraph_triangle, tuttePolynomial_toGraph_three_parallel]
  simp
  ring

/-- Duality: if two finite multigraphs `G` and `H` have the same edges and the rank of `H` is
dual to the rank of `G`, that is `r_H(A) = |A| - r_G(E) + r_G(E \ A)` for every set `A` of edges,
as for a plane graph and its dual, then `T(H; x, y) = T(G; y, x)`. -/
theorem tuttePolynomial_dual (G : Graph α β) (H : Graph α' β) (hVG : V(G).Finite)
    (hVH : V(H).Finite) (hE : E(G).Finite) (hEH : E(H) = E(G))
    (hr : ∀ A ⊆ E(G), H.rank A + G.rank E(G) = A.ncard + G.rank (E(G) \ A)) :
    H.tuttePolynomialB = rename (Equiv.swap (0 : Fin 2) 1) G.tuttePolynomialB :=
  tuttePolynomial_eq_rename_swap_of_dual_rank hVG hVH hE hEH hr

/-- Planar duality through the general statement, for the worked example of the source: the
square with one diagonal has three faces, and its plane dual is a triangle with two doubled
edges; the Tutte polynomials of the two graphs differ by the exchange of the two variables. -/
theorem tuttePolynomial_square_diagonal_dual :
    (Code.toGraph (n := 3) [(0, 2), (0, 2), (1, 2), (1, 2), (0, 1)]).tuttePolynomialB =
      rename (Equiv.swap (0 : Fin 2) 1)
        (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB := by
  refine tuttePolynomial_eq_rename_swap_of_dual_rank
    (G := Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])
    (H := Code.toGraph (n := 3) [(0, 2), (0, 2), (1, 2), (1, 2), (0, 1)])
    Set.finite_univ Set.finite_univ Set.finite_univ rfl ?_
  rintro A -
  obtain ⟨A, rfl⟩ := (Set.toFinite A).exists_finset_coe
  have h1 : E(Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]) =
      ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := Finset.coe_univ.symm
  rw [h1, ← Finset.coe_sdiff, Set.ncard_coe_finset,
    rank_toGraph (n := 3) [(0, 2), (0, 2), (1, 2), (1, 2), (0, 1)] A,
    rank_toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] Finset.univ,
    rank_toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] (Finset.univ \ A)]
  revert A
  decide

/-! ### Evaluations -/

/-- At `x = y = 2` the Tutte polynomial of a finite graph is the number of sets of edges. -/
theorem tuttePolynomial_eval_two_two (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 2] G.tuttePolynomialB = 2 ^ E(G).ncard :=
  eval_two_two_tuttePolynomial hV hE

open Classical in
/-- At `x = y = 1` the Tutte polynomial of a finite graph is the number of sets of edges of
nullity zero and of full rank: its spanning trees when the graph is connected. -/
theorem tuttePolynomial_eval_one_one (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![1, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        G.rank E(G) ≤ G.rank (A : Set β) ∧ G.nullity (A : Set β) = 0).card : ℤ) :=
  eval_one_one_tuttePolynomial hV hE

/-- The value at `x = y = 1` of the Tutte polynomial of a finite graph is positive: there is a
spanning forest of full rank. -/
theorem tuttePolynomial_eval_one_one_pos (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    0 < MvPolynomial.eval ![1, 1] G.tuttePolynomialB := by
  have h := one_le_eval_tuttePolynomial (R := ℤ) hV hE (x := 1) (y := 1) le_rfl le_rfl
  have h2 : MvPolynomial.eval₂ (Int.castRingHom ℤ) ![(1 : ℤ), 1] G.tuttePolynomialB =
      MvPolynomial.eval ![1, 1] G.tuttePolynomialB := by
    rw [Int.castRingHom_int]
    rfl
  rw [h2] at h
  exact lt_of_lt_of_le one_pos h

/-- The square with one diagonal has eight spanning trees: the value at `x = y = 1`. -/
theorem tuttePolynomial_square_diagonal_eval_one_one :
    MvPolynomial.eval ![1, 1]
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB = 8 := by
  rw [tuttePolynomial_toGraph_square_diagonal]
  simp

/-- The triangle has three spanning trees: the value at `x = y = 1`. -/
theorem tuttePolynomial_triangle_eval_one_one :
    MvPolynomial.eval ![1, 1]
      (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomialB = 3 := by
  rw [tuttePolynomial_toGraph_triangle]
  simp

open Classical in
/-- At `x = 2`, `y = 1` the Tutte polynomial of a finite graph is the number of sets of edges of
nullity zero: its spanning forests. -/
theorem tuttePolynomial_eval_two_one (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β => G.nullity (A : Set β) = 0).card : ℤ) :=
  eval_two_one_tuttePolynomial hV hE

open Classical in
/-- At `x = 1`, `y = 2` the Tutte polynomial of a finite graph is the number of sets of edges of
full rank: its connected spanning subgraphs when the graph is connected. -/
theorem tuttePolynomial_eval_one_two (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![1, 2] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        G.rank E(G) ≤ G.rank (A : Set β)).card : ℤ) :=
  eval_one_two_tuttePolynomial hV hE

open Classical in
/-- At `x = y = 1` the Tutte polynomial of a connected finite graph is the number of its spanning
trees: the sets `A` of `|V| - 1` edges whose spanning subgraph has one component. -/
theorem tuttePolynomial_eval_one_one_connected (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (hc : G.numComponentsB = 1) :
    MvPolynomial.eval ![1, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        (G.restrict (A : Set β)).numComponentsB = 1 ∧ A.card + 1 = V(G).ncard).card : ℤ) :=
  eval_one_one_tuttePolynomial_of_connected hV hE hc

open Classical in
/-- At `x = 2`, `y = 1` the Tutte polynomial of a finite graph is the number of its spanning
forests: the sets `A` of edges with `|A| + c(A) = |V|`, where `c(A)` is the number of components
of the spanning subgraph with edge set `A`. -/
theorem tuttePolynomial_eval_two_one_forests (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        A.card + (G.restrict (A : Set β)).numComponentsB = V(G).ncard).card : ℤ) :=
  eval_two_one_tuttePolynomial_eq_card_forests hV hE

open Classical in
/-- At `x = 1`, `y = 2` the Tutte polynomial of a connected finite graph is the number of its
connected spanning subgraphs: the sets `A` of edges whose spanning subgraph has one component. -/
theorem tuttePolynomial_eval_one_two_connected (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (hc : G.numComponentsB = 1) :
    MvPolynomial.eval ![1, 2] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        (G.restrict (A : Set β)).numComponentsB = 1).card : ℤ) :=
  eval_one_two_tuttePolynomial_of_connected hV hE hc

/-- The square with one diagonal has `24` spanning forests, the `32` sets of edges but the `8`
that contain a cycle: the value at `x = 2`, `y = 1`. -/
theorem tuttePolynomial_square_diagonal_eval_two_one :
    MvPolynomial.eval ![2, 1]
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB = 24 := by
  rw [tuttePolynomial_toGraph_square_diagonal]
  simp

/-- The square with one diagonal has `14` connected spanning subgraphs, the `8` spanning trees,
the `5` sets of four edges and the whole graph: the value at `x = 1`, `y = 2`. -/
theorem tuttePolynomial_square_diagonal_eval_one_two :
    MvPolynomial.eval ![1, 2]
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB = 14 := by
  rw [tuttePolynomial_toGraph_square_diagonal]
  simp

/-! ### The spanning tree expansion -/

/-- The spanning tree expansion of the source, for any total order on the edges: the Tutte
polynomial of a connected finite multigraph is the sum over its spanning trees `T` (the sets of
`|V| - 1` edges whose spanning subgraph has one component) of `x ^ i * y ^ j`. Here `i` is the
internal activity of `T`, the number of edges `g` of `T` that are least among the edges `f` for
which `T - g + f` is connected, and `j` is the external activity, the number of edges `g`
outside `T` that are less than every edge `f` of `T` for which `T + g - f` is connected. -/
theorem tuttePolynomial_activities_connected [LinearOrder β] (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (hc : G.numComponentsB = 1) :
    G.tuttePolynomialB =
      ∑ T ∈ hE.toFinset.powerset.filter (fun T : Finset β =>
          (G.restrict (T : Set β)).numComponentsB = 1 ∧ T.card + 1 = V(G).ncard),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (T.filter fun g => ∀ f ∈ hE.toFinset,
            (G.restrict ((insert f (T.erase g) : Finset β) : Set β)).numComponentsB = 1 →
              g ≤ f).card *
          X 1 ^ ((hE.toFinset \ T).filter fun g => ∀ f ∈ T,
            (G.restrict (((insert g T).erase f : Finset β) : Set β)).numComponentsB = 1 →
              g ≤ f).card :=
  tuttePolynomial_eq_sum_activities_of_connected hV hE hc

/-- The spanning tree expansion for every finite multigraph, connected or not: the sum runs over
the sets `T` of edges that are independent of full rank (one spanning tree in each component),
and `T - g + f`, `T + g - f` are asked to have full rank. -/
theorem tuttePolynomial_activities [LinearOrder β] (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) :
    G.tuttePolynomialB =
      ∑ T ∈ hE.toFinset.powerset.filter (fun T : Finset β =>
          G.rank (T : Set β) = G.rank E(G) ∧ T.card = G.rank E(G)),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (T.filter fun g => ∀ f ∈ hE.toFinset,
            G.rank ((insert f (T.erase g) : Finset β) : Set β) = G.rank E(G) → g ≤ f).card *
          X 1 ^ ((hE.toFinset \ T).filter fun g => ∀ f ∈ T,
            G.rank (((insert g T).erase f : Finset β) : Set β) = G.rank E(G) → g ≤ f).card :=
  tuttePolynomial_eq_sum_activities hV hE

/-- For a connected graph and any total order on the edges the Tutte polynomial is the sum
`Graph.tuttePolynomial` over the spanning trees. -/
theorem tuttePolynomial_spanningTree_form [Fintype β] [LinearOrder β] (G : Graph α β)
    (hG : G.Connected) : G.tuttePolynomialB = G.tuttePolynomial hG :=
  (tuttePolynomial_eq_tuttePolynomialB hG).symm

/-! ### Conventions -/

/-- A finite edgeless graph has Tutte polynomial `1`. -/
theorem tuttePolynomial_edgeless (V : Set α) (hV : V.Finite) :
    (noEdge V β).tuttePolynomialB = 1 :=
  tuttePolynomial_noEdge hV β

/-- Infinitely many isolated vertices: the polynomial is `0` by convention. -/
theorem tuttePolynomial_infinitely_many_vertices :
    (noEdge (Set.univ : Set ℕ) ℕ).tuttePolynomialB = 0 :=
  tuttePolynomial_of_infinite_vertexSet (G := noEdge (Set.univ : Set ℕ) ℕ) Set.infinite_univ

/-- Infinitely many loops at one vertex: the polynomial is `0` by convention. -/
theorem tuttePolynomial_infinitely_many_loops :
    (bouquet (0 : ℕ) (Set.univ : Set ℕ)).tuttePolynomialB = 0 :=
  tuttePolynomial_of_infinite_edgeSet (G := bouquet (0 : ℕ) (Set.univ : Set ℕ)) Set.infinite_univ

/-- A graph with infinitely many vertices has Tutte polynomial `0`. -/
theorem tuttePolynomial_infinite_vertices (G : Graph α β) (hV : V(G).Infinite) :
    G.tuttePolynomialB = 0 :=
  tuttePolynomial_of_infinite_vertexSet hV

/-- A graph with infinitely many edges has Tutte polynomial `0`. -/
theorem tuttePolynomial_infinite_edges (G : Graph α β) (hE : E(G).Infinite) :
    G.tuttePolynomialB = 0 :=
  tuttePolynomial_of_infinite_edgeSet hE

end Graph.TutteSanity
