import Canon.Jacobi.TreeMap
import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.Algebra.Lie.TensorBracket
import Canon.Lemmas.GroupTheory.LieClass

/-!
# Tests for the map from tree diagrams to the free Lie algebra

The chord between the colours `i` and `j` goes to `a_i ⊗ a_j + a_j ⊗ a_i`, and the tripod whose
legs, in the cyclic order of its vertex, have the colours `a, b, c` goes to
`-(a_a ⊗ ⁅a_b, a_c⁆ + a_b ⊗ ⁅a_c, a_a⁆ + a_c ⊗ ⁅a_a, a_b⁆)`; the sign changes with the cyclic
order, and a tripod with two legs of one colour goes to zero. On three colours the value on the
tripod whose vertex sees the colours `1, 2, 0`, which on three strands is the commutator of the
chords `0 — 1` and `1 — 2`, is the value of the Milnor map on the commutators
`[x_2, x_1], [x_0, x_2], [x_1, x_0]`, the longitudes modulo `F_3` of the braid whose closure is
the Borromean rings. The tree with two trivalent vertices goes to a sum
of four nested brackets, and the values on the three such trees on four colours add up to zero
by the Jacobi identity. Diagrams with a cycle, the empty diagram and two disjoint struts go to
zero, so the span of the diagrams with a cycle lies in the kernel, while the chord between two
colours and the tripod on three colours do not. The part of degree `n` goes into `D_n(H)`.
-/

namespace Jacobi

namespace TreeMapTest

open SmallDiagram TangleDiagram TangleSpace FreeLieAlgebra TensorProduct

variable (k : Type*) [CommRing k] (m : ℕ)

section values

/-- The chord between the colours `i` and `j` goes to `a_i ⊗ a_j + a_j ⊗ a_i`: each leg sees the
other one. -/
theorem treeMap_strandChord (i j : Fin m) :
    treeMap k m (of k _ (strandChord i j)) =
      Finsupp.single i (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k j +
        Finsupp.single j (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k i :=
  Jacobi.treeMap_strandChord k m i j

/-- The tripod whose legs in the slots `0, 1, 2` of its vertex have the colours `a, b, c` goes to
`-(a_a ⊗ ⁅a_b, a_c⁆ + a_b ⊗ ⁅a_c, a_a⁆ + a_c ⊗ ⁅a_a, a_b⁆)`. -/
theorem treeMap_strandTripod (a b c : Fin m) :
    treeMap k m (of k _ (strandTripod a b c)) =
      -(Finsupp.single a (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k c⁆ +
        Finsupp.single b (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k a⁆ +
          Finsupp.single c (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆) :=
  Jacobi.treeMap_strandTripod k m a b c

/-- On three colours, the tripod whose vertex sees the colours `1, 2, 0` in its cyclic order,
which on three strands is the chord `0 — 1` times the chord `1 — 2` minus the product in the
other order, goes to `-(a_0 ⊗ ⁅a_1, a_2⁆ + a_1 ⊗ ⁅a_2, a_0⁆ + a_2 ⊗ ⁅a_0, a_1⁆)`. -/
theorem treeMap_strandTripod_one_two_zero :
    treeMap k 3 (of k _ (strandTripod 1 2 0)) =
      -(Finsupp.single (0 : Fin 3) (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k (1 : Fin 3), FreeLieAlgebra.of k (2 : Fin 3)⁆ +
          Finsupp.single (1 : Fin 3) (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k (2 : Fin 3), FreeLieAlgebra.of k (0 : Fin 3)⁆ +
        Finsupp.single (2 : Fin 3) (1 : k) ⊗ₜ[k]
          ⁅FreeLieAlgebra.of k (0 : Fin 3), FreeLieAlgebra.of k (1 : Fin 3)⁆) := by
  rw [treeMap_strandTripod]
  abel

/-- Reversing the cyclic order at the vertex of a tripod changes the sign. -/
theorem treeMap_strandTripod_swap (a b c : Fin m) :
    treeMap k m (of k _ (strandTripod a c b)) = - treeMap k m (of k _ (strandTripod a b c)) := by
  rw [treeMap_strandTripod, treeMap_strandTripod,
    ← lie_skew (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k c),
    ← lie_skew (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k a),
    ← lie_skew (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k b), tmul_neg, tmul_neg, tmul_neg]
  abel

/-- Turning the legs of a tripod one step in the cyclic order of its vertex does not change the
value. -/
theorem treeMap_strandTripod_rotate (a b c : Fin m) :
    treeMap k m (of k _ (strandTripod a b c)) = treeMap k m (of k _ (strandTripod b c a)) := by
  rw [treeMap_strandTripod, treeMap_strandTripod, add_rotate]

/-- A tripod with two legs of the same colour goes to zero. -/
theorem treeMap_strandTripod_same (a b : Fin m) :
    treeMap k m (of k _ (strandTripod a a b)) = 0 := by
  rw [treeMap_strandTripod, lie_self, tmul_zero, add_zero, ← tmul_add,
    ← lie_skew (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k b), neg_add_cancel, tmul_zero]
  abel

/-- A tripod whose three legs have the same colour goes to zero. -/
theorem treeMap_strandTripod_self (a : Fin m) :
    treeMap k m (of k _ (strandTripod a a a)) = 0 :=
  treeMap_strandTripod_same k m a a

/-- Both sides of the comparison with Milnor's invariants in degree two. On three colours, the
value on the tripod whose vertex sees the colours `1, 2, 0` in its cyclic order is the value of
the Milnor map on the commutators `[x_2, x_1], [x_0, x_2], [x_1, x_0]` of the meridians, with
`[g, h] = g h g⁻¹ h⁻¹`: the longitudes modulo `F_3` of the pure braid that is the commutator of
the full twists of the strings `0, 1` and `1, 2`, whose closure is the Borromean rings. -/
theorem treeMap_strandTripod_eq_milnorMap (K : Type*) [Field K] [CharZero K] :
    treeMap K 3 (of K _ (strandTripod 1 2 0)) =
      FreeGroup.milnorMap K 2 ![FreeGroup.of (2 : Fin 3) * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ *
          (FreeGroup.of 1)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹] := by
  rw [treeMap_strandTripod_one_two_zero]
  simp only [FreeGroup.milnorMap, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ((FreeGroup.leadsIn_of (R := K) (2 : Fin 3)).commutator
      (FreeGroup.leadsIn_of (1 : Fin 3))).lieClass_eq,
    ((FreeGroup.leadsIn_of (R := K) (0 : Fin 3)).commutator
      (FreeGroup.leadsIn_of (2 : Fin 3))).lieClass_eq,
    ((FreeGroup.leadsIn_of (R := K) (1 : Fin 3)).commutator
      (FreeGroup.leadsIn_of (0 : Fin 3))).lieClass_eq]
  rw [← lie_skew (FreeLieAlgebra.of K (1 : Fin 3)) (FreeLieAlgebra.of K (2 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (2 : Fin 3)) (FreeLieAlgebra.of K (0 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (0 : Fin 3)) (FreeLieAlgebra.of K (1 : Fin 3)),
    TensorProduct.tmul_neg, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
  abel

/-- The tree with two trivalent vertices joined by an edge, the first with legs of the colours
`a, b` and the second with legs of the colours `c, d`, in the cyclic orders edge, `a`, `b` and
edge, `c`, `d`: each leg sees the nested bracket of the three others, read from it. -/
theorem treeMap_strandHTree (a b c d : Fin m) :
    treeMap k m (of k _ (strandHTree a b c d)) =
      Finsupp.single a (1 : k) ⊗ₜ[k]
          ⁅FreeLieAlgebra.of k b, ⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k d⁆⁆ +
        Finsupp.single b (1 : k) ⊗ₜ[k]
          ⁅⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k d⁆, FreeLieAlgebra.of k a⁆ +
        Finsupp.single c (1 : k) ⊗ₜ[k]
          ⁅FreeLieAlgebra.of k d, ⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆⁆ +
        Finsupp.single d (1 : k) ⊗ₜ[k]
          ⁅⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆, FreeLieAlgebra.of k c⁆ := by
  have e : ∀ x y z : FreeLieAlgebra k (Fin m), ⁅⁅x, y⁆, z⁆ = ⁅z, ⁅y, x⁆⁆ := fun x y z => by
    rw [← lie_skew z, ← lie_skew y x, neg_lie, neg_neg]
  rw [treeMap, lift_of, if_pos (strandHTree_isTree a b c d), strandHTree_treeTensor,
    e (FreeLieAlgebra.of k d) (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k b),
    ← e (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k d) (FreeLieAlgebra.of k a),
    e (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k d),
    ← e (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k c)]

/-- The values on the three trees with two trivalent vertices that pair the legs of the colours
`a, b, c, d` as `ab | cd`, `bc | ad` and `ca | bd` add up to zero, as the IHX relation between
these trees requires: each of the four coefficients vanishes by the Jacobi identity. -/
theorem treeMap_strandHTree_add_add (a b c d : Fin m) :
    treeMap k m (of k _ (strandHTree a b c d)) + treeMap k m (of k _ (strandHTree b c a d)) +
      treeMap k m (of k _ (strandHTree c a b d)) = 0 := by
  have e : ∀ x y z : FreeLieAlgebra k (Fin m), ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅⁅x, z⁆, y⁆ = 0 :=
    fun x y z => by
      rw [lie_lie x z y, ← lie_skew z y, lie_neg]
      abel
  have e' : ∀ x y z : FreeLieAlgebra k (Fin m), ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 :=
    fun x y z => by
      have h := lie_jacobi x y z
      rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆, ← lie_skew z ⁅x, y⁆] at h
      calc ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆
          = -(-⁅⁅y, z⁆, x⁆ + -⁅⁅z, x⁆, y⁆ + -⁅⁅x, y⁆, z⁆) := by abel
        _ = 0 := by rw [h, neg_zero]
  rw [treeMap_strandHTree, treeMap_strandHTree, treeMap_strandHTree]
  have h : ∀ (x : Fin m) (u v w : FreeLieAlgebra k (Fin m)), u + v + w = 0 →
      Finsupp.single x (1 : k) ⊗ₜ[k] u + Finsupp.single x (1 : k) ⊗ₜ[k] v +
        Finsupp.single x (1 : k) ⊗ₜ[k] w = 0 := fun x u v w huvw => by
    rw [← tmul_add, ← tmul_add, huvw, tmul_zero]
  have ha := h a _ _ _ (e (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k d))
  have hb := h b _ _ _ (e (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k d))
  have hc := h c _ _ _ (e (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k d))
  have hd := h d _ _ _ (e' (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k c))
  calc _ = (Finsupp.single a (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k b, ⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k d⁆⁆ +
          Finsupp.single a (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k d, ⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k c⁆⁆ +
          Finsupp.single a (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k d⁆, FreeLieAlgebra.of k c⁆) +
        (Finsupp.single b (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k c, ⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k d⁆⁆ +
          Finsupp.single b (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k d, ⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k a⁆⁆ +
          Finsupp.single b (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k d⁆, FreeLieAlgebra.of k a⁆) +
        (Finsupp.single c (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k a, ⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k d⁆⁆ +
          Finsupp.single c (1 : k) ⊗ₜ[k]
            ⁅FreeLieAlgebra.of k d, ⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆⁆ +
          Finsupp.single c (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k d⁆, FreeLieAlgebra.of k b⁆) +
        (Finsupp.single d (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆, FreeLieAlgebra.of k c⁆ +
          Finsupp.single d (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k c⁆, FreeLieAlgebra.of k a⁆ +
          Finsupp.single d (1 : k) ⊗ₜ[k]
            ⁅⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k a⁆, FreeLieAlgebra.of k b⁆) := by
        abel
    _ = 0 := by
        rw [ha, hb, hc, hd]
        abel

end values

section kernel

/-- A diagram that is not a tree goes to zero. -/
theorem treeMap_of_not_isTree {D : TangleDiagram (Fin m)} (h : ¬ D.IsTree) :
    treeMap k m (of k _ D) = 0 :=
  Jacobi.treeMap_of_not_isTree k m h

/-- A diagram with a cycle goes to zero. -/
theorem treeMap_of_hasCycle {D : TangleDiagram (Fin m)} (h : D.graph.HasCycle) :
    treeMap k m (of k _ D) = 0 :=
  Jacobi.treeMap_of_hasCycle k m h

/-- The span of the classes of the diagrams with a cycle lies in the kernel. -/
theorem cyclePart_le_ker_treeMap :
    cyclePart k (fun _ : Fin m => SiteKind.asterisk) ≤ LinearMap.ker (treeMap k m) :=
  Jacobi.cyclePart_le_ker_treeMap k m

/-- The value depends only on the class modulo the diagrams with a cycle: the map is defined on
the tree-reduced part of the space of diagrams. -/
theorem treeMap_eq_of_sub_mem_cyclePart
    {x y : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (h : x - y ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :
    treeMap k m x = treeMap k m y :=
  Jacobi.treeMap_eq_of_sub_mem_cyclePart k m h

/-- The lollipop, a loop at a trivalent vertex that carries one leg, goes to zero. -/
theorem treeMap_lollipop (a : Fin m) : treeMap k m (of k _ (lollipop a)) = 0 :=
  treeMap_of_hasCycle k m (lollipop_hasCycle a)

/-- The double edge, two trivalent vertices joined by two edges, each with one leg, goes to
zero. -/
theorem treeMap_doubleEdge (a b : Fin m) : treeMap k m (of k _ (doubleEdge a b)) = 0 :=
  treeMap_of_hasCycle k m (doubleEdge_hasCycle a b)

/-- The empty diagram goes to zero. -/
theorem treeMap_of_isEmpty (D : TangleDiagram (Fin m)) [IsEmpty D.V] [IsEmpty D.L] :
    treeMap k m (of k _ D) = 0 :=
  treeMap_of_not_isTree k m (not_isTree_of_isEmpty D)

/-- Two disjoint struts, a forest that is not connected, go to zero. -/
theorem treeMap_twoStruts : treeMap k 3 (of k _ twoStruts) = 0 :=
  treeMap_of_not_isTree k 3 not_isTree_twoStruts

/-- The chord between two different colours does not go to zero. -/
theorem treeMap_strandChord_ne_zero [Nontrivial k] {i j : Fin m} (hij : i ≠ j) :
    treeMap k m (of k _ (strandChord i j)) ≠ 0 := by
  intro h
  have h1 := congrArg (tensorCoord k (Fin m) i) h
  rw [treeMap_strandChord, map_add, tensorCoord_single_tmul_self,
    tensorCoord_single_tmul_of_ne hij.symm, add_zero, map_zero] at h1
  exact of_ne_zero j h1

/-- The tripod on three different colours does not go to zero. -/
theorem treeMap_strandTripod_ne_zero [Nontrivial k] {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : treeMap k m (of k _ (strandTripod a b c)) ≠ 0 := by
  intro h
  have h1 := congrArg (tensorCoord k (Fin m) a) h
  rw [treeMap, lift_of, if_pos (strandTripod_isTree a b c), strandTripod_treeTensor, map_add,
    map_add, tensorCoord_single_tmul_self, tensorCoord_single_tmul_of_ne hab.symm,
    tensorCoord_single_tmul_of_ne hac.symm, add_zero, add_zero, map_zero] at h1
  exact lie_of_of_ne_zero hbc.symm h1

/-- The chord between two different colours and the chord with both ends of one colour have
different values: `a_i ⊗ a_j + a_j ⊗ a_i` and `2 a_i ⊗ a_i`. -/
theorem treeMap_strandChord_ne_strandChord_self [Nontrivial k] {i j : Fin m} (hij : i ≠ j) :
    treeMap k m (of k _ (strandChord i j)) ≠ treeMap k m (of k _ (strandChord i i)) := by
  intro h
  have h1 := congrArg (tensorCoord k (Fin m) j) h
  rw [treeMap_strandChord, treeMap_strandChord, map_add, map_add, tensorCoord_single_tmul_self,
    tensorCoord_single_tmul_of_ne hij, tensorCoord_single_tmul_of_ne hij, zero_add,
    zero_add] at h1
  exact of_ne_zero i h1

end kernel

section degree

/-- The value on a diagram with `n + 1` legs lies in `D_n(H)`, the kernel of the bracket
`H ⊗ L_n(H) → L_{n+1}(H)`. -/
theorem treeMap_of_mem_bracketKernel (D : TangleDiagram (Fin m)) :
    treeMap k m (of k _ D) ∈ bracketKernelB k (Fin m) (Fintype.card D.L - 1) := by
  rw [treeMap, lift_of]
  split_ifs with h
  · exact treeTensor_mem_bracketKernel k h
  · exact Submodule.zero_mem _

/-- The part of degree `n` of the space of diagrams goes into `D_n(H)`: a tree of degree `n`
has `n + 1` legs. -/
theorem treeMap_mem_bracketKernel_of_mem_degreePart {n : ℕ}
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)} (hx : x ∈ degreePart k _ n) :
    treeMap k m x ∈ bracketKernelB k (Fin m) n := by
  refine Submodule.span_induction (p := fun x _ => treeMap k m x ∈ bracketKernelB k (Fin m) n)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, rfl, rfl⟩
    rw [treeMap, lift_of]
    split_ifs with h
    · exact treeTensor_mem_bracketKernel_degree k h
    · exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- The value on a chord lies in `D_1(H)`. -/
theorem treeMap_strandChord_mem_bracketKernel (i j : Fin m) :
    treeMap k m (of k _ (strandChord i j)) ∈ bracketKernelB k (Fin m) 1 :=
  treeMap_of_mem_bracketKernel k m (strandChord i j)

/-- The value on a tripod lies in `D_2(H)`. -/
theorem treeMap_strandTripod_mem_bracketKernel (a b c : Fin m) :
    treeMap k m (of k _ (strandTripod a b c)) ∈ bracketKernelB k (Fin m) 2 :=
  treeMap_of_mem_bracketKernel k m (strandTripod a b c)

end degree

end TreeMapTest

end Jacobi
