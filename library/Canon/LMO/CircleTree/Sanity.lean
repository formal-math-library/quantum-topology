import Canon.LMO.CircleTree
import Canon.LMO.Tree.Sanity
import Canon.Lemmas.LMO.CombWeights
import Canon.Lemmas.LMO.PairCode
import Canon.Lemmas.LMO.SpineEdges
import Canon.Lemmas.Jacobi.ConnSum

/-!
# Tests for the trees that replace a solid circle

The edges of the tree `T_τ` are read off its graph: the spine from the leg `0` to the last leg
through the first and third half-edges of the vertices, the leg `τ j + 1` at the second half-edge
of the vertex `j`; so the graph is the comb `LMO.tree.comb τ` of the general construction. The
trees `T_τ` with at most two trivalent vertices are computed: the strut, the tripod with its
anticlockwise orientation, and the two trees with four legs, which the weight system of the cross
product tells apart, so that they are linearly independent. Reversing the legs of `T_τ` gives the
tree of the conjugate permutation with a sign for each vertex, every `T_τ` is `T_id` with its
hanging legs renamed by `τ`, and every `T_τ` is a connected graph.

The elements `T_2`, `T_3` and `T_4` have the values in the source's figure, `T_m` is the element
`LMO.tree` of the general construction, it changes by `(-1)^m` when its legs are reversed, it is
invariant under rotating its legs, and exchanging two neighbouring legs changes it by `T_{m-1}`
with one more trivalent vertex.

The element `T` on a group of legs is `T_j` on the legs `0, …, j - 1` and vanishes on fewer than
two legs, and the recursion over the group of the least point gives the element `LMO.forest` of
the general construction. The element `T_m^n` vanishes for `m < 2n`, `T_m^1` is `T_m`, `T_4^2` is
the sum of the three ways of joining four legs in pairs, and in general the number of terms of
`T_m^n` without trivalent vertices is the number of ways of dividing `2n` legs into pairs. It is
invariant under rotating its legs and satisfies the relation of exchanging two neighbouring legs.
-/

noncomputable section

namespace LMO

namespace CircleTreeSanity

open Jacobi

open tree forest

/-! ### The trees `T_τ` -/

/-- Value (the spine). In the tree `T_τ` the leg `0` is joined to the first half-edge of the
vertex `0`, the third half-edge of a vertex to the first half-edge of the next one, and the third
half-edge of the last vertex to the leg `k + 1`. -/
theorem graph_pair_spine {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (∀ hk : 0 < k, (spineTree.graph τ).pair (Sum.inr 0) = Sum.inl (⟨0, hk⟩, 0)) ∧
      (∀ (j : Fin k) (h : (j : ℕ) + 1 < k),
        (spineTree.graph τ).pair (Sum.inl (j, 2)) = Sum.inl (⟨j + 1, h⟩, 0)) ∧
      ∀ j : Fin k, (j : ℕ) + 1 = k →
        (spineTree.graph τ).pair (Sum.inl (j, 2)) = Sum.inr (Fin.last (k + 1)) := by
  refine ⟨fun hk => ?_, fun j h => ?_, fun j h => ?_⟩
  · have h0 : (spineTree.graph τ).pair (spineTree.ends τ (Sum.inl 0, false)) =
        spineTree.ends τ (Sum.inl 0, true) := spineTree.graph_pair_ends τ (Sum.inl 0) false
    have e1 : spineTree.ends τ (Sum.inl 0, false) = Sum.inr 0 := by simp [spineTree.ends]
    have e2 : spineTree.ends τ (Sum.inl 0, true) = Sum.inl (⟨0, hk⟩, 0) := by
      simp [spineTree.ends, hk]
    rwa [e1, e2] at h0
  · have h1 : (spineTree.graph τ).pair (spineTree.ends τ (Sum.inl j.succ, false)) =
        spineTree.ends τ (Sum.inl j.succ, true) :=
      spineTree.graph_pair_ends τ (Sum.inl j.succ) false
    have e1 : spineTree.ends τ (Sum.inl j.succ, false) = Sum.inl (j, 2) := by
      simp [spineTree.ends]
    have e2 : spineTree.ends τ (Sum.inl j.succ, true) = Sum.inl (⟨j + 1, h⟩, 0) := by
      simp [spineTree.ends, h]
    rwa [e1, e2] at h1
  · have h1 : (spineTree.graph τ).pair (spineTree.ends τ (Sum.inl j.succ, false)) =
        spineTree.ends τ (Sum.inl j.succ, true) :=
      spineTree.graph_pair_ends τ (Sum.inl j.succ) false
    have e1 : spineTree.ends τ (Sum.inl j.succ, false) = Sum.inl (j, 2) := by
      simp [spineTree.ends]
    have e2 : spineTree.ends τ (Sum.inl j.succ, true) = Sum.inr (Fin.last (k + 1)) := by
      simp [spineTree.ends, h]
    rwa [e1, e2] at h1

/-- Value (the hanging legs). In the tree `T_τ` the leg `τ j + 1` hangs from the second
half-edge of the vertex `j`, between the spine towards the leg `0` and the spine towards the
last leg. -/
theorem graph_pair_hanging {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    (spineTree.graph τ).pair (Sum.inl (j, 1)) = Sum.inr (τ j).castSucc.succ :=
  spineTree.graph_pair_ends τ (Sum.inr j) false

/-- Property. The graph of `T_τ` is the tree `LMO.tree.comb τ` of the general construction. -/
theorem graph_eq_comb {k : ℕ} (τ : Equiv.Perm (Fin k)) : spineTree.graph τ = comb τ :=
  comb_eq_of_pair τ (fun i => spineTree.graph_pair_ends τ (Sum.inl i) false)
    (fun j => spineTree.graph_pair_ends τ (Sum.inr j) false)

/-- Property. The element `T_τ` is the class of the tree `LMO.tree.comb τ` of the general
construction. -/
theorem spineTree_eq_cls_comb {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    spineTree τ = (comb τ).cls ℂ := by
  rw [spineTree, graph_eq_comb]

/-- Example. For two legs the tree `T_τ`, of the permutation of no points, is the strut: one
edge joining the legs `0` and `1`. -/
theorem spineTree_zero : spineTree (1 : Equiv.Perm (Fin 0)) = strut.cls ℂ :=
  congrArg (fun D : Diagram (Fin 0) (Fin 2) => D.cls ℂ) (eq_strut _)

/-- Example. For three legs the tree `T_τ` is the tripod: one trivalent vertex, with the legs
`0, 1, 2` in this cyclic order. -/
theorem spineTree_one : spineTree (1 : Equiv.Perm (Fin 1)) = Diagram.tripod.cls ℂ :=
  congrArg (fun D : Diagram (Fin 1) (Fin 3) => D.cls ℂ) ((graph_eq_comb 1).trans comb_one)

/-- Value (the orientation). With the legs coloured `0, 1, 2`, the weight of the tree `T_τ` with
three legs for the Lie algebra of the cross product is `1`: the cyclic order at its vertex is
spine towards `0`, hanging leg, spine towards `2`. The opposite orientation would give `-1`. -/
theorem epsilonWeight_spineTree_one :
    Space.epsilonWeight ℂ (fun i : Fin 3 => i) (spineTree (1 : Equiv.Perm (Fin 1))) = 1 := by
  rw [spineTree_one, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod,
    epsilonInt_zero_one_two]
  norm_num

/-- Value. With the legs coloured `0, 1, 0, 1`, the weight of the tree of the identity of two
points is `1`. -/
theorem epsilonWeight_spineTree_two_one :
    Space.epsilonWeight ℂ ![0, 1, 0, 1] (spineTree (1 : Equiv.Perm (Fin 2))) = 1 := by
  rw [spineTree_eq_cls_comb, Space.epsilonWeight_cls, stateSum_comb_two_one]
  norm_num

/-- Value. With the legs coloured `0, 1, 0, 1`, the weight of the tree of the transposition of
two points is `0`: the leg `2` hangs from its first vertex, next to the leg `0` of the same
colour. -/
theorem epsilonWeight_spineTree_two_swap :
    Space.epsilonWeight ℂ ![0, 1, 0, 1] (spineTree (Equiv.swap (0 : Fin 2) 1)) = 0 := by
  rw [spineTree_eq_cls_comb, Space.epsilonWeight_cls, stateSum_comb_two_swap]
  norm_num

/-- Value. With the legs coloured `0, 0, 1, 1`, the weight of the tree of the identity of two
points is `0`: the legs `0` and `1` at its first vertex have the same colour. -/
theorem epsilonWeight_spineTree_two_one' :
    Space.epsilonWeight ℂ ![0, 0, 1, 1] (spineTree (1 : Equiv.Perm (Fin 2))) = 0 := by
  rw [spineTree_eq_cls_comb, Space.epsilonWeight_cls, stateSum_comb_two_one']
  norm_num

/-- Value. With the legs coloured `0, 0, 1, 1`, the weight of the tree of the transposition of
two points is `1`. -/
theorem epsilonWeight_spineTree_two_swap' :
    Space.epsilonWeight ℂ ![0, 0, 1, 1] (spineTree (Equiv.swap (0 : Fin 2) 1)) = 1 := by
  rw [spineTree_eq_cls_comb, Space.epsilonWeight_cls, stateSum_comb_two_swap']
  norm_num

/-- Property (Lemma 2.1 of the source for four legs). The two trees `T_τ` with four legs are
linearly independent: the permutation decides which leg hangs from which vertex, and the two
weights above tell the two trees apart. -/
theorem linearIndependent_spineTree_two :
    LinearIndependent ℂ ![spineTree (1 : Equiv.Perm (Fin 2)),
      spineTree (Equiv.swap (0 : Fin 2) 1)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (Space.epsilonWeight ℂ ![0, 1, 0, 1]) h
  have h2 := congrArg (Space.epsilonWeight ℂ ![0, 0, 1, 1]) h
  simp only [map_add, map_smul, map_zero, epsilonWeight_spineTree_two_one,
    epsilonWeight_spineTree_two_swap, epsilonWeight_spineTree_two_one',
    epsilonWeight_spineTree_two_swap', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    at h1 h2
  exact ⟨h1, h2⟩

/-- Property. The tree `T_τ` with three legs does not vanish. -/
theorem spineTree_one_ne_zero : spineTree (1 : Equiv.Perm (Fin 1)) ≠ 0 := by
  rw [spineTree_one]
  exact Jacobi.cls_tripod_ne_zero ℂ

/-- Property. The tree `T_τ` is the tree of the identity with its hanging legs renamed by `τ`:
the leg `j + 1`, which hangs from the `j`-th vertex of the tree of the identity, becomes the leg
`τ j + 1`, and the legs `0` and `k + 1` at the ends of the spine stay. -/
theorem spineTree_eq_relabelLegs {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    spineTree τ = Space.relabelLegs ℂ (τ.viaFintypeEmbedding (hangEmb k))
      (spineTree (1 : Equiv.Perm (Fin k))) := by
  rw [spineTree_eq_cls_comb, spineTree_eq_cls_comb, Space.relabelLegs_cls,
    ← comb_eq_relabelLegs]

/-- Property (proof of Lemma 2.3 of the source). Reversing the order of the legs, so that the
spine runs from the leg `k + 1` to the leg `0`, carries `T_τ` to the tree of `τ` conjugated by the
inversion of `k` points, with a sign for each of the `k` trivalent vertices. -/
theorem spineTree_rev {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Space.relabelLegs ℂ Fin.revPerm (spineTree τ) =
      (-1 : ℂ) ^ k • spineTree (Fin.revPerm * τ * Fin.revPerm) := by
  rw [spineTree_eq_cls_comb, spineTree_eq_cls_comb]
  exact relabelLegs_rev_comb ℂ τ

/-- Property. Every tree `T_τ` lies in the connected part of the space of diagrams: its graph
is connected. -/
theorem spineTree_mem_connSubmodule {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    spineTree τ ∈ connSubmodule ℂ (Fin (k + 2)) := by
  rw [spineTree_eq_cls_comb]
  exact Diagram.cls_mem_connSubmodule (comb_connected τ)

/-! ### The element `T_m` -/

/-- Property. The element `T_m` is the element `LMO.tree` of the general construction, taken with
complex coefficients. -/
theorem circleTree_eq_tree (k : ℕ) : circleTree k = tree ℂ k := by
  rw [tree_complex]
  unfold circleTree
  simp only [spineTree_eq_cls_comb]

/-- Value. `T_2` is the strut, the edge joining its two legs. -/
theorem circleTree_zero : circleTree 0 = strut.cls ℂ := by
  rw [circleTree_eq_tree, tree_zero]
  exact congrArg (fun D : Diagram (Fin 0) (Fin 2) => D.cls ℂ) (eq_strut _)

/-- Value. `T_3` is one half of the tripod. -/
theorem circleTree_one : circleTree 1 = (1 / 2 : ℂ) • Diagram.tripod.cls ℂ := by
  rw [circleTree_eq_tree, tree_one]
  congr 1
  simp

/-- Value. `T_4` is one third of the tree of the identity minus one sixth of the tree of the
transposition, which has one descent. -/
theorem circleTree_two :
    circleTree 2 = (1 / 3 : ℂ) • spineTree (1 : Equiv.Perm (Fin 2)) -
      (1 / 6 : ℂ) • spineTree (Equiv.swap (0 : Fin 2) 1) := by
  rw [circleTree_eq_tree, tree_two, spineTree_eq_cls_comb, spineTree_eq_cls_comb]
  congr 2 <;> simp

/-- Value. The weight of `T_3`, with the legs coloured `0, 1, 2`, for the Lie algebra of the
cross product is `1/2`. -/
theorem epsilonWeight_circleTree_one :
    Space.epsilonWeight ℂ (fun i : Fin 3 => i) (circleTree 1) = 1 / 2 := by
  rw [circleTree_one, map_smul, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod,
    epsilonInt_zero_one_two]
  norm_num

/-- Value. The weights of `T_4` with the legs coloured `0, 1, 0, 1` and `0, 0, 1, 1` are `1/3`
and `-1/6`: the coefficients of its two trees, the second with the sign of one descent. -/
theorem epsilonWeight_circleTree_two :
    Space.epsilonWeight ℂ ![0, 1, 0, 1] (circleTree 2) = 1 / 3 ∧
      Space.epsilonWeight ℂ ![0, 0, 1, 1] (circleTree 2) = -1 / 6 := by
  rw [circleTree_two]
  simp only [map_sub, map_smul, epsilonWeight_spineTree_two_one,
    epsilonWeight_spineTree_two_swap, epsilonWeight_spineTree_two_one',
    epsilonWeight_spineTree_two_swap', smul_eq_mul]
  constructor <;> norm_num

/-- Property. The element `T_3` does not vanish. -/
theorem circleTree_one_ne_zero : circleTree 1 ≠ 0 := by
  intro h
  have h1 := epsilonWeight_circleTree_one
  rw [h, map_zero] at h1
  norm_num at h1

/-- Property (Lemma 2.3 of the source). Reversing the order of the legs of `T_m` multiplies it
by `(-1)^m`. -/
theorem circleTree_rev (k : ℕ) :
    Space.relabelLegs ℂ Fin.revPerm (circleTree k) = (-1 : ℂ) ^ k • circleTree k := by
  rw [circleTree_eq_tree]
  exact relabelLegs_rev_tree ℂ k

/-- Property (Proposition 2.6 of the source). The element `T_m` is invariant under rotating its
legs, as a solid circle carrying the legs is: the leg `i` is renamed `i + 1`, and the last leg
becomes the leg `0`. -/
theorem circleTree_rotate (k : ℕ) :
    Space.relabelLegs ℂ (finRotate (k + 2)) (circleTree k) = circleTree k := by
  rw [circleTree_eq_tree]
  exact relabelLegs_finRotate_tree ℂ k

/-- Property (Proposition 2.7 of the source). The difference between `T_{m+1}` and the same
element with its neighbouring legs `j` and `j + 1` exchanged is `T_m` with one more trivalent
vertex: a fork grafted at the leg `j` of `T_m`, whose two prongs are the legs `j` and `j + 1` of
the result. This is the relation STU for a solid circle carrying the legs. -/
theorem circleTree_sub_swap (k : ℕ) (j : Fin (k + 2)) :
    circleTree (k + 1) -
        Space.relabelLegs ℂ (Equiv.swap j.castSucc j.succ) (circleTree (k + 1)) =
      Space.relabelLegs ℂ (graftEquiv j.castSucc) (Space.graft ℂ j (circleTree k)) := by
  rw [circleTree_eq_tree, circleTree_eq_tree]
  exact LMO.tree_sub_swap ℂ k j

/-- Property. The element `T_m` lies in the connected part of the space of diagrams: all its
terms are trees. -/
theorem circleTree_mem_connSubmodule (k : ℕ) : circleTree k ∈ connSubmodule ℂ (Fin (k + 2)) :=
  Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (spineTree_mem_connSubmodule τ)

/-! ### The elements `T_m^n` -/

/-- Property. The element `T` on a group of legs is the element `LMO.forest.treeOn` of the
general construction, with complex coefficients. -/
theorem treeOn_eq_treeOn (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β] :
    circleForest.treeOn β = treeOn ℂ β := by
  unfold circleForest.treeOn treeOn
  simp only [circleTree_eq_tree]

/-- Value. On the legs `0, …, k + 1` in their usual order the element `T` is `T_{k+2}`. -/
theorem treeOn_fin_eq (k : ℕ) : circleForest.treeOn (Fin (k + 2)) = circleTree k := by
  rw [treeOn_eq_treeOn, treeOn_fin, circleTree_eq_tree]

/-- Value. A group of fewer than two legs carries no element `T`: the value is zero. -/
theorem treeOn_eq_zero (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β]
    (h : Fintype.card β < 2) : circleForest.treeOn β = 0 := by
  unfold circleForest.treeOn
  rw [dif_neg (by omega)]

/-- Property. On every finite ordered set of legs the recursion over the group of the least
point gives the element `LMO.forest` of the general construction, with complex coefficients. -/
theorem on_eq_forest (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    circleForest.on n α = forest ℂ n α := by
  have h := forest_eq_of_rec ℂ 1 (fun β => circleForest.treeOn β)
    (fun n α => circleForest.on n α)
    (fun β _ _ _ => by rw [one_pow, one_smul, treeOn_eq_treeOn]) (fun α _ _ _ => rfl)
    (fun n α _ _ _ => rfl) n α
  rw [one_pow, one_smul] at h
  exact h

/-- Property. The element `T_m^n` is the element `LMO.forest` of the general construction on the
legs `0, …, m - 1` in their usual order, with complex coefficients. -/
theorem circleForest_eq_forest (n m : ℕ) : circleForest n m = forest ℂ n (Fin m) :=
  on_eq_forest n (Fin m)

/-- Property. `T_m^n` vanishes when `m < 2n`: every group needs two legs. -/
theorem circleForest_eq_zero (n m : ℕ) (h : m < 2 * n) : circleForest n m = 0 := by
  rw [circleForest_eq_forest]
  exact forest_eq_zero ℂ n (Fin m) (by rwa [Fintype.card_fin])

/-- Property. With one group, `T_m^1` is `T_m`. -/
theorem circleForest_one (k : ℕ) : circleForest 1 (k + 2) = circleTree k := by
  rw [circleTree_eq_tree, circleForest_eq_forest, forest_one, treeOn_fin]

/-- Value. `T_4^2` is the sum of the three ways of joining the four legs in pairs by two edges:
`01|23`, `02|13` and `03|12`, each once. -/
theorem circleForest_two_four :
    circleForest 2 4 =
      (chords ![1, 0, 3, 2] (by decide) (by decide)).cls ℂ +
        (chords ![2, 3, 0, 1] (by decide) (by decide)).cls ℂ +
        (chords ![3, 2, 1, 0] (by decide) (by decide)).cls ℂ :=
  (circleForest_eq_forest 2 4).trans (forest_two_four ℂ)

/-- Value. The weight of `T_3^1`, with the legs coloured `0, 1, 2`, for the Lie algebra of the
cross product is `1/2`: the legs of a group are taken in increasing order. -/
theorem epsilonWeight_circleForest_one_three :
    Space.epsilonWeight ℂ (fun i : Fin 3 => i) (circleForest 1 3) = 1 / 2 := by
  rw [circleForest_one 1]
  exact epsilonWeight_circleTree_one

/-- Value. The number of terms of `T_m^n` without trivalent vertices is the number of ways of
dividing the legs into `n` pairs when `m = 2n`, and there is none otherwise: the groups are not
ordered among themselves. -/
theorem aug_circleForest (n m : ℕ) :
    TreeSanity.aug ℂ (Fin m) (circleForest n m) =
      if m = 2 * n then (TreeSanity.matchings n : ℂ) else 0 := by
  rw [circleForest_eq_forest, TreeSanity.aug_forest, Fintype.card_fin]

/-- Value. `T_6^3` has fifteen terms without trivalent vertices, the ways of dividing six legs
into three pairs. -/
theorem aug_circleForest_three_six : TreeSanity.aug ℂ (Fin 6) (circleForest 3 6) = 15 := by
  rw [circleForest_eq_forest]
  exact TreeSanity.aug_forest_three_six ℂ

/-- Value. `T_5^2` has no term without trivalent vertices: one of its two groups has three
legs. -/
theorem aug_circleForest_two_five : TreeSanity.aug ℂ (Fin 5) (circleForest 2 5) = 0 := by
  rw [circleForest_eq_forest]
  exact TreeSanity.aug_forest_two_five ℂ

/-- Value. For no group the element is the empty graph on no legs, and zero when there is a
leg. -/
theorem circleForest_zero :
    circleForest 0 0 = (Diagram.nil (Fin 0) (Fin 0)).cls ℂ ∧ ∀ m, circleForest 0 (m + 1) = 0 :=
  ⟨(circleForest_eq_forest 0 0).trans (TreeSanity.forest_zero_empty ℂ), fun m => by
    rw [circleForest_eq_forest, forest, dif_neg (by simp)]⟩

/-- Property (Proposition 2.6 of the source, for `T_m^n`). The element `T_m^n` is invariant under
rotating its legs. -/
theorem circleForest_rotate (n m : ℕ) :
    Space.relabelLegs ℂ (finRotate m) (circleForest n m) = circleForest n m := by
  rw [circleForest_eq_forest]
  exact LMO.forest_rotate ℂ (relabelLegs_finRotate_tree ℂ) n m

/-- Property (Proposition 2.8 of the source). The difference between `T_{m+1}^n` and the same
element with its neighbouring legs `j` and `j + 1` exchanged is `T_m^n` with one more trivalent
vertex: a fork grafted at the leg `j` of `T_m^n`. -/
theorem circleForest_sub_swap (n m : ℕ) (j : Fin m) :
    circleForest n (m + 1) -
        Space.relabelLegs ℂ (Equiv.swap j.castSucc j.succ) (circleForest n (m + 1)) =
      Space.relabelLegs ℂ (graftEquiv j.castSucc) (Space.graft ℂ j (circleForest n m)) := by
  rw [circleForest_eq_forest, circleForest_eq_forest]
  exact LMO.forest_sub_swap ℂ (relabelLegs_finRotate_tree ℂ) (LMO.tree_sub_swap ℂ) n m j

end CircleTreeSanity

end LMO

end
