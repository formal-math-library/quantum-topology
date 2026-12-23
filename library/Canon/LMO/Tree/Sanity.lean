import Canon.LMO.Tree
import Canon.Jacobi.Space.Sanity
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.LMO.CombRev
import Canon.Lemmas.LMO.TreeRelations
import Canon.Lemmas.LMO.ForestRelations
import Canon.Lemmas.Jacobi.Vogel
import Canon.Lemmas.Jacobi.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the trees of Le, Murakami and Ohtsuki

The trees `T_τ` with at most two trivalent vertices are compared with the strut and the tripod,
the elements `T_2`, `T_3` and `T_4` with the values in the source's figure, and the elements
`T_m^n` are tested through the number of their terms without trivalent vertices.

The classes of the trees `T_τ` in the space of diagrams are tested as well: the inversion of
the legs carries `T_τ` to `T_τ'` with a sign for every trivalent vertex (proof of Lemma 2.3), and
for four legs the two trees `T_τ` are linearly independent and span the trees, a space of
dimension `2 = (4 - 2)!` (Lemma 2.1), with the relation IHX between them.

The relations of the source between these elements are proved: reversing the order of the legs
of `T_m` multiplies it by `(-1)^m` (Lemma 2.3), also when the last leg is kept in its place
(Lemma 2.4), `T_m` and `T_m^n` are invariant under rotating their legs (Proposition 2.6), and
exchanging two neighbouring legs changes `T_m` by `T_{m-1}`, and `T_m^n` by `T_{m-1}^n`, with one
more trivalent vertex (Lemma 2.2, Propositions 2.7 and 2.8). For `T_3` the last relation is made
explicit: `T_3` is antisymmetric in its legs, it does not vanish, and the difference is the
tripod.
-/

noncomputable section

namespace LMO

namespace TreeSanity

open Jacobi

open tree forest

/-- Example. The tree of the permutation of no points is the strut: an edge joins its two
legs. -/
theorem comb_zero_pair : (comb (1 : Equiv.Perm (Fin 0))).pair (Sum.inr 0) = Sum.inr 1 := by
  decide

/-- Example. The tree of the permutation of one point is the tripod. -/
theorem comb_one : comb (1 : Equiv.Perm (Fin 1)) = Diagram.tripod := by
  apply Diagram.ext
  decide

/-- Property. The leg `τ j + 1` hangs from the `j`-th vertex of the spine, at its middle
half-edge. -/
theorem comb_hang {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    (comb τ).pair (Sum.inl (j, 1)) = Sum.inr (τ j).castSucc.succ :=
  rfl

/-- Property. The spine starts at the leg `0`, which is joined to the first half-edge of the
first vertex. -/
theorem comb_first {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) :
    (comb τ).pair (Sum.inr 0) = Sum.inl (0, 0) := by
  change combFun τ (Sum.inr 0) = _
  rw [combFun_inr]
  simp

/-- Property. The spine ends at the last leg, which is joined to the last half-edge of the last
vertex. -/
theorem comb_last {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) :
    (comb τ).pair (Sum.inr (Fin.last (k + 2))) = Sum.inl (Fin.last k, 2) := by
  change combFun τ (Sum.inr (Fin.last (k + 2))) = _
  rw [combFun_inr]
  simp [Fin.ext_iff]

/-- Property. The spine runs from the last half-edge of each vertex to the first half-edge of
the next vertex. -/
theorem comb_spine {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) (h : (j : ℕ) + 1 < k) :
    (comb τ).pair (Sum.inl (j, 2)) = Sum.inl (⟨j + 1, h⟩, 0) := by
  change combFun τ (Sum.inl (j, 2)) = _
  rw [combFun_inl_two, dif_pos h]

/-- Property. Different permutations give different trees. -/
theorem comb_injective (k : ℕ) :
    Function.Injective (comb : Equiv.Perm (Fin k) → Diagram (Fin k) (Fin (k + 2))) := by
  intro τ σ h
  ext j
  have h1 := comb_hang τ j
  rw [h, comb_hang] at h1
  have h2 := Fin.succ_injective _ (Sum.inr_injective h1)
  exact congrArg Fin.val (Fin.castSucc_injective _ h2).symm

/-- Example. The two trees with two trivalent vertices are different graphs. -/
theorem comb_swap_ne : comb (Equiv.swap (0 : Fin 2) 1) ≠ comb 1 := fun h =>
  absurd (comb_injective 2 h) (by decide)

/-! ### The classes of the trees `T_τ` in the space of diagrams -/

/-- Property (proof of Lemma 2.3 of the source). The inversion of the legs, which renames the leg
`i` as `k + 1 - i`, carries the class of the tree `T_τ` to the class of `T_τ'` with a sign for
each of its `k` trivalent vertices, where `τ'` is `τ` conjugated by the inversion of `k`
points. -/
theorem comb_cls_rev (R : Type*) [CommRing R] {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Space.relabelLegs R Fin.revPerm ((comb τ).cls R) =
      (-1 : R) ^ k • (comb (Fin.revPerm * τ * Fin.revPerm)).cls R :=
  relabelLegs_rev_comb R τ

/-- Property (Lemma 2.1 of the source for three legs). The only tree `T_τ` with three legs, the
tripod, is not zero in the space of diagrams. -/
theorem comb_one_cls_ne_zero : (comb (1 : Equiv.Perm (Fin 1))).cls ℚ ≠ 0 := by
  rw [comb_one]
  exact SpaceSanity.tripod_cls_ne_zero

/-- Example. The class of the tree of the identity of two points is the class of the tree that
joins the legs `0, 1` at one vertex and the legs `2, 3` at the other: the two graphs differ by
turning the three half-edges of the first vertex. -/
theorem comb_two_one_cls :
    (comb (1 : Equiv.Perm (Fin 2))).cls ℚ = SpaceSanity.treeI.cls ℚ := by
  have h : comb (1 : Equiv.Perm (Fin 2)) =
      (SpaceSanity.treeI.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) *
        Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))).conj
        (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) *
          Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) := by
    apply Diagram.ext
    decide
  rw [h, SpaceSanity.cls_conj_rotate, SpaceSanity.cls_conj_rotate]

/-- Example. The class of the tree of the transposition of two points is the class of the tree
that joins the legs `0, 2` at one vertex and the legs `1, 3` at the other. -/
theorem comb_two_swap_cls :
    (comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ = SpaceSanity.treeH.cls ℚ := by
  have h : comb (Equiv.swap (0 : Fin 2) 1) =
      (SpaceSanity.treeH.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) *
        Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))).conj
        (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) *
          Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) := by
    apply Diagram.ext
    decide
  rw [h, SpaceSanity.cls_conj_rotate, SpaceSanity.cls_conj_rotate]

/-- Value (the substitution of a Lie algebra for the edges in the proof of Lemma 2.1 of the
source, here the Lie algebra of the cross product). The weight of the tree with three legs, with
the legs coloured `0, 1, 2`, is `1`: the cyclic order at its vertex is the order of its legs. -/
theorem epsilonWeight_comb_one :
    Space.epsilonWeight ℚ (fun i : Fin 3 => i) ((comb (1 : Equiv.Perm (Fin 1))).cls ℚ) = 1 := by
  rw [comb_one, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod,
    epsilonInt_zero_one_two]
  norm_num

/-- Value. With the legs coloured `0, 1, 0, 1`, the weight of the tree of the identity of two
points for the Lie algebra of the cross product is `1`. -/
theorem epsilonWeight_comb_two_one :
    Space.epsilonWeight ℚ ![0, 1, 0, 1] ((comb (1 : Equiv.Perm (Fin 2))).cls ℚ) = 1 := by
  rw [comb_two_one_cls, Space.epsilonWeight_cls, ← SpaceSanity.weight_eq_stateSum,
    SpaceSanity.weight_treeI]
  norm_num

/-- Value. With the legs coloured `0, 1, 0, 1`, the weight of the tree of the transposition of
two points is `0`: the weight tells the two trees `T_τ` with four legs apart. -/
theorem epsilonWeight_comb_two_swap :
    Space.epsilonWeight ℚ ![0, 1, 0, 1] ((comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ) = 0 := by
  rw [comb_two_swap_cls, Space.epsilonWeight_cls, ← SpaceSanity.weight_eq_stateSum,
    SpaceSanity.weight_treeH]
  norm_num

/-- Property (the relation IHX between the trees `T_τ`, the step of the proof of Lemma 2.1 of the
source). The difference of the two trees `T_τ` with four legs is the tree that joins the legs
`0, 3` at one vertex and the legs `2, 1` at the other. -/
theorem comb_two_sub :
    (comb (1 : Equiv.Perm (Fin 2))).cls ℚ - (comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ =
      SpaceSanity.treeX.cls ℚ := by
  rw [comb_two_one_cls, comb_two_swap_cls, SpaceSanity.treeI_cls, add_sub_cancel_left]

/-- Property (Lemma 2.1 of the source for four legs). The two trees `T_τ` with four legs are
linearly independent in the space of diagrams: the weights for the Lie algebra of the cross
product, for two colourings of the legs, tell them apart. -/
theorem linearIndependent_comb_two :
    LinearIndependent ℚ ![(comb (1 : Equiv.Perm (Fin 2))).cls ℚ,
      (comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [comb_two_one_cls, comb_two_swap_cls] at h
  have h1 := congrArg (SpaceSanity.weightHom ℚ ![0, 1, 0, 1]) h
  have h2 := congrArg (SpaceSanity.weightHom ℚ ![0, 0, 1, 1]) h
  simp only [map_add, map_smul, SpaceSanity.weightHom_cls, SpaceSanity.weight_treeI,
    SpaceSanity.weight_treeH, SpaceSanity.weight_treeI', SpaceSanity.weight_treeH', map_zero,
    smul_eq_mul, Int.cast_zero, Int.cast_one] at h1 h2
  constructor <;> linarith

/-- Property (Lemma 2.1 of the source for four legs). The two trees `T_τ` with four legs span
the part of the space of diagrams that is spanned by all the trees with four legs, the connected
graphs with two trivalent vertices. -/
theorem span_comb_two :
    Submodule.span ℚ {(comb (1 : Equiv.Perm (Fin 2))).cls ℚ,
      (comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ} = SpaceSanity.treeSpan := by
  rw [comb_two_one_cls, comb_two_swap_cls, SpaceSanity.treeSpan_eq]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · rw [SpaceSanity.treeI_cls]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
        (Submodule.subset_span (Or.inr rfl))
    · exact Submodule.subset_span (Or.inl rfl)
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (Or.inr rfl)
    · have hX : SpaceSanity.treeX.cls ℚ = SpaceSanity.treeI.cls ℚ - SpaceSanity.treeH.cls ℚ := by
        rw [SpaceSanity.treeI_cls, add_sub_cancel_left]
      rw [hX]
      exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
        (Submodule.subset_span (Or.inr rfl))

/-- Value (Lemma 2.1 of the source for four legs). The trees with four legs span a space of
dimension `2 = (4 - 2)!`, the number of the trees `T_τ`. -/
theorem finrank_span_comb_two :
    Module.finrank ℚ (Submodule.span ℚ {(comb (1 : Equiv.Perm (Fin 2))).cls ℚ,
      (comb (Equiv.swap (0 : Fin 2) 1)).cls ℚ}) = Nat.factorial (4 - 2) := by
  rw [span_comb_two, SpaceSanity.finrank_treeSpan]
  rfl

/-- Value. The identity has no descent. -/
theorem descents_one (k : ℕ) : descents (1 : Equiv.Perm (Fin k)) = 0 := by
  unfold descents
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j - ⟨h, hlt⟩
  simp [Fin.lt_def] at hlt

/-- Value. The transposition of two points has one descent. -/
theorem descents_swap : descents (Equiv.swap (0 : Fin 2) 1) = 1 := by decide

/-- Value. The permutation of three points that reverses their order has two descents. -/
theorem descents_rev : descents (Fin.revPerm : Equiv.Perm (Fin 3)) = 2 := by decide

variable (R : Type*) [CommRing R]

/-- The number of graphs without trivalent vertices in a combination of graphs: the linear map
that sends a graph without trivalent vertices to `1` and every other graph to `0`. -/
def aug (L : Type*) [DecidableEq L] : Space R L →ₗ[R] R :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

/-- The value of the count on a graph. -/
theorem aug_of {L : Type*} [DecidableEq L] (n : ℕ) (D : Diagram (Fin n) L) :
    aug R L (Space.of R n D) = if n = 0 then 1 else 0 :=
  Space.lift_of _ _ _ _ n D

/-- The value of the count on the class of a graph on any finite set of vertices. -/
theorem aug_cls {L : Type*} [DecidableEq L] {V : Type*} [Fintype V] (D : Diagram V L) :
    aug R L (D.cls R) = if Fintype.card V = 0 then 1 else 0 :=
  aug_of R _ _

/-- The count is multiplicative for the union. -/
theorem aug_union {L M : Type*} [DecidableEq L] [DecidableEq M] (x : Space R L)
    (y : Space R M) : aug R (L ⊕ M) (Space.union R x y) = aug R L x * aug R M y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hof m E =>
      rw [Space.union_of_of, aug_cls, aug_of, aug_of, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
    | hadd y z hy hz => simp only [map_add, hy, hz, mul_add]
    | hsmul r y hy => simp only [map_smul, hy, smul_eq_mul, mul_left_comm]
  | hadd x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_mul]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc]

/-- The count does not depend on the names of the legs. -/
theorem aug_relabelLegs {L M : Type*} [DecidableEq L] [DecidableEq M] (e : L ≃ M)
    (x : Space R L) : aug R M (Space.relabelLegs R e x) = aug R L x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D => rw [← Diagram.cls_fin, Space.relabelLegs_cls, aug_cls, aug_cls]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx]

/-- The renaming of half-edges that removes an empty second summand from a disjoint union. -/
theorem sum_nil_map {V β γ α : Type*} [IsEmpty γ] (D : Diagram V β) (e : β ⊕ γ ≃ α) :
    ((D.sum (Diagram.nil (Fin 0) γ)).relabelLegs e).relabel (Equiv.sumEmpty V (Fin 0)) =
      D.relabelLegs ((Equiv.sumEmpty β γ).symm.trans e) := by
  rw [Diagram.relabelLegs, Diagram.relabel, Diagram.map_map, Diagram.relabelLegs]
  ext y
  have hsymm : ((Diagram.legEquiv (V ⊕ Fin 0) e).trans
      (Diagram.vertexEquiv α (Equiv.sumEmpty V (Fin 0)))).symm y =
      Diagram.sumEquiv V (Fin 0) β γ (Sum.inl
        ((Diagram.legEquiv V ((Equiv.sumEmpty β γ).symm.trans e)).symm y)) := by
    rw [Equiv.symm_apply_eq]
    rcases y with ⟨v, i⟩ | a
    · rfl
    · change _ = Sum.inr (e (Sum.inl ((Equiv.sumEmpty β γ) (e.symm a))))
      rcases h : e.symm a with b | c
      · have : a = e (Sum.inl b) := by rw [← h, Equiv.apply_symm_apply]
        rw [this]
        rfl
      · exact isEmptyElim c
  rw [Diagram.map_pair, hsymm, Diagram.sum_pair_inl, Diagram.map_pair]
  rcases D.pair ((Diagram.legEquiv V ((Equiv.sumEmpty β γ).symm.trans e)).symm y) with
    ⟨v, i⟩ | l <;> rfl

/-- The empty graph is a unit for the union, on the right. -/
theorem union_nil_right {β γ α : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq α]
    [IsEmpty γ] (e : β ⊕ γ ≃ α) (x : Space R β) :
    Space.relabelLegs R e (Space.union R x ((Diagram.nil (Fin 0) γ).cls R)) =
      Space.relabelLegs R ((Equiv.sumEmpty β γ).symm.trans e) x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, Space.union_cls_cls, Space.relabelLegs_cls, Space.relabelLegs_cls,
      ← sum_nil_map, Diagram.cls_relabel]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Renaming the legs twice is renaming them once. -/
theorem relabelLegs_relabelLegs {L M N : Type*} [DecidableEq L] [DecidableEq M] [DecidableEq N]
    (e : L ≃ M) (e' : M ≃ N) (x : Space R L) :
    Space.relabelLegs R e' (Space.relabelLegs R e x) = Space.relabelLegs R (e.trans e') x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, Space.relabelLegs_cls, Space.relabelLegs_cls, Space.relabelLegs_cls]
    congr 1
    apply Diagram.ext
    intro y
    rcases y with ⟨v, i⟩ | l <;> simp [Diagram.relabelLegs, Diagram.legEquiv, Diagram.map_pair]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

variable [Algebra ℚ R]

/-- Value. `T_2` is the strut, the edge joining its two legs. -/
theorem tree_zero : tree R 0 = (comb (1 : Equiv.Perm (Fin 0))).cls R := by
  unfold tree
  rw [Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1, descents_one]
  simp

/-- Value. `T_3` is one half of the tripod. -/
theorem tree_one : tree R 1 = algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R := by
  unfold tree
  rw [Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, descents_one,
    comb_one]
  norm_num

/-- Value. `T_4` is one third of the tree of the identity minus one sixth of the tree of the
transposition. -/
theorem tree_two :
    tree R 2 = algebraMap ℚ R (1 / 3) • (comb (1 : Equiv.Perm (Fin 2))).cls R -
      algebraMap ℚ R (1 / 6) • (comb (Equiv.swap (0 : Fin 2) 1)).cls R := by
  unfold tree
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h, Finset.sum_pair (by decide), descents_one, descents_swap, sub_eq_add_neg, ← neg_smul,
    ← map_neg]
  norm_num

/-- Value. Only `T_2` has a term without trivalent vertices, and it has one. -/
theorem aug_tree (k : ℕ) : aug R (Fin (k + 2)) (tree R k) = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [tree_zero, aug_cls, Fintype.card_fin, if_pos rfl]
  · unfold tree
    rw [map_sum, if_neg hk.ne']
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [map_smul, aug_cls, Fintype.card_fin, if_neg hk.ne', smul_zero]

/-- Value. The element `T` on a set of legs has a term without trivalent vertices only when
there are two legs. -/
theorem aug_treeOn (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    aug R α (treeOn R α) = if Fintype.card α = 2 then 1 else 0 := by
  unfold treeOn
  split_ifs with h h2 h2
  · rw [aug_relabelLegs, aug_tree, if_pos (by omega)]
  · rw [aug_relabelLegs, aug_tree, if_neg (by omega)]
  · omega
  · rw [map_zero]

/-- Value. `T^0` on no legs is the empty graph. -/
theorem forest_zero_empty : forest R 0 (Fin 0) = (Diagram.nil (Fin 0) (Fin 0)).cls R := by
  rw [forest, dif_pos (by simp)]

/-- Value. `T^0` on a non-empty set of legs is zero. -/
theorem forest_zero_two : forest R 0 (Fin 2) = 0 := by
  rw [forest, dif_neg (by simp)]

/-- Property. `T_m^n` vanishes when `m < 2n`: every group needs two legs. -/
theorem forest_eq_zero (n : ℕ) :
    ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      Fintype.card α < 2 * n → forest R n α = 0 := by
  induction n with
  | zero => intro α _ _ _ h; omega
  | succ n ih =>
    intro α _ _ _ h
    rw [forest]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hB2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2.1
    have hc : Fintype.card {a // a ∉ B} = Fintype.card α - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle := Finset.card_le_univ B
    rw [ih {a // a ∉ B} (by omega), map_zero, map_zero]

/-- The element `T` on a set of `k + 2` legs is `T_{k+2}` with its legs named in increasing
order. -/
theorem treeOn_eq (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] (k : ℕ)
    (h : Fintype.card α = k + 2) :
    treeOn R α = Space.relabelLegs R (Fintype.orderIsoFinOfCardEq α h).toEquiv (tree R k) := by
  have hk : k = Fintype.card α - 2 := by omega
  subst hk
  unfold treeOn
  rw [dif_pos (by omega)]

/-- The element `T` is carried along an isomorphism of ordered sets of legs. -/
theorem relabelLegs_treeOn {β α : Type} [Fintype β] [LinearOrder β] [DecidableEq β] [Fintype α]
    [LinearOrder α] [DecidableEq α] (e : β ≃o α) :
    Space.relabelLegs R e.toEquiv (treeOn R β) = treeOn R α := by
  have hc : Fintype.card β = Fintype.card α := Fintype.card_congr e.toEquiv
  by_cases h : 2 ≤ Fintype.card β
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card β = k + 2 := ⟨Fintype.card β - 2, by omega⟩
    rw [treeOn_eq R β k hk, treeOn_eq R α k (hc ▸ hk), relabelLegs_relabelLegs]
    have he : (Fintype.orderIsoFinOfCardEq β hk).trans e =
        Fintype.orderIsoFinOfCardEq α (hc ▸ hk) := Subsingleton.elim _ _
    rw [← he]
    rfl
  · unfold treeOn
    rw [dif_neg h, dif_neg (by omega), map_zero]

/-- Property. On the legs `0, …, k + 1` in their usual order the element `T` is the element
`T_{k+2}` of the source: the definition on any ordered set of legs gives the source's element
back. -/
theorem treeOn_fin (k : ℕ) : treeOn R (Fin (k + 2)) = tree R k := by
  rw [treeOn_eq R (Fin (k + 2)) k (Fintype.card_fin _),
    Subsingleton.elim (Fintype.orderIsoFinOfCardEq (Fin (k + 2)) (Fintype.card_fin _))
      (OrderIso.refl _)]
  exact Space.relabelLegs_refl _

/-- Value. The weight of the element `T` on the legs `0, 1, 2`, coloured `0, 1, 2`, for the Lie
algebra of the cross product is `1/2`, the weight of `T_3`: the legs are taken in increasing
order, and in decreasing order the weight would be `-1/2`. -/
theorem epsilonWeight_treeOn :
    Space.epsilonWeight ℚ (fun i : Fin 3 => i) (treeOn ℚ (Fin 3)) = 1 / 2 := by
  rw [treeOn_fin ℚ 1, tree_one, map_smul, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod,
    epsilonInt_zero_one_two]
  norm_num

/-- The points of a finite ordered set, as the subtype of the points in the whole set. -/
def univIso (α : Type) [Fintype α] [LinearOrder α] :
    {a // a ∈ (Finset.univ : Finset α)} ≃o α where
  toEquiv := Equiv.subtypeUnivEquiv Finset.mem_univ
  map_rel_iff' := Iff.rfl

/-- The term of `T_m^1` in which the single group consists of all the legs. -/
theorem forest_one_term (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ (Finset.univ : Finset α)))
        (Space.union R (treeOn R {a // a ∈ (Finset.univ : Finset α)})
          (forest R 0 {a // a ∉ (Finset.univ : Finset α)})) = treeOn R α := by
  have : IsEmpty {a // a ∉ (Finset.univ : Finset α)} := ⟨fun a => a.2 (Finset.mem_univ _)⟩
  have h0 : Fintype.card {a // a ∉ (Finset.univ : Finset α)} = 0 := Fintype.card_eq_zero
  have hf : forest R 0 {a // a ∉ (Finset.univ : Finset α)} =
      (Diagram.nil (Fin 0) {a // a ∉ (Finset.univ : Finset α)}).cls R := by
    rw [forest, dif_pos h0]
  have he : (Equiv.sumEmpty {a // a ∈ (Finset.univ : Finset α)}
      {a // a ∉ (Finset.univ : Finset α)}).symm.trans
        (Equiv.sumCompl (· ∈ (Finset.univ : Finset α))) = (univIso α).toEquiv :=
    Equiv.ext fun a => rfl
  rw [hf, union_nil_right, he, relabelLegs_treeOn]

/-- Property. With one group, `T_m^1` is `T_m`. -/
theorem forest_one (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    forest R 1 α = treeOn R α := by
  rw [forest]
  by_cases h2 : 2 ≤ Fintype.card α
  · rw [Finset.sum_eq_single_of_mem Finset.univ, forest_one_term]
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [Finset.card_univ],
        fun x => ⟨x, Finset.mem_univ x, le_rfl⟩⟩
    · intro B _ hB
      have hne : Fintype.card {a // a ∉ B} ≠ 0 := by
        obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
          by_contra hcon
          exact hB (Finset.eq_univ_iff_forall.mpr fun a => by_contra fun ha => hcon ⟨a, ha⟩)
        have : Nonempty {a // a ∉ B} := ⟨⟨a, ha⟩⟩
        exact Fintype.card_ne_zero
      rw [forest, dif_neg hne, map_zero, map_zero]
  · unfold treeOn
    rw [dif_neg h2]
    refine Finset.sum_eq_zero fun B hB => ?_
    have := (Finset.mem_filter.mp hB).2.1
    have := Finset.card_le_univ B
    omega

/-- The number of ways of dividing `2n` points into `n` pairs: `1, 1, 3, 15, 105, …`. -/
def matchings : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * matchings n

omit [Algebra ℚ R] in
/-- The pairs of points of a finite linearly ordered set that contain its least point: there is
one for each other point. -/
theorem card_pairs_least (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    (((Finset.univ : Finset (Finset α)).filter
        (fun B => 2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x)).filter
      (fun B => B.card = 2)).card = Fintype.card α - 1 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Fintype.card_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    rw [Finset.eq_empty_of_isEmpty B] at hB
    simp at hB
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, ∀ x, a₀ ≤ x :=
      ⟨Finset.univ.min' Finset.univ_nonempty, fun x => Finset.min'_le _ x (Finset.mem_univ x)⟩
    have hset : ((Finset.univ : Finset (Finset α)).filter
        (fun B => 2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x)).filter (fun B => B.card = 2) =
        (Finset.univ.erase a₀).image fun b => {a₀, b} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨⟨-, hmin⟩, h2⟩
        obtain ⟨y, hy, hya⟩ := hmin a₀
        have hy0 : y = a₀ := le_antisymm hya (ha₀ y)
        subst hy0
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        rcases Finset.mem_insert.mp hy with h | h
        · exact ⟨v, fun hv => huv (h.symm ▸ hv.symm), by rw [h]⟩
        · rw [Finset.mem_singleton] at h
          exact ⟨u, fun hu => huv (h ▸ hu), by rw [h, Finset.pair_comm]⟩
      · rintro ⟨b, hb, rfl⟩
        have h2 : ({a₀, b} : Finset α).card = 2 := Finset.card_pair (Ne.symm hb)
        exact ⟨⟨h2.ge, fun x => ⟨a₀, by simp, ha₀ x⟩⟩, h2⟩
    rw [hset, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ]
    intro b hb c hc hbc
    have hb' : b ≠ a₀ := (Finset.mem_erase.mp hb).1
    have hmem : b ∈ ({a₀, c} : Finset α) := by
      have : ({a₀, b} : Finset α) = {a₀, c} := hbc
      rw [← this]
      simp
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h hb'
    · exact Finset.mem_singleton.mp h

/-- Value. The number of terms of `T_m^n` without trivalent vertices: the number of ways of
dividing the legs into `n` pairs when `m = 2n`, and none otherwise. In particular the groups are
not ordered: `T_4^2` has three such terms and `T_6^3` has fifteen. -/
theorem aug_forest (n : ℕ) :
    ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      aug R α (forest R n α) = if Fintype.card α = 2 * n then (matchings n : R) else 0 := by
  induction n with
  | zero =>
    intro α _ _ _
    rw [forest]
    by_cases h : Fintype.card α = 0
    · rw [dif_pos h, if_pos (by omega), aug_cls, Fintype.card_fin, if_pos rfl, matchings,
        Nat.cast_one]
    · rw [dif_neg h, if_neg (by omega), map_zero]
  | succ n ih =>
    intro α _ _ _
    rw [forest, map_sum]
    have hterm : ∀ B ∈ (Finset.univ : Finset (Finset α)).filter
        (fun B => 2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x),
        aug R α (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B}))) =
        if B.card = 2 then (if Fintype.card α = 2 * (n + 1) then (matchings n : R) else 0)
          else 0 := by
      intro B _
      have hc : Fintype.card {a // a ∉ B} = Fintype.card α - B.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hle := Finset.card_le_univ B
      rw [aug_relabelLegs, aug_union, aug_treeOn, ih, Fintype.card_coe, hc]
      split_ifs with h1 h2 h3 h3 <;> first | rfl | omega | simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, card_pairs_least]
    split_ifs with h
    · rw [h, matchings, nsmul_eq_mul]
      push_cast
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [smul_zero]

/-- Value. `T_4^2` has three terms without trivalent vertices: the three ways of dividing four
legs into two pairs. -/
theorem aug_forest_two_four : aug R (Fin 4) (forest R 2 (Fin 4)) = 3 := by
  rw [aug_forest, Fintype.card_fin, if_pos rfl]
  norm_num [matchings]

/-- Value. `T_5^2` has no term without trivalent vertices: one of its two groups has three
legs. -/
theorem aug_forest_two_five : aug R (Fin 5) (forest R 2 (Fin 5)) = 0 := by
  rw [aug_forest, Fintype.card_fin, if_neg (by norm_num)]

/-- Value. `T_6^3` has fifteen terms without trivalent vertices. -/
theorem aug_forest_three_six : aug R (Fin 6) (forest R 3 (Fin 6)) = 15 := by
  rw [aug_forest, Fintype.card_fin, if_pos rfl]
  norm_num [matchings]

/-! ### The relations of the source -/

/-- Property (Lemma 2.3 of the source). Reversing the order of the legs of `T_{k+2}` multiplies
it by `(-1)^k`. -/
theorem tree_rev (k : ℕ) :
    Space.relabelLegs R Fin.revPerm (tree R k) = (-1 : R) ^ k • tree R k :=
  relabelLegs_rev_tree R k

/-- Property (Proposition 2.6 of the source). The element `T_{k+2}` is invariant under rotating
its legs: the leg `i` is renamed `i + 1`, and the last leg becomes the leg `0`. -/
theorem tree_rotate (k : ℕ) :
    Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k :=
  relabelLegs_finRotate_tree R k

/-- Property (Proposition 2.7 of the source). The difference between `T_{k+3}` and the same
element with its neighbouring legs `j` and `j + 1` exchanged is `T_{k+2}` with one more trivalent
vertex: a fork grafted at the leg `j` of `T_{k+2}`, whose two prongs are the legs `j` and `j + 1`
of the result. -/
theorem tree_sub_swap (k : ℕ) (j : Fin (k + 2)) :
    tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)) :=
  LMO.tree_sub_swap R k j

/-- Property (Lemma 2.4 of the source). Reversing the order of the legs of `T_{k+2}` other than
the last one, which stays in its place, multiplies it by `(-1)^k`: the legs are reversed and then
rotated back by one place. -/
theorem tree_mirror (k : ℕ) :
    Space.relabelLegs R (finRotate (k + 2)).symm (Space.relabelLegs R Fin.revPerm (tree R k)) =
      (-1 : R) ^ k • tree R k := by
  rw [tree_rev, map_smul]
  congr 1
  conv_lhs => rw [← tree_rotate R k]
  rw [relabelLegs_relabelLegs, Equiv.self_trans_symm, relabelLegs_refl]

/-- Property (the antisymmetry relation for `T_3`). Permuting the three legs of `T_3` multiplies
it by the sign of the permutation. -/
theorem tree_one_relabelLegs (σ : Equiv.Perm (Fin 3)) :
    Space.relabelLegs R σ (tree R 1) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • tree R 1 := by
  rw [tree_one, map_smul, ← Diagram.cls_relabelLegs, Diagram.tripod_relabelLegs,
    Diagram.cls_conj_slotPerm, Equiv.Perm.sign_inv, smul_comm]

/-- Value (Lemma 2.2 and Proposition 2.7 of the source for `T_3`). The difference between `T_3`
and `T_3` with its legs `0` and `1` exchanged is the tripod, that is, `T_2` with one more
trivalent vertex; the two halves of the coefficient of `T_3` add up to one. -/
theorem tree_one_sub_swap :
    tree R 1 - Space.relabelLegs R (Equiv.swap 0 1) (tree R 1) = Diagram.tripod.cls R := by
  rw [tree_one_relabelLegs, Equiv.Perm.sign_swap (by decide), tree_one]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
  rw [← add_smul, ← map_add]
  norm_num

/-- Value. The element `T_3` does not vanish. -/
theorem tree_one_ne_zero [Nontrivial R] : tree R 1 ≠ 0 := by
  intro h
  have h2 := tree_one_sub_swap R
  rw [h, map_zero, sub_zero] at h2
  exact Jacobi.cls_tripod_ne_zero R h2.symm

/-- Property (Proposition 2.6 of the source, for `T_m^n`). The element `T_m^n` is invariant under
rotating its legs. -/
theorem forest_rotate (n m : ℕ) :
    Space.relabelLegs R (finRotate m) (forest R n (Fin m)) = forest R n (Fin m) :=
  LMO.forest_rotate R (relabelLegs_finRotate_tree R) n m

/-- Property (Proposition 2.8 of the source). The difference between `T_{m+1}^n` and the same
element with its neighbouring legs `j` and `j + 1` exchanged is `T_m^n` with one more trivalent
vertex: a fork grafted at the leg `j` of `T_m^n`. -/
theorem forest_sub_swap (n m : ℕ) (j : Fin m) :
    forest R n (Fin (m + 1)) -
        Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (forest R n (Fin (m + 1))) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (forest R n (Fin m))) :=
  LMO.forest_sub_swap R (relabelLegs_finRotate_tree R) (LMO.tree_sub_swap R) n m j

end TreeSanity

end LMO

end
