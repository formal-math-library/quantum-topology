import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Lemmas.LMO.CombGraft
import Canon.Lemmas.LMO.ForestSymm
import Canon.Lemmas.LMO.TreeClosure
import Canon.Lemmas.LMO.Trees
import Canon.Other.Proofs.FiniteType.LMO.Forest
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CombTree
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest

/-!
# The trees and forests of Le, Murakami and Ohtsuki in the two parts of the library

The combs of the two parts of the library have opposite cyclic orders at every vertex. Hence the element
`T_m^n` of the other part of the library is `(-1) ^ m` times that of this one. The other part of the library also sums
over the choices of an arbitrary block, with the factor `1 / (n + 1)`, where this one takes the
block of a fixed point.

## Main results

* `LMO.sum_blocks`: the sum over all choices of one block is `n + 1` times the forest.
* `LMO.forest_other`: the forest of the other part of the library is `(-1) ^ m` times the forest of this one.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace LMO

open Jacobi

open tree forest

section Graft

variable {R : Type*} [CommRing R]

/-- The names of the vertices and legs of a grafted graph in the other part of the library. -/
def graftNames (L : Type) : L ⊕ Unit ≃ L ⊕ Fin 1 :=
  (Equiv.refl L).sumCongr finOneEquiv.symm

/-- A grafted fork is an attached vertex of the other part of the library with the opposite cyclic order. -/
theorem toLegged_graft {V L : Type} [DecidableEq V] [DecidableEq L] (D : Jacobi.Diagram V L)
    (x : L) :
    (((D.graft x).relabel (graftNames V)).relabelLegs (graftNames L)).toLegged =
      (attach D.toLegged (.inr x)).rewire
        (atVertex (Sum.inr 0) (Equiv.swap (1 : Fin 3) 2)) := by
  have hl : ((Diagram.lollipop.relabel finOneEquiv.symm).relabelLegs
      finOneEquiv.symm).toLegged =
      LeggedGraph.lollipop.rewire (Equiv.swap ((0 : Fin 1), (1 : Fin 3)) (0, 2)) := by
    refine LeggedGraph.eq_of_mate fun p => ?_
    rcases p with ⟨v, i⟩ | l
    · rw [Subsingleton.elim v 0]; fin_cases i <;> rfl
    · rw [Subsingleton.elim l 0]; rfl
  set g : HalfEdge (V ⊕ Unit) (L ⊕ Unit) ≃ HalfEdge (V ⊕ Fin 1) (L ⊕ Fin 1) :=
    (Diagram.vertexEquiv (L ⊕ Unit) (graftNames V)).trans
      (Diagram.legEquiv (V ⊕ Fin 1) (graftNames L)) with hg
  have hmap : ((D.graft x).relabel (graftNames V)).relabelLegs (graftNames L) =
      (D.graft x).map g := by
    rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
  have hsum : (D.sum Diagram.lollipop).map g =
      D.sum ((Diagram.lollipop.relabel finOneEquiv.symm).relabelLegs finOneEquiv.symm) := by
    have h := Diagram.sum_map D Diagram.lollipop (Equiv.refl _)
      ((Diagram.vertexEquiv Unit (finOneEquiv.symm)).trans
        (Diagram.legEquiv (Fin 1) finOneEquiv.symm))
    rw [Diagram.map_refl] at h
    rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map, h]
    congr 1
    refine Equiv.ext fun z => ?_
    obtain ⟨z, rfl⟩ := (Diagram.sumEquiv V Unit L Unit).surjective z
    rcases z with (⟨v, i⟩ | l) | (⟨u, i⟩ | u) <;> rfl
  have hgx : g (Sum.inr (Sum.inl x)) = Sum.inr (Sum.inl x) := rfl
  have hg0 : g (Sum.inl (Sum.inr (), 0)) = Sum.inl (Sum.inr 0, 0) := rfl
  rw [hmap, Diagram.graft, Diagram.map_conj_swap, hgx, hg0, hsum, Diagram.conj,
    Diagram.toLegged_map, Diagram.toLegged_sum, hl, LeggedGraph.union_rewire_right, attach,
    LeggedGraph.rewire, LeggedGraph.rewire, LeggedGraph.map_map, LeggedGraph.map_map]
  congr 1
  refine Equiv.ext fun z => ?_
  rcases z with ⟨v | v, i⟩ | l | l
  · simp [oldEnd, newEnd, unionPorts, sumPorts, atVertex, Equiv.swap_apply_of_ne_of_ne]
  · rw [Subsingleton.elim v 0]
    fin_cases i <;>
      simp [oldEnd, newEnd, unionPorts, sumPorts, atVertex, Equiv.swap_apply_of_ne_of_ne]
  · by_cases hlx : l = x
    · subst hlx
      simp [oldEnd, newEnd, unionPorts, sumPorts, atVertex]
      rfl
    · simp [oldEnd, newEnd, unionPorts, sumPorts, atVertex, Equiv.swap_apply_of_ne_of_ne, hlx]
  · simp [oldEnd, newEnd, unionPorts, sumPorts, atVertex, Equiv.swap_apply_of_ne_of_ne]

/-- Grafting a fork is attaching a vertex in the other part of the library, with the opposite sign. -/
theorem legged_graft {L : Type} [DecidableEq L] [Fintype L] (x : L) (X : Space R L) :
    mapLegsCls R (graftNames L) (Space.legged R (L ⊕ Unit) (Space.graft R x X)) =
      -attachCls R x (Space.legged R L X) := by
  refine LinearMap.congr_fun (f := mapLegsCls R (graftNames L) ∘ₗ
      (Space.legged R (L ⊕ Unit)).toLinearMap ∘ₗ Space.graft R x)
    (g := -(attachCls R x ∘ₗ (Space.legged R L).toLinearMap)) (Space.hom_ext fun n D => ?_) X
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  rw [Space.graft_cls, Space.legged_cls, Space.legged_cls, attachCls_cls, attachValue,
    mapLegsCls_cls]
  have h := congrArg (LeggedGraph.cls R) (toLegged_graft D x)
  rw [Diagram.toLegged_relabelLegs, Diagram.toLegged_relabel, LeggedGraph.cls_atVertex,
    Equiv.Perm.sign_swap (by decide)] at h
  rw [mapVertices, ← mapLegs_rewire] at h
  refine ((cls_mapVertices _ _).symm.trans h).trans ?_
  simp

end Graft

section Trees

variable (R : Type) [CommRing R]

/-- A comb of the other part of the library is `(-1) ^ k` times the comb of this one. -/
theorem comb_other (k : ℕ) :
    Canon.FiniteType.LMO.comb R k =
      (-1 : R) ^ k • Space.legged R (Fin (k + 2)) ((comb (1 : Equiv.Perm (Fin k))).cls R) := by
  induction k with
  | zero =>
    have h : (comb (1 : Equiv.Perm (Fin 0))).toLegged.mapVertices finZeroEquiv = LeggedGraph.strut := by
      refine LeggedGraph.eq_of_mate fun p => ?_
      rcases p with ⟨v, i⟩ | l
      · exact v.elim
      · fin_cases l <;> rfl
    rw [pow_zero, one_smul, Space.legged_cls, Canon.FiniteType.LMO.comb, ← h,
      cls_mapVertices]
  | succ k ih =>
    have he : (graftNames (Fin (k + 2))).symm.trans (LMO.graftEquiv (Fin.last (k + 1)).castSucc) =
        LeggedGraph.graftEquiv (Fin.last (k + 1)) := by
      refine Equiv.ext fun i => ?_
      rcases i with j | j <;>
        simp [graftNames, LeggedGraph.graftEquiv, LMO.graftEquiv_inl, LMO.graftEquiv_inr]
    have h := legged_graft (R := R) (Fin.last (k + 1)) ((comb (1 : Equiv.Perm (Fin k))).cls R)
    rw [comb_succ_cls, Space.legged_relabelLegs, Canon.FiniteType.LMO.comb, ih, map_smul,
      graftCls_apply, ← he, ← neg_neg (attachCls R _ _), ← h, map_neg, mapLegsCls_trans,
      ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans, pow_succ, mul_smul,
      neg_one_smul]

/-- The numbers of descents of the two parts of the library agree. -/
theorem descents_other {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Canon.FiniteType.LMO.descents τ = tree.descents τ := by
  rw [Canon.FiniteType.LMO.descents, Nat.count_eq_card_filter_range, tree.descents,
    ← Finset.card_map Fin.valEmbedding]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  exact ⟨fun ⟨hi, h⟩ => ⟨⟨i, hi⟩, h, rfl⟩, fun ⟨j, h, hj⟩ => hj ▸ ⟨j.isLt, h⟩⟩

/-- The renamings of the hanging legs of the two parts of the library agree. -/
theorem fixEnds_other {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Canon.FiniteType.LMO.fixEnds τ = τ.viaFintypeEmbedding (hangEmb k) :=
  congrArg τ.viaFintypeEmbedding (Function.Embedding.ext fun _ => rfl)

variable [Algebra ℚ R]

/-- The tree `T_{k+2}` of the other part of the library is `(-1) ^ k` times that of this one. -/
theorem combTree_other (k : ℕ) :
    Canon.FiniteType.LMO.combTree R k =
      (-1 : R) ^ k • Space.legged R (Fin (k + 2)) (tree R k) := by
  rw [tree, map_sum, Finset.smul_sum, Canon.FiniteType.LMO.combTree]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [comb_eq_relabelLegs, ← Space.relabelLegs_cls, map_smul, Space.legged_relabelLegs,
    comb_other, map_smul, fixEnds_other, descents_other, Canon.FiniteType.LMO.combWeight,
    smul_comm]

/-- The tree on `b` legs of the other part of the library is `(-1) ^ b` times that of this one. -/
theorem treeOn_other (b : ℕ) :
    Canon.FiniteType.LMO.treeOn R b =
      (-1 : R) ^ b • Space.legged R (Fin b) (treeOn R (Fin b)) := by
  rcases b with _ | _ | k
  · rw [Canon.FiniteType.LMO.treeOn, forest.treeOn, dif_neg (by simp), map_zero, smul_zero]
  · rw [Canon.FiniteType.LMO.treeOn, forest.treeOn, dif_neg (by simp), map_zero, smul_zero]
  · rw [Canon.FiniteType.LMO.treeOn, combTree_other, treeOn_fin, pow_succ, pow_succ, mul_assoc,
      neg_mul_neg, one_mul, mul_one]

end Trees

section Blocks

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The tree on fewer than two points is zero. -/
theorem treeOn_eq_zero {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (h : Fintype.card α < 2) : treeOn R α = 0 := by
  unfold forest.treeOn
  rw [dif_neg (by omega)]

/-- The sum over all choices of one block is `n + 1` times the forest with `n + 1` blocks. -/
theorem sum_blocks (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    ∑ S : Finset α, Space.relabelLegs R (Equiv.sumCompl (· ∈ S))
        (Space.union R (treeOn R {a // a ∈ S}) (forest R n {a // a ∉ S})) =
      (n + 1) • forest R (n + 1) α := by
  induction n generalizing α with
  | zero =>
    rw [zero_add, one_smul, Finset.sum_eq_single Finset.univ
      (fun B _ hB => forest_zero_term R hB) (by simp), forest_one_term, forest_one]
  | succ n ih =>
    rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
    · rw [forest, Finset.sum_eq_zero fun B _ => ?_, Finset.sum_eq_zero fun B hB => ?_, smul_zero]
      · have := (Finset.mem_filter.mp hB).2.1
        rw [Finset.eq_empty_of_isEmpty B] at this
        simp at this
      · rw [treeOn_eq_zero R (by simp), map_zero, LinearMap.zero_apply, map_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset α => x ∈ B),
      succ_nsmul']
    congr 1
    · rw [forest_succ_eq_sum_base R (n + 1) α x]
      refine (Finset.sum_subset (fun B hB => ?_) fun B hB hB' => ?_).symm
      · simp_all
      · have hlt : B.card < 2 := by
          by_contra hc
          exact hB' (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, not_lt.mp hc, (Finset.mem_filter.mp hB).2⟩)
        rw [treeOn_eq_zero R (by simpa using hlt), map_zero, LinearMap.zero_apply, map_zero]
    · refine (Finset.sum_congr rfl
        (g := fun B => ∑ C ∈ (Finset.univ : Finset (Finset α)).filter
          (fun C => (2 ≤ C.card ∧ x ∈ C) ∧ Disjoint B C), forestPairTerm R n C B)
        fun B hB => ?_).trans ?_
      · have hx : x ∉ B := (Finset.mem_filter.mp hB).2
        have hf : (Finset.univ : Finset (Finset {a // a ∉ B})).filter
            (fun C' => 2 ≤ C'.card ∧ (⟨x, hx⟩ : {a // a ∉ B}) ∈ C') =
            Finset.univ.filter (fun C' => (fun C : Finset α => 2 ≤ C.card ∧ x ∈ C)
              (C'.map (Function.Embedding.subtype _))) :=
          Finset.filter_congr fun C' _ => by simp [hx]
        rw [forest_succ_eq_sum_base R n _ (⟨x, hx⟩ : {a // a ∉ B}), map_sum, map_sum, hf]
        refine (sum_finset_subtype B (fun C => 2 ≤ C.card ∧ x ∈ C) _).trans ?_
        exact Finset.sum_congr rfl fun C hC =>
          forestPairTerm_comm R n (Finset.mem_filter.mp hC).2.2
      rw [Finset.sum_comm' (t' := Finset.univ.filter fun C : Finset α => 2 ≤ C.card ∧ x ∈ C)
        (s' := fun C => Finset.univ.filter fun B : Finset α => True ∧ Disjoint C B) ?_,
        forest_succ_eq_sum_base R (n + 1) α x, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun C _ => ?_
        rw [← map_nsmul, ← map_nsmul, ← ih {a // a ∉ C}, map_sum, map_sum]
        have h := sum_finset_subtype C (fun _ => True) fun B' => Space.relabelLegs R
          (Equiv.sumCompl (· ∈ C)) (Space.union R (treeOn R {a // a ∈ C})
            (Space.relabelLegs R (Equiv.sumCompl (· ∈ B'))
              (Space.union R (treeOn R {b // b ∈ B'}) (forest R n {b // b ∉ B'}))))
        rw [Finset.filter_true] at h
        exact h.symm
      · intro B C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hC, hd⟩ => ⟨hd.symm, hC⟩,
          fun ⟨hd, hC⟩ => ⟨fun h => Finset.disjoint_left.mp hd hC.2 h, hC, hd.symm⟩⟩

/-- A term of the recursion of the other part of the library, with the legs in their order. -/
theorem relabelLegs_finSumEquivOfFinset (n m : ℕ) (S : Finset (Fin m)) :
    Space.relabelLegs R (finSumEquivOfFinset (s := S) rfl rfl)
        (Space.union R (treeOn R (Fin S.card)) (forest R n (Fin Sᶜ.card))) =
      Space.relabelLegs R (Equiv.sumCompl (· ∈ S))
        (Space.union R (treeOn R {a // a ∈ S}) (forest R n {a // a ∉ S})) := by
  rw [← relabelLegs_treeOn R (S.orderIsoOfFin rfl),
    ← forest_orderIso R n ((Sᶜ.orderIsoOfFin rfl).trans
      (subtypeIso (p := (· ∈ Sᶜ)) (q := (· ∉ S)) (OrderIso.refl (Fin m))
        fun _ => Finset.mem_compl)),
    Space.union_relabelLegs, relabelLegs_relabelLegs]
  rfl

/-- The forest `T_m^n` of the other part of the library is `(-1) ^ m` times that of this one. -/
theorem forest_other (n m : ℕ) :
    Canon.FiniteType.LMO.forest R n m =
      (-1 : R) ^ m • Space.legged R (Fin m) (forest R n (Fin m)) := by
  induction n generalizing m with
  | zero =>
    rcases m with _ | m
    · rw [Canon.FiniteType.LMO.forest, forest, dif_pos (by simp), Space.legged_cls, pow_zero,
        one_smul, mapLegsCls_cls, ← cls_mapVertices _ finZeroEquiv.symm]
      congr 1
      refine LeggedGraph.eq_of_mate fun p => ?_
      rcases p with ⟨v, i⟩ | l
      · exact v.elim0
      · exact l.elim0
    · rw [Canon.FiniteType.LMO.forest, forest, dif_neg (by simp), map_zero, smul_zero]
  | succ n ih =>
    have hterm : ∀ S : Finset (Fin m), mapLegsCls R (finSumEquivOfFinset (s := S) rfl rfl)
        (unionCls R (Canon.FiniteType.LMO.treeOn R S.card)
          (Canon.FiniteType.LMO.forest R n Sᶜ.card)) =
        (-1 : R) ^ m • Space.legged R (Fin m) (Space.relabelLegs R (Equiv.sumCompl (· ∈ S))
          (Space.union R (treeOn R {a // a ∈ S}) (forest R n {a // a ∉ S}))) := fun S => by
      rw [treeOn_other, ih]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [← pow_add, ← Space.legged_union, ← Space.legged_relabelLegs,
        relabelLegs_finSumEquivOfFinset, Finset.card_compl_add_card, Fintype.card_fin]
    rw [Canon.FiniteType.LMO.forest, Finset.sum_congr rfl fun S _ => hterm S, ← Finset.smul_sum,
      ← map_sum, sum_blocks, map_nsmul, smul_comm, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      ← map_natCast (algebraMap ℚ R), smul_smul, mul_assoc, ← map_mul, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity), map_one, mul_one]

end Blocks

end LMO

end
