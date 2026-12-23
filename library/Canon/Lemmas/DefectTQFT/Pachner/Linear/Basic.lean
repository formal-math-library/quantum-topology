/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear Pachner moves

A complex of simplices of top dimension in a real vector space is given by its mod 2 chain of
simplices, the vertices being points of the space.  A linear Pachner move replaces one side of the
boundary of a simplex of one dimension more, projected in general position, by the other side.

## Main definitions

* `DefectTQFT.Linear.Chain`: mod 2 chains of finite sets.
* `DefectTQFT.Linear.bd`, `DefectTQFT.Linear.join`: boundary and join.
* `DefectTQFT.Linear.IsMove`, `DefectTQFT.Linear.Moves`: moves and their chains.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Mod 2 chains of finite sets. -/
abbrev Chain (V : Type*) := Finset V →₀ ZMod 2

/-- The chain of one set. -/
abbrev simplex (s : Finset V) : Chain V := Finsupp.single s 1

/-- The boundary of a chain. -/
def bd : Chain V →ₗ[ZMod 2] Chain V :=
  Finsupp.linearCombination (ZMod 2) fun s => ∑ v ∈ s, simplex (s.erase v)

/-- The join of two chains. -/
def join : Chain V →ₗ[ZMod 2] Chain V →ₗ[ZMod 2] Chain V :=
  Finsupp.linearCombination (ZMod 2) fun s => Finsupp.linearCombination (ZMod 2) fun t =>
    if Disjoint s t then simplex (s ∪ t) else 0

theorem bd_simplex (s : Finset V) : bd (simplex s) = ∑ v ∈ s, simplex (s.erase v) := by
  simp [bd]

theorem join_simplex (s t : Finset V) :
    join (simplex s) (simplex t) = if Disjoint s t then simplex (s ∪ t) else 0 := by
  simp [join]

/-- Joins are symmetric. -/
theorem join_comm (x y : Chain V) : join x y = join y x := by
  have : join (V := V) = join.flip := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring (Finsupp.lhom_ext' fun t =>
      LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.flip_apply, join_simplex,
      union_comm t, disjoint_comm (a := t)]
  exact congrArg (fun f => f x y) this

/-- Joins are associative. -/
theorem join_assoc (x y z : Chain V) : join (join x y) z = join x (join y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | single t b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' h h' => simp only [map_add, h, h']
      | single u c =>
        rw [← mul_one a, ← mul_one b, ← mul_one c, ← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul,
          ← Finsupp.smul_single, ← Finsupp.smul_single, ← Finsupp.smul_single]
        simp only [map_smul, LinearMap.smul_apply, join_simplex]
        congr 3
        by_cases hst : Disjoint s t <;> by_cases htu : Disjoint t u <;>
          by_cases hsu : Disjoint s u <;>
          simp [hst, htu, hsu, join_simplex, disjoint_union_left, disjoint_union_right,
            union_assoc]

/-- The boundary of a join. -/
theorem bd_join (x y : Chain V) : bd (join x y) = join (bd x) y + join x (bd y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp only [map_add, h, h']; abel
    | single t b =>
      rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_single,
        ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, ← smul_add]
      congr 2
      simp only [bd_simplex, map_sum, LinearMap.sum_apply, join_simplex]
      by_cases hst : Disjoint s t
      · rw [if_pos hst, bd_simplex, sum_union hst]
        congr 1
        · refine sum_congr rfl fun v hv => ?_
          rw [if_pos (hst.mono_left (erase_subset v s)), erase_union_distrib,
            erase_eq_of_notMem (disjoint_left.1 hst hv)]
        · refine sum_congr rfl fun v hv => ?_
          rw [if_pos (hst.mono_right (erase_subset v t)), erase_union_distrib,
            erase_eq_of_notMem (disjoint_right.1 hst hv)]
      · rw [if_neg hst, map_zero]
        obtain ⟨x, hxs, hxt⟩ := not_disjoint_iff.1 hst
        have key : ∀ v ∈ s, v ≠ x → ¬Disjoint (s.erase v) t := fun v _ hv h =>
          disjoint_left.1 h (mem_erase.2 ⟨hv.symm, hxs⟩) hxt
        have key' : ∀ v ∈ t, v ≠ x → ¬Disjoint s (t.erase v) := fun v _ hv h =>
          disjoint_left.1 h hxs (mem_erase.2 ⟨hv.symm, hxt⟩)
        rw [sum_eq_single_of_mem x hxs fun v hv hvx => if_neg (key v hv hvx),
          sum_eq_single_of_mem x hxt fun v hv hvx => if_neg (key' v hv hvx)]
        have h₁ : Disjoint (s.erase x) t ↔ Disjoint s (t.erase x) := by
          simp only [disjoint_left, mem_erase]
          exact ⟨fun h v hv hvt => h ⟨hvt.1, hv⟩ hvt.2, fun h v hv hvt => h hv.2 ⟨hv.1, hvt⟩⟩
        have h₂ : s.erase x ∪ t = s ∪ t.erase x := by
          ext v
          by_cases hvx : v = x <;> simp [hvx, hxs, hxt]
        simp only [h₁, h₂]
        exact (ZModModule.add_self _).symm

/-- The boundary of a cone. -/
theorem bd_cone (w : V) (x : Chain V) :
    bd (join (simplex {w}) x) = x + join (simplex {w}) (bd x) := by
  have h : join (simplex ∅) x = x := by
    have : join (simplex (∅ : Finset V)) = LinearMap.id :=
      Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp [join_simplex])
    rw [this, LinearMap.id_apply]
  rw [bd_join, bd_simplex, sum_singleton, erase_singleton, h]

/-- The boundary of a boundary is zero. -/
theorem bd_bd (x : Chain V) : bd (bd x) = 0 := by
  have : bd ∘ₗ bd = (0 : Chain V →ₗ[ZMod 2] Chain V) := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    induction s using Finset.induction_on with
    | empty => simp [bd_simplex]
    | insert v s hv ih =>
      have h : simplex (insert v s) = join (simplex {v}) (simplex s) := by
        rw [join_simplex, if_pos (disjoint_singleton_left.2 hv), insert_eq]
      change bd (bd (simplex _)) = 0
      rw [h, bd_cone, map_add, bd_cone, ih, map_zero, add_zero, ZModModule.add_self]
  exact congrArg (fun f => f x) this

/-- The coefficients of a join. -/
theorem join_apply (x y : Chain V) (s : Finset V) : join x y s =
    ∑ t ∈ x.support, ∑ u ∈ y.support, if Disjoint t u ∧ t ∪ u = s then x t * y u else 0 := by
  simp only [join, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finsupp.finsetSum_apply, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : Disjoint t u <;> by_cases h' : t ∪ u = s <;>
    simp [h, h']

/-- The coefficients of a join of chains whose vertices are told apart by `p`. -/
theorem join_apply_of_forall {x y : Chain V} (p : V → Prop) [DecidablePred p]
    (hx : ∀ t ∈ x.support, ∀ v ∈ t, p v) (hy : ∀ t ∈ y.support, ∀ v ∈ t, ¬p v) (s : Finset V) :
    join x y s = x (s.filter p) * y (s.filter (¬p ·)) := by
  have key : ∀ t ∈ x.support, ∀ u ∈ y.support, t ∪ u = s →
      t = s.filter p ∧ u = s.filter (¬p ·) := by
    rintro t ht u hu rfl
    constructor
    · ext v
      simp only [mem_filter, mem_union]
      exact ⟨fun h => ⟨.inl h, hx t ht v h⟩, fun h => h.1.resolve_right fun h' => hy u hu v h' h.2⟩
    · ext v
      simp only [mem_filter, mem_union]
      exact ⟨fun h => ⟨.inr h, hy u hu v h⟩, fun h => h.1.resolve_left fun h' => h.2 (hx t ht v h')⟩
  rw [join_apply]
  by_cases h₁ : s.filter p ∈ x.support
  · by_cases h₂ : s.filter (¬p ·) ∈ y.support
    · rw [sum_eq_single_of_mem _ h₁ fun t ht htn => sum_eq_zero fun u hu => if_neg fun h =>
          htn (key t ht u hu h.2).1, sum_eq_single_of_mem _ h₂ fun u hu hun => if_neg fun h =>
          hun (key _ h₁ u hu h.2).2, if_pos ⟨disjoint_filter_filter_not s s p,
            filter_union_filter_not_eq p s⟩]
    · rw [Finsupp.notMem_support_iff.1 h₂, mul_zero]
      exact sum_eq_zero fun t ht => sum_eq_zero fun u hu =>
        if_neg fun h : Disjoint t u ∧ t ∪ u = s => h₂ ((key t ht u hu h.2).2 ▸ hu)
  · rw [Finsupp.notMem_support_iff.1 h₁, zero_mul]
    exact sum_eq_zero fun t ht => sum_eq_zero fun u hu =>
      if_neg fun h : Disjoint t u ∧ t ∪ u = s => h₁ ((key t ht u hu h.2).1 ▸ ht)

/-- The coefficients of the boundary of a simplex. -/
theorem bd_simplex_apply (Q s : Finset V) :
    bd (simplex Q) s = if ∃ q ∈ Q, Q.erase q = s then 1 else 0 := by
  rw [bd_simplex, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨q, hq, rfl⟩ := h
    rw [sum_eq_single_of_mem q hq fun v hv hvq => ?_, Finsupp.single_eq_same]
    exact Finsupp.single_eq_of_ne fun h => hvq (erase_injOn Q hv hq h.symm)
  · push Not at h
    exact sum_eq_zero fun v hv => Finsupp.single_eq_of_ne (h v hv).symm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The set `Q` has two more points than the dimension of the space, and `c` is their affine
relation, which is unique up to a factor and has no vanishing coefficient. -/
structure IsCircuit (Q : Finset E) (c : E → ℝ) : Prop where
  card_eq : Q.card = finrank ℝ E + 2
  sum_eq_zero : ∑ q ∈ Q, c q = 0
  sum_smul_eq_zero : ∑ q ∈ Q, c q • q = 0
  ne_zero : ∀ q ∈ Q, c q ≠ 0
  affineIndependent : ∀ q ∈ Q, AffineIndependent ℝ ((↑) : Q.erase q → E)

theorem IsCircuit.neg {Q : Finset E} {c : E → ℝ} (h : IsCircuit Q c) : IsCircuit Q (-c) where
  card_eq := h.card_eq
  sum_eq_zero := by simp [h.sum_eq_zero]
  sum_smul_eq_zero := by simp [h.sum_smul_eq_zero]
  ne_zero q hq := neg_ne_zero.2 (h.ne_zero q hq)
  affineIndependent := h.affineIndependent

/-- A *linear Pachner move* of a complex with simplices of top dimension: the faces of a simplex
`Q` on one side of their relation, which are those that `T` contains, are replaced by those on the
other side.  No face of `Q` lies in the family `Y`. -/
def IsMove (Y : Set (Finset E)) (T T' : Chain E) : Prop :=
  ∃ Q c, IsCircuit Q c ∧ (∀ q ∈ Q, Q.erase q ∉ Y ∧ T (Q.erase q) = if 0 < c q then 1 else 0) ∧
    T' = T + bd (simplex Q)

/-- Chains of linear Pachner moves none of whose simplices lies in `Y`. -/
abbrev Moves (Y : Set (Finset E)) : Chain E → Chain E → Prop := Relation.ReflTransGen (IsMove Y)

variable {Y Y' : Set (Finset E)} {T T' : Chain E}

theorem IsMove.symm (h : IsMove Y T T') : IsMove Y T' T := by
  obtain ⟨Q, c, hc, hQ, rfl⟩ := h
  refine ⟨Q, -c, hc.neg, fun q hq => ⟨(hQ q hq).1, ?_⟩, ?_⟩
  · have h₁ : bd (simplex Q) (Q.erase q) = 1 := by
      rw [bd_simplex_apply, if_pos ⟨q, hq, rfl⟩]
    rw [Finsupp.add_apply, (hQ q hq).2, h₁]
    rcases (hc.ne_zero q hq).lt_or_gt with h | h
    · rw [if_neg h.not_gt, if_pos (by simpa using h), zero_add]
    · rw [if_pos h, if_neg (by simpa using h.le)]
      decide
  · rw [add_assoc, ZModModule.add_self, add_zero]

theorem Moves.symm (h : Moves Y T T') : Moves Y T' T := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

theorem IsMove.mono (hY : Y' ⊆ Y) : IsMove Y T T' → IsMove Y' T T' := fun ⟨Q, c, hc, hQ, h⟩ =>
  ⟨Q, c, hc, fun q hq => ⟨fun hq' => (hQ q hq).1 (hY hq'), (hQ q hq).2⟩, h⟩

theorem Moves.mono (hY : Y' ⊆ Y) (h : Moves Y T T') : Moves Y' T T' :=
  Relation.ReflTransGen.mono (fun _ _ => IsMove.mono hY) _ _ h

/-- A move keeps the boundary. -/
theorem IsMove.bd_eq (h : IsMove Y T T') : bd T' = bd T := by
  obtain ⟨Q, c, -, -, rfl⟩ := h
  rw [map_add, bd_bd, add_zero]

theorem Moves.bd_eq (h : Moves Y T T') : bd T' = bd T := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.bd_eq.trans ih

/-- Simplices that no move touches may be added. -/
theorem Moves.add {R : Chain E} (h : Moves (Y ∪ R.support) T T') : Moves Y (T + R) (T' + R) := by
  refine Relation.ReflTransGen.lift (· + R) ?_ _ _ h
  rintro T _ ⟨Q, c, hc, hQ, rfl⟩
  refine ⟨Q, c, hc, fun q hq => ⟨fun hq' => (hQ q hq).1 (.inl hq'), ?_⟩, add_right_comm _ _ _⟩
  have : R (Q.erase q) = 0 := Finsupp.notMem_support_iff.1 fun h' => (hQ q hq).1 (.inr h')
  rw [Finsupp.add_apply, this, add_zero, (hQ q hq).2]

end

end DefectTQFT.Linear
