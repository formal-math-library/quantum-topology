/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.MutationFinite.Basic

/-!
# Mutations of seeds with coefficients in a semifield: basic lemmas

Mutation is an involution, so being reachable is an equivalence relation, reachable seeds have
the same cluster variables, and the exchange matrices of reachable seeds are reached from one
another by matrix mutations.
-/

namespace Cluster

namespace SemifieldSeed

open ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse of an element of a semifield, plus one, is the sum with one times the inverse. -/
theorem inv_add_one (a : P) : a⁻¹ + 1 = (a + 1) * a⁻¹ := by
  rw [CoefficientSemifield.add_mul, one_mul, mul_inv_cancel, add_comm]

/-- The exchange matrix of a mutation has the opposite column at the direction of mutation. -/
theorem mutate_B_col (S : SemifieldSeed P F ι) (k i : ι) : (S.mutate k).B i k = -S.B i k := by
  simp [mutate, matrixMutation]

/-- The exchange matrix of a mutation has the opposite row at the direction of mutation. -/
theorem mutate_B_row (S : SemifieldSeed P F ι) (k j : ι) : (S.mutate k).B k j = -S.B k j := by
  simp [mutate, matrixMutation]

/-- The coefficient of the mutated seed at the direction of mutation. -/
theorem mutate_y_self (S : SemifieldSeed P F ι) (k : ι) : (S.mutate k).y k = (S.y k)⁻¹ := by
  simp [mutate]

/-- Seed mutation is an involution. -/
theorem mutate_mutate (S : SemifieldSeed P F ι) (k : ι) : (S.mutate k).mutate k = S := by
  refine SemifieldSeed.ext ?_ ?_ ?_
  · funext i
    change Function.update (S.mutate k).x k ((S.mutate k).exchangeVariable k) i = S.x i
    rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self]
      set M : F := ∏ l, S.x l ^ (S.B l i).toNat with hM
      set M' : F := ∏ l, S.x l ^ (-S.B l i).toNat with hM'
      have hx : ∀ l, l ≠ i → (S.mutate i).x l = S.x l := fun l hl =>
        Function.update_of_ne hl _ _
      have h1 : ∏ l, (S.mutate i).x l ^ ((S.mutate i).B l i).toNat = M' := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rcases eq_or_ne l i with rfl | hl
        · simp [mutate_B_col, S.B_self]
        · rw [hx l hl, mutate_B_col]
      have h2 : ∏ l, (S.mutate i).x l ^ (-(S.mutate i).B l i).toNat = M := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rcases eq_or_ne l i with rfl | hl
        · simp [mutate_B_col, S.B_self]
        · rw [hx l hl, mutate_B_col, neg_neg]
      have h3 : (S.mutate i).x i = S.exchangeVariable i := Function.update_self _ _ _
      have hc : ∀ a : P, (coeff a : F) ≠ 0 := fun a => ((Group.isUnit a).map coeff).ne_zero
      have h4 : coeff (S.y i)⁻¹ * coeff (S.y i) = (1 : F) := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [exchangeVariable, h1, h2, h3, mutate_y_self, inv_add_one, map_mul]
      conv_rhs => rw [S.x_eq_div i, ← hM, ← hM']
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (hc _) (hc _)) (S.exchangeVariable_ne_zero i))
        (mul_ne_zero (hc _) (S.exchangeVariable_ne_zero i))]
      linear_combination (-(M * coeff (S.y i + 1) * S.exchangeVariable i)) * h4
    · rw [Function.update_of_ne hi]
      exact Function.update_of_ne hi _ _
  · funext j
    change (if j = k then ((S.mutate k).y k)⁻¹ else (S.mutate k).y j *
      (S.mutate k).y k ^ max ((S.mutate k).B k j) 0 *
      ((S.mutate k).y k + 1) ^ (-(S.mutate k).B k j)) = S.y j
    by_cases hj : j = k
    · subst hj
      simp [mutate_y_self]
    · rw [if_neg hj, mutate_y_self, mutate_B_row, inv_add_one, neg_neg, mul_zpow, inv_zpow,
        inv_zpow]
      simp only [mutate, if_neg hj]
      have : max (S.B k j) 0 = max (-S.B k j) 0 + S.B k j := by omega
      rw [this, zpow_add, zpow_neg]
      simp [mul_comm, mul_left_comm, mul_assoc]
  · exact matrixMutation_matrixMutation id S.B k

/-- A seed reaches its mutations. -/
theorem reachable_mutate (S : SemifieldSeed P F ι) (k : ι) : Reachable S (S.mutate k) :=
  Relation.ReflTransGen.single ⟨k, rfl⟩

/-- Every seed reaches itself. -/
theorem Reachable.refl (S : SemifieldSeed P F ι) : Reachable S S :=
  Relation.ReflTransGen.refl

/-- Being reachable is transitive. -/
theorem Reachable.trans {S T U : SemifieldSeed P F ι} (h : Reachable S T) (h' : Reachable T U) :
    Reachable S U :=
  Relation.ReflTransGen.trans h h'

/-- Being reachable is symmetric, as mutation is an involution. -/
theorem Reachable.symm {S T : SemifieldSeed P F ι} (h : Reachable S T) : Reachable T S := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨k, (mutate_mutate _ k).symm⟩ ih

/-- The exchange matrices of reachable seeds are reached by matrix mutations. -/
theorem Reachable.reach_B {S T : SemifieldSeed P F ι} (h : Reachable S T) :
    Quiv.Reach S.B T.B := by
  induction h with
  | refl => exact Quiv.Reach.refl _
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := hst
    exact ih.trans (Quiv.Reach.step _ k)

/-- Every matrix reached from the exchange matrix of a seed is that of a reachable seed. -/
theorem exists_reachable_B {S : SemifieldSeed P F ι} {B : Matrix ι ι ℤ}
    (h : Quiv.Reach S.B B) : ∃ T, Reachable S T ∧ T.B = B := by
  induction h with
  | refl => exact ⟨S, Reachable.refl S, rfl⟩
  | tail _ hst ih =>
    obtain ⟨T, hT, rfl⟩ := ih
    obtain ⟨k, rfl⟩ := hst
    exact ⟨T.mutate k, hT.trans (T.reachable_mutate k), rfl⟩

/-- An element is a cluster variable exactly when it occurs in the cluster of a reachable seed. -/
theorem mem_clusterVariables {S₀ : SemifieldSeed P F ι} {z : F} :
    z ∈ S₀.clusterVariables ↔ ∃ S, Reachable S₀ S ∧ ∃ i, S.x i = z := by
  simp [clusterVariables]

/-- Reachable seeds have the same cluster variables. -/
theorem Reachable.clusterVariables_eq {S T : SemifieldSeed P F ι} (h : Reachable S T) :
    T.clusterVariables = S.clusterVariables := by
  ext z
  simp only [mem_clusterVariables]
  exact ⟨fun ⟨U, hU, hz⟩ => ⟨U, h.trans hU, hz⟩, fun ⟨U, hU, hz⟩ => ⟨U, h.symm.trans hU, hz⟩⟩

/-- Finitely many reachable seeds give finitely many cluster variables. -/
theorem finite_clusterVariables_of_finite_reachable {S : SemifieldSeed P F ι}
    (h : {T | Reachable S T}.Finite) : S.clusterVariables.Finite :=
  h.biUnion fun T _ => Set.finite_range T.x

end SemifieldSeed

end Cluster
