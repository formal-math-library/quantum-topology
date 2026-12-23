import Canon.GroupTheory.Coxeter.Basic
import Canon.GroupTheory.Coxeter.LongestElement
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card


open scoped Pointwise

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

def graph : SimpleGraph B where
  Adj i i' := i ≠ i' ∧ M i i' ≠ 2
  symm := ⟨fun i i' h ↦ ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def fullSubgraph (I : Set B) : SimpleGraph I := (M.restrict I).graph

open scoped Classical in
noncomputable def ofSimpleGraph {B : Type*} (G : SimpleGraph B) : CoxeterMatrix B where
  M := Matrix.of fun i i' ↦ if i = i' then 1 else if G.Adj i i' then 3 else 2
  isSymm := Matrix.IsSymm.ext fun i i' ↦ by
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all only [eq_comm, G.adj_comm, not_true_eq_false]
  diagonal i := by simp only [Matrix.of_apply, if_true]
  off_diagonal i i' h := by simp only [Matrix.of_apply, h, if_false]; split_ifs <;> decide

def IsIrreducible : Prop := M.graph.Connected

def IsIntegral : Prop := ∀ i i', i ≠ i' → M.entryENat i i' ∈ ({2, 3, 4, 6, ⊤} : Set ℕ∞)

def IsRightAngled : Prop := ∀ i i', i ≠ i' → M.entryENat i i' = 2 ∨ M.entryENat i i' = ⊤

def IsExtraLarge : Prop := ∀ i i', i ≠ i' → 4 ≤ M.entryENat i i'

noncomputable def maxEntry (I I' : Set B) : ℕ∞ := ⨆ i ∈ I, ⨆ i' ∈ I', M.entryENat i i'

abbrev ThreeArmVertex (p q r : ℕ) : Type := Option (Σ a : Fin 3, Fin (![p, q, r] a - 1))

def threeArmGraph (p q r : ℕ) : SimpleGraph (ThreeArmVertex p q r) :=
  let pos : ThreeArmVertex p q r → Option (Fin 3) × ℕ :=
    fun x ↦ x.elim (none, 0) fun v ↦ (some v.1, (v.2 : ℕ) + 1)
  SimpleGraph.fromRel fun x y ↦
    (pos y).2 = (pos x).2 + 1 ∧ ((pos x).1 = none ∨ (pos x).1 = (pos y).1)

noncomputable def threeArm (p q r : ℕ) : CoxeterMatrix (ThreeArmVertex p q r) :=
  ofSimpleGraph (threeArmGraph p q r)

noncomputable def affineE₆ : CoxeterMatrix (ThreeArmVertex 3 3 3) := threeArm 3 3 3

noncomputable def affineE₇ : CoxeterMatrix (ThreeArmVertex 4 4 2) := threeArm 4 4 2

noncomputable def affineE₈ : CoxeterMatrix (ThreeArmVertex 6 3 2) := threeArm 6 3 2

@[simp] theorem graph_adj (i i' : B) : M.graph.Adj i i' ↔ i ≠ i' ∧ M i i' ≠ 2 := Iff.rfl

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def diagramAutGroup : Subgroup (MulAut W) :=
  MulAction.stabilizer (MulAut W) (Set.range cs.simple)

open scoped Classical in
noncomputable def foldedEntry (I I' : Set B) : ℕ∞ :=
  let m := M.maxEntry I I
  let m' := M.maxEntry I' I'
  let μ := M.maxEntry I I'
  let p : ℕ := max I.ncard I'.ncard / min I.ncard I'.ncard
  if I = I' then 1
  else if ¬ Finite (cs.parabolicSubgroup (I ∪ I')) then ⊤
  else if μ = 2 then 2
  else if μ = 3 ∧ (p = 2 ∨ p = 3) then ((2 * p : ℕ) : ℕ∞)
  else if μ = 3 ∧ p = 1 ∧ (m = 4 ∧ m' = 2 ∨ m = 2 ∧ m' = 4) then 8
  else if μ = 3 ∧ p = 1 ∧ (m = 3 ∧ m' = 2 ∨ m = 2 ∧ m' = 3) then 4
  else μ

def foldedRelations (τ : MulAut W) : Set (FreeGroup (cs.finiteOrbitParabolics τ)) :=
  {x | ∃ (I I' : cs.finiteOrbitParabolics τ) (n : ℕ),
    cs.foldedEntry I I' = n ∧ x = (FreeGroup.of I * FreeGroup.of I') ^ n}

def FoldedGroup (τ : MulAut W) : Type _ := PresentedGroup (cs.foldedRelations τ)
deriving Group

def foldedGenerator (τ : MulAut W) (I : cs.finiteOrbitParabolics τ) : cs.FoldedGroup τ :=
  PresentedGroup.of I

end CoxeterSystem

namespace CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)

def h₄Generator : Fin 4 → W :=
  ![cs.simple 7 * cs.simple 0, cs.simple 6 * cs.simple 2, cs.simple 5 * cs.simple 3,
    cs.simple 4 * cs.simple 1]

def h₄Subgroup : Subgroup W := Subgroup.closure (Set.range cs.h₄Generator)

end CoxeterSystem
