import Canon.Computability.ArithmeticComplexity
import Mathlib.Data.Tree.Basic


namespace Computability.RecursionTreeWidening

variable {α : Type*}

def pairCalls (step : α → Option (α × α)) (a : α) : List α :=
  match step a with
  | none => []
  | some (b, c) => [b, c]

theorem mem_pairCalls_fst {step : α → Option (α × α)} {a b c : α} (h : step a = some (b, c)) :
    b ∈ pairCalls step a := by
  simp [pairCalls, h]

theorem mem_pairCalls_snd {step : α → Option (α × α)} {a b c : α} (h : step a = some (b, c)) :
    c ∈ pairCalls step a := by
  simp [pairCalls, h]

def printedTree (step : α → Option (α × α)) (hwf : WellFounded fun b a => b ∈ pairCalls step a) :
    α → BinaryTree α :=
  hwf.fix fun a ih =>
    match h : step a with
    | none => .node a .nil .nil
    | some (b, c) => .node a (ih b (mem_pairCalls_fst h)) (ih c (mem_pairCalls_snd h))

theorem printedTree_of_none {step : α → Option (α × α)}
    (hwf : WellFounded fun b a => b ∈ pairCalls step a) {a : α} (h : step a = none) :
    printedTree step hwf a = .node a .nil .nil := by
  unfold printedTree
  rw [WellFounded.fix_eq]
  split
  · rfl
  · simp_all

theorem printedTree_of_some {step : α → Option (α × α)}
    (hwf : WellFounded fun b a => b ∈ pairCalls step a) {a b c : α} (h : step a = some (b, c)) :
    printedTree step hwf a = .node a (printedTree step hwf b) (printedTree step hwf c) := by
  conv_lhs => unfold printedTree
  rw [WellFounded.fix_eq]
  split
  · simp_all
  · rename_i b' c' h'
    rw [h] at h'
    cases h'
    rfl

def toRose : BinaryTree α → List (RecursionTree α)
  | .nil => []
  | .node a l r => [.node a (toRose l ++ toRose r)]

theorem recursionTree_unfold (calls : α → List α) (hwf : WellFounded fun b a => b ∈ calls a)
    (a : α) : recursionTree calls hwf a = .node a ((calls a).map (recursionTree calls hwf)) := by
  unfold recursionTree
  rw [WellFounded.fix_eq]
  exact congrArg _ List.attach_map_val

theorem toRose_eq_recursionTree_iff (step : α → Option (α × α))
    (hwf : WellFounded fun b a => b ∈ pairCalls step a) (a : α) (T : BinaryTree α) :
    toRose T = [recursionTree (pairCalls step) hwf a] ↔ T = printedTree step hwf a := by
  constructor
  · induction T generalizing a with
    | nil => simp [toRose]
    | node x l r ihl ihr =>
      intro hT
      rw [recursionTree_unfold] at hT
      simp only [toRose, List.cons.injEq, RecursionTree.node.injEq, and_true] at hT
      obtain ⟨rfl, hT⟩ := hT
      cases h : step x with
      | none =>
        rw [printedTree_of_none hwf h]
        simp only [pairCalls, h, List.map_nil, List.append_eq_nil_iff] at hT
        cases l <;> cases r <;> simp_all [toRose]
      | some p =>
        obtain ⟨b, c⟩ := p
        rw [printedTree_of_some hwf h]
        simp only [pairCalls, h, List.map_cons, List.map_nil] at hT
        cases l with
        | nil => cases r <;> simp [toRose] at hT
        | node v l₁ r₁ =>
          cases r with
          | nil => simp [toRose] at hT
          | node w l₂ r₂ =>
            simp only [toRose, List.cons_append, List.nil_append, List.cons.injEq,
              and_true] at hT
            rw [ihl b (by simp only [toRose, hT.1]), ihr c (by simp only [toRose, hT.2])]
  · rintro rfl
    induction a using hwf.induction with
    | h a ih =>
      rw [recursionTree_unfold]
      cases h : step a with
      | none =>
        rw [printedTree_of_none hwf h]
        simp [toRose, pairCalls, h]
      | some p =>
        obtain ⟨b, c⟩ := p
        rw [printedTree_of_some hwf h]
        simp only [toRose, pairCalls, h, List.map_cons, List.map_nil,
          ih b (mem_pairCalls_fst h), ih c (mem_pairCalls_snd h), List.cons_append,
          List.nil_append]

theorem depth_recursionTree_pairCalls (step : α → Option (α × α))
    (hwf : WellFounded fun b a => b ∈ pairCalls step a) (a : α) :
    (recursionTree (pairCalls step) hwf a).depth + 1 = (printedTree step hwf a).height := by
  induction a using hwf.induction with
  | h a ih =>
    rw [recursionTree_unfold]
    cases h : step a with
    | none =>
      rw [printedTree_of_none hwf h]
      simp [pairCalls, h, RecursionTree.depth]
    | some p =>
      obtain ⟨b, c⟩ := p
      rw [printedTree_of_some hwf h]
      have hb := ih b (mem_pairCalls_fst h)
      have hc := ih c (mem_pairCalls_snd h)
      simp only [pairCalls, h, List.map_cons, List.map_nil, RecursionTree.depth,
        List.foldr_cons, List.foldr_nil, BinaryTree.height] at hb hc ⊢
      omega

def triCalls (n : ℕ) : List ℕ := if 3 ≤ n then [n - 1, n - 2, n - 3] else []

theorem triCalls_wf : WellFounded fun b a => b ∈ triCalls a :=
  Subrelation.wf (fun {b a} h => by
    simp only [triCalls] at h
    split_ifs at h with h3 <;> simp at h
    omega) (wellFounded_lt (α := ℕ))

theorem recursionTree_triCalls :
    recursionTree triCalls triCalls_wf 3 = .node 3 [.node 2 [], .node 1 [], .node 0 []] ∧
      ∀ T : BinaryTree ℕ, toRose T ≠ [recursionTree triCalls triCalls_wf 3] := by
  have h3 :
      recursionTree triCalls triCalls_wf 3 = .node 3 [.node 2 [], .node 1 [], .node 0 []] := by
    simp [recursionTree_unfold, triCalls]
  refine ⟨h3, fun T hT => ?_⟩
  rw [h3] at hT
  cases T with
  | nil => simp [toRose] at hT
  | node x l r =>
    cases l <;> cases r <;> simp [toRose] at hT

end Computability.RecursionTreeWidening
