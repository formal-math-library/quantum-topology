import Canon.Analysis.Complex.TopologicalRecursion.Diagram
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex Filter Topology Manifold BinaryTree
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion.DiagramSanity

theorem numNodes_eq_zero : ∀ {t : BinaryTree Unit}, t.numNodes = 0 → t = nil
  | nil, _ => rfl
  | node _ _ _, h => by simp at h

theorem numNodes_eq_one : ∀ {t : BinaryTree Unit}, t.numNodes = 1 → t = node () nil nil
  | nil, h => by simp at h
  | node () l r, h => by
    simp only [numNodes] at h
    rw [numNodes_eq_zero (t := l) (by omega), numNodes_eq_zero (t := r) (by omega)]

theorem numNodes_eq_two : ∀ {t : BinaryTree Unit}, t.numNodes = 2 →
    t = node () (node () nil nil) nil ∨ t = node () nil (node () nil nil)
  | nil, h => by simp at h
  | node () l r, h => by
    simp only [numNodes] at h
    rcases (by omega : l.numNodes = 1 ∧ r.numNodes = 0 ∨ l.numNodes = 0 ∧ r.numNodes = 1) with
      ⟨hl, hr⟩ | ⟨hl, hr⟩
    · left; rw [numNodes_eq_one hl, numNodes_eq_zero hr]
    · right; rw [numNodes_eq_zero hl, numNodes_eq_one hr]

/-- The planar binary trees with three nodes: left-left, left-right, right-left, right-right
chains, and the balanced tree. -/
abbrev tA : BinaryTree Unit := node () (node () (node () nil nil) nil) nil
abbrev tB : BinaryTree Unit := node () (node () nil (node () nil nil)) nil
abbrev tC : BinaryTree Unit := node () nil (node () (node () nil nil) nil)
abbrev tD : BinaryTree Unit := node () nil (node () nil (node () nil nil))
abbrev tE : BinaryTree Unit := node () (node () nil nil) (node () nil nil)

theorem numNodes_eq_three : ∀ {t : BinaryTree Unit}, t.numNodes = 3 →
    t = tA ∨ t = tB ∨ t = tC ∨ t = tD ∨ t = tE
  | nil, h => by simp at h
  | node () l r, h => by
    simp only [numNodes] at h
    rcases (by omega : l.numNodes = 2 ∧ r.numNodes = 0 ∨ l.numNodes = 1 ∧ r.numNodes = 1 ∨
      l.numNodes = 0 ∧ r.numNodes = 2) with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [numNodes_eq_zero hr]; rcases numNodes_eq_two hl with rfl | rfl <;> decide
    · rw [numNodes_eq_one hl, numNodes_eq_one hr]; decide
    · rw [numNodes_eq_zero hl]; rcases numNodes_eq_two hr with rfl | rfl <;> decide

instance (g k : ℕ) (G : TrivalentGraph g k) : Decidable G.IsAdmissible := by
  delta TrivalentGraph.IsAdmissible; infer_instance

/-- Inner edges of a matching of four slots join distinct slots symmetrically. -/
def Laws4 (f : Fin 4 → Fin 0 ⊕ Fin 4) : Prop := ∀ s u : Fin 4, f s = .inr u → u ≠ s ∧ f u = .inr s

instance : DecidablePred Laws4 := fun f => by delta Laws4; infer_instance

/-- The graphs with no leaves and two inner edges on the five skeletons. -/
def mkA (f : Fin 4 → Fin 0 ⊕ Fin 4) (hf : Laws4 f) : TrivalentGraph 2 0 :=
  ⟨tA, by decide, by decide, f, hf, fun i => i.elim0⟩
def mkB (f : Fin 4 → Fin 0 ⊕ Fin 4) (hf : Laws4 f) : TrivalentGraph 2 0 :=
  ⟨tB, by decide, by decide, f, hf, fun i => i.elim0⟩
def mkC (f : Fin 4 → Fin 0 ⊕ Fin 4) (hf : Laws4 f) : TrivalentGraph 2 0 :=
  ⟨tC, by decide, by decide, f, hf, fun i => i.elim0⟩
def mkD (f : Fin 4 → Fin 0 ⊕ Fin 4) (hf : Laws4 f) : TrivalentGraph 2 0 :=
  ⟨tD, by decide, by decide, f, hf, fun i => i.elim0⟩
def mkE (f : Fin 4 → Fin 0 ⊕ Fin 4) (hf : Laws4 f) : TrivalentGraph 2 0 :=
  ⟨tE, by decide, by decide, f, hf, fun i => i.elim0⟩

/-- The admissible matchings on the left-left chain (slots `b_L, b_R, a_R, r_R`) whose first
slot is joined to the second: only the two loops. A step of (4-37). Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tA1 : ∀ b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![.inr 1, b, c, d],
    (mkA ![.inr 1, b, c, d] hf).IsAdmissible → b = .inr 0 ∧ c = .inr 3 ∧ d = .inr 2 := by
  decide +kernel

/-- On the left-left chain, first slot joined to the third: only the crossing pair. Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tA2 : ∀ b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![.inr 2, b, c, d],
    (mkA ![.inr 2, b, c, d] hf).IsAdmissible → b = .inr 3 ∧ c = .inr 0 ∧ d = .inr 1 := by
  decide +kernel

/-- On the left-left chain, first slot joined to the fourth: only the nested pair. Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tA3 : ∀ b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![.inr 3, b, c, d],
    (mkA ![.inr 3, b, c, d] hf).IsAdmissible → b = .inr 2 ∧ c = .inr 1 ∧ d = .inr 0 := by
  decide +kernel

/-- On the left-right chain only the loop at the last vertex with `a`–`r` survives (10); fails
if (10) is dropped. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tB : ∀ a b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![a, b, c, d],
    (mkB ![a, b, c, d] hf).IsAdmissible → a = .inr 3 ∧ b = .inr 2 ∧ c = .inr 1 ∧ d = .inr 0 := by
  decide +kernel

/-- On the right-left chain no matching is admissible (the left slot of the first vertex); fails
if (10) is dropped or left and right are swapped. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tC : ∀ a b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![a, b, c, d],
    ¬ (mkC ![a, b, c, d] hf).IsAdmissible := by
  decide +kernel

/-- On the right-right chain no matching is admissible; fails if (10) is dropped or left
and right are swapped. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tD : ∀ a b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![a, b, c, d],
    ¬ (mkD ![a, b, c, d] hf).IsAdmissible := by
  decide +kernel

/-- On the balanced tree only the two loops survive (9). Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tE : ∀ a b c d : Fin 0 ⊕ Fin 4, ∀ hf : Laws4 ![a, b, c, d],
    (mkE ![a, b, c, d] hf).IsAdmissible → a = .inr 1 ∧ b = .inr 0 ∧ c = .inr 3 ∧ d = .inr 2 := by
  decide +kernel

/-- The five graphs of `G_1^{(2)}`. -/
def gA1 : TrivalentGraph 2 0 := mkA ![.inr 1, .inr 0, .inr 3, .inr 2] (by decide)
def gA2 : TrivalentGraph 2 0 := mkA ![.inr 2, .inr 3, .inr 0, .inr 1] (by decide)
def gA3 : TrivalentGraph 2 0 := mkA ![.inr 3, .inr 2, .inr 1, .inr 0] (by decide)
def gB : TrivalentGraph 2 0 := mkB ![.inr 3, .inr 2, .inr 1, .inr 0] (by decide)
def gE : TrivalentGraph 2 0 := mkE ![.inr 1, .inr 0, .inr 3, .inr 2] (by decide)

theorem eq_vec4 {β : Type*} (f : Fin 4 → β) : f = ![f 0, f 1, f 2, f 3] := by
  funext s; fin_cases s <;> rfl

/-- Test (4-37): `G_1^{(2)}(p)` is exactly the five graphs above. Fails if loops are excluded, the vertex count is `2g + k`, left and right are swapped, or (9)-(10) are not
imposed. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem trivalentGraphs_two_zero : trivalentGraphs 2 0 = {gA1, gA2, gA3, gB, gE} := by
  ext G
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hG
    obtain ⟨t, ht, hn, f, hf, hu⟩ := G
    rcases numNodes_eq_three (by omega : t.numNodes = 3) with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 0 ⊕ Fin 4, f = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4 f⟩
      rcases a with i | j
      · exact i.elim0
      fin_cases j
      · exact ((hf ⟨0, by decide⟩ ⟨0, by decide⟩ rfl).1 rfl).elim
      · obtain ⟨rfl, rfl, rfl⟩ := decorations_tA1 b c d hf hG
        exact Or.inl rfl
      · obtain ⟨rfl, rfl, rfl⟩ := decorations_tA2 b c d hf hG
        exact Or.inr (Or.inl rfl)
      · obtain ⟨rfl, rfl, rfl⟩ := decorations_tA3 b c d hf hG
        exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 0 ⊕ Fin 4, f = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4 f⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := decorations_tB a b c d hf hG
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 0 ⊕ Fin 4, f = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4 f⟩
      exact (decorations_tC a b c d hf hG).elim
    · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 0 ⊕ Fin 4, f = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4 f⟩
      exact (decorations_tD a b c d hf hG).elim
    · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 0 ⊕ Fin 4, f = ![a, b, c, d] :=
        ⟨_, _, _, _, eq_vec4 f⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := decorations_tE a b c d hf hG
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> (change TrivalentGraph.IsAdmissible _; decide)

/-- Decidable data recording a graph of `G_1^{(2)}`. -/
def code (G : TrivalentGraph 2 0) : BinaryTree Unit × List (Fin 0 ⊕ ℕ) :=
  (G.skeleton, List.ofFn fun s => (G.slot s).map id Fin.val)

theorem ne_of_code {G G' : TrivalentGraph 2 0} (h : code G ≠ code G') : G ≠ G' :=
  fun e => h (by rw [e])

/-- Test (4-37): `|G_1^{(2)}(p)| = 5` (13 without (10), 15 without (9) and
(10)).
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem ncard_trivalentGraphs_two_zero : (trivalentGraphs 2 0).ncard = 5 := by
  rw [trivalentGraphs_two_zero, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  all_goals (repeat' constructor) <;> exact ne_of_code (by decide)

/-- The one-vertex graph with a loop, the graph of `W_1^{(1)}`. -/
def loopGraph : TrivalentGraph 1 0 :=
  ⟨node () nil nil, by decide, by decide, (![.inr 1, .inr 0] : Fin 2 → Fin 0 ⊕ Fin 2),
    (by decide : ∀ s t : Fin 2, (![.inr 1, .inr 0] : Fin 2 → Fin 0 ⊕ Fin 2) s = .inr t →
      t ≠ s ∧ (![.inr 1, .inr 0] : Fin 2 → Fin 0 ⊕ Fin 2) t = .inr s), fun i => i.elim0⟩

/-- A loop joins a vertex to itself, its own ancestor: the loop graph lies in `G_1^{(1)}`; fails
if ancestry is strict or if membership is not admissibility. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem loopGraph_mem : loopGraph ∈ trivalentGraphs 1 0 := by
  change TrivalentGraph.IsAdmissible _; decide

/-- Degenerate: `G_2^{(0)}` is empty (the root edge is arrowed, a leaf edge is not); fails if
the vertex count is `2g + k`. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem isEmpty_trivalentGraph_zero_one : IsEmpty (TrivalentGraph 0 1) :=
  ⟨fun G => G.skeleton_ne_nil (numNodes_eq_zero (by have := G.numNodes_add_one; omega))⟩

/-- The planar binary trees with two nodes: the left and the right chain. -/
abbrev tL : BinaryTree Unit := node () (node () nil nil) nil
abbrev tR : BinaryTree Unit := node () nil (node () nil nil)

/-- Inner edges of a matching of three slots join distinct slots symmetrically. -/
def Laws3 (f : Fin 3 → Fin 1 ⊕ Fin 3) : Prop := ∀ s u : Fin 3, f s = .inr u → u ≠ s ∧ f u = .inr s

instance : DecidablePred Laws3 := fun f => by delta Laws3; infer_instance

/-- The leaf `p₁` ends exactly one edge (the unfolded form of `∃!`, so that it is decidable). -/
def Leaf3 (f : Fin 3 → Fin 1 ⊕ Fin 3) : Prop :=
  ∀ i : Fin 1, ∃ s, f s = .inl i ∧ ∀ t, f t = .inl i → t = s

instance : DecidablePred Leaf3 := fun f => by delta Leaf3; infer_instance

/-- The graphs with one leaf and one inner edge on the two skeletons: `G_2^{(1)}(p, p₁)`.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def mkL (f : Fin 3 → Fin 1 ⊕ Fin 3) (hf : Laws3 f) (hu : Leaf3 f) : TrivalentGraph 1 1 :=
  ⟨tL, by decide, by decide, f, hf, fun i => hu i⟩
def mkR (f : Fin 3 → Fin 1 ⊕ Fin 3) (hf : Laws3 f) (hu : Leaf3 f) : TrivalentGraph 1 1 :=
  ⟨tR, by decide, by decide, f, hf, fun i => hu i⟩

/-- The four graphs of `G_2^{(1)}(p, p₁)`: on the left chain (slots `v₂ left, v₂ right, v₁ right`)
the loop at `v₂` with the leaf at `v₁`, and the two edges from the right slot of `v₁` to a slot of
`v₂` with the other slot of `v₂` the leaf; on the right chain the leaf at `v₁` and the loop at `v₂`.
These are the terms `W_1^{(1)}(q) W_2^{(0)}(q̄, p₁)`, `W_3^{(0)}(q, q̄, p₁)` and
`W_1^{(1)}(q̄) W_2^{(0)}(q, p₁)` of the recursion for `W_2^{(1)}`.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def hL1 : TrivalentGraph 1 1 := mkL ![.inr 1, .inr 0, .inl 0] (by decide) (by decide)
def hL2 : TrivalentGraph 1 1 := mkL ![.inr 2, .inl 0, .inr 0] (by decide) (by decide)
def hL3 : TrivalentGraph 1 1 := mkL ![.inl 0, .inr 2, .inr 1] (by decide) (by decide)
def hR1 : TrivalentGraph 1 1 := mkR ![.inl 0, .inr 2, .inr 1] (by decide) (by decide)

/-- `hL1` has two vertices and three slots, its slot map is as written, and
the loop at `v₂` is the inner edge. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem hL1_numLeaves : hL1.skeleton.numLeaves = 3 := rfl
theorem hL1_numNodes : hL1.skeleton.numNodes = 2 := rfl
theorem hL1_slot : hL1.slot = (![.inr 1, .inr 0, .inl 0] : Fin 3 → Fin 1 ⊕ Fin 3) := rfl
theorem hL1_slotAddress : hL1.slotAddress (0 : Fin 3) = [false, false] ∧
    hL1.slotAddress (1 : Fin 3) = [false, true] ∧ hL1.slotAddress (2 : Fin 3) = [true] := by
  decide

/-- On the left chain exactly three matchings are admissible (the edge from the right slot of `v₁`
to a slot of `v₂` is allowed by (10), `v₂` being the left child). Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tL : ∀ a b c : Fin 1 ⊕ Fin 3, ∀ hf : Laws3 ![a, b, c], ∀ hu : Leaf3 ![a, b, c],
    (mkL ![a, b, c] hf hu).IsAdmissible →
      (a = .inr 1 ∧ b = .inr 0 ∧ c = .inl 0) ∨ (a = .inr 2 ∧ b = .inl 0 ∧ c = .inr 0) ∨
        (a = .inl 0 ∧ b = .inr 2 ∧ c = .inr 1) := by
  decide +kernel

/-- On the right chain only the loop at `v₂` survives: an edge from the left slot of `v₁` to its
right child `v₂` violates (10). Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem decorations_tR : ∀ a b c : Fin 1 ⊕ Fin 3, ∀ hf : Laws3 ![a, b, c], ∀ hu : Leaf3 ![a, b, c],
    (mkR ![a, b, c] hf hu).IsAdmissible → a = .inl 0 ∧ b = .inr 2 ∧ c = .inr 1 := by
  decide +kernel

theorem eq_vec3 {β : Type*} (f : Fin 3 → β) : f = ![f 0, f 1, f 2] := by
  funext s; fin_cases s <;> rfl

/-- `G_2^{(1)}(p, p₁)` is exactly the four graphs above — the graphs of the recursion for
`W_2^{(1)}` (Theorem 4.1 read diagrammatically); fails if (10) is dropped (`tR` would carry
three graphs), if loops are excluded or if the vertex count is `2g + k`. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem trivalentGraphs_one_one : trivalentGraphs 1 1 = {hL1, hL2, hL3, hR1} := by
  ext G
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hG
    obtain ⟨t, ht, hn, f, hf, hu⟩ := G
    rcases numNodes_eq_two (by omega : t.numNodes = 2) with rfl | rfl
    · obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Fin 1 ⊕ Fin 3, f = ![a, b, c] := ⟨_, _, _, eq_vec3 f⟩
      rcases decorations_tL a b c hf hu hG with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Fin 1 ⊕ Fin 3, f = ![a, b, c] := ⟨_, _, _, eq_vec3 f⟩
      obtain ⟨rfl, rfl, rfl⟩ := decorations_tR a b c hf hu hG
      exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> (change TrivalentGraph.IsAdmissible _; decide)

/-- Decidable data recording a graph of `G_2^{(1)}`. -/
def code11 (G : TrivalentGraph 1 1) : BinaryTree Unit × List (Fin 1 ⊕ ℕ) :=
  (G.skeleton, List.ofFn fun s => (G.slot s).map id Fin.val)

theorem ne_of_code11 {G G' : TrivalentGraph 1 1} (h : code11 G ≠ code11 G') : G ≠ G' :=
  fun e => h (by rw [e])

/-- `|G_2^{(1)}(p, p₁)| = 4`, the number of terms of the recursion for `W_2^{(1)}`. Catalogue:
qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
theorem ncard_trivalentGraphs_one_one : (trivalentGraphs 1 1).ncard = 4 := by
  rw [trivalentGraphs_one_one, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  all_goals (repeat' constructor) <;> exact ne_of_code11 (by decide)

/-- The identity chart of `ℂ` is a square-root chart of `z ↦ z²` at `0`. -/
def sqChart : SimpleBranchChart (X := ℂ) (fun z : ℂ => z ^ 2) 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
    rwa [chartAt_self_eq] at this
  mem_source := by simp
  map_base := by simp
  neg_mem_target := by simp
  eq_sq := by simp

theorem extChart_comp (f : ℂ → ℂ) (p : ℂ) : f ∘ (extChartAt 𝓘(ℂ) p).symm = f := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_self (p : ℂ) : extChartAt 𝓘(ℂ) p p = p := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_symm_apply (p z : ℂ) : (extChartAt 𝓘(ℂ) p).symm z = z := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem deriv_sq_plane (z : ℂ) : deriv (fun z : ℂ => z ^ 2) z = 2 * z := by simp

/-- `1/(z - w)²` is analytic in `(z, w)` off the diagonal. -/
theorem analyticAt_inv_sq_sub {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => ((u.1 - u.2) ^ 2)⁻¹) (p, q) :=
  ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))

/-- On `ℂ`, a kernel `b` against `dx ⊗ dx` that is `dz dw/(z - w)²` wherever `dx ≠ 0` has the
double pole of `SpectralCurve.bergman_diag`, with finite part `h = 0`. -/
theorem plane_bergman_diag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (q : ℂ) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun u hne h1 h2 => ?_⟩
  rw [extChart_comp] at h1 h2 ⊢
  rw [extChart_symm_apply, extChart_symm_apply, add_zero]
  exact hb _ _ hne h1 h2

/-- On `ℂ`, the same kernel has no pole off the diagonal (`SpectralCurve.bergman_offDiag`): there
it is `h = 1/(z - w)²` itself. -/
theorem plane_bergman_offDiag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (p q : ℂ) (hpq : p ≠ q) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u := by
  refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, ?_, ?_⟩
  · rw [extChart_self, extChart_self]
    exact analyticAt_inv_sq_sub hpq
  · rw [extChart_self, extChart_self]
    have hne : ∀ᶠ u : ℂ × ℂ in 𝓝 (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    filter_upwards [hne] with u hu h1 h2
    rw [extChart_comp] at h1 ⊢
    rw [extChart_comp] at h2 ⊢
    rw [extChart_symm_apply, extChart_symm_apply]
    exact hb _ _ (sub_ne_zero.1 hu) h1 h2

/-- The kernel of the sphere on `x = z²`, written against `dx ⊗ dx`, is `dz dw/(z - w)²`
wherever `dx ≠ 0`. -/
theorem airy_kernel_mul_deriv (z w : ℂ) (hne : z ≠ w)
    (h1 : deriv (fun z : ℂ => z ^ 2) z ≠ 0) (h2 : deriv (fun z : ℂ => z ^ 2) w ≠ 0) :
    1 / (4 * z * w * (z - w) ^ 2) * deriv (fun z : ℂ => z ^ 2) z *
      deriv (fun z : ℂ => z ^ 2) w = ((z - w) ^ 2)⁻¹ := by
  simp only [deriv_sq_plane] at h1 h2 ⊢
  have hz : z ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  have hw : w ≠ 0 := fun h => h2 (by rw [h, mul_zero])
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- `x = z²`, `y = z` on `ℂ`, branch point `0`, `B = dz dw/(z - w)²` (against `dx ⊗ dx`:
`1/(4 z w (z - w)²)`), `h` forms `du_j = dx`, `Φ = 2z³/3`: the Airy curve of the source (§10.5)
with `h` forms added. -/
def airyCurve (h : ℕ) : SpectralCurve ℂ Unit where
  x z := z ^ 2
  y z := z
  meromorphicAt_x p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_id.pow 2).meromorphicAt
  meromorphicAt_y p := by
    rw [extChart_comp, extChart_self]; exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := by
    rw [extChart_comp, extChart_self, deriv_sq_plane]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨analyticAt_id.pow 2, by simp⟩
    · rintro ⟨-, h⟩
      have : p = 0 := by simpa using h
      exact ⟨(), this.symm⟩
  branchChart _ := sqChart
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => z) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => z) 0 ≠ 0
    simp
  bergman a b := 1 / (4 * a * b * (a - b) ^ 2)
  bergman_symm a b := by rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring]; ring
  bergman_diag := plane_bergman_diag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  bergman_offDiag := plane_bergman_offDiag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) airy_kernel_mul_deriv
  genus := h
  holomorphicForm _ _ := 1
  holomorphicForm_analytic _ p := by
    refine ⟨fun z => 2 * z, by fun_prop, Eventually.of_forall fun z _ => ?_⟩
    rw [extChart_comp, deriv_sq_plane, one_mul]
  primitive z := 2 / 3 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt (fun z : ℂ => 2 / 3 * z ^ 3) (z * (2 * z)) z
    refine ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℂ)).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring

theorem airy_symm (h : ℕ) (i : Unit) (z : ℂ) :
    ((airyCurve h).branchChart i).chart.symm z = z := rfl

theorem airy_bergman (h : ℕ) (a b : ℂ) :
    (airyCurve h).modifiedBergman 0 a b = 1 / (4 * a * b * (a - b) ^ 2) := by
  simp only [SpectralCurve.modifiedBergman, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

/-- `ω(q) = (q - (-q)) dx(q) = 2 q dx(q)` on the Airy data; fails under the opposite
sign `y(q̄) - y(q)`. Catalogue: qt-def-diagrammatic-rule-vertex. -/
theorem airy_vertexAt (h : ℕ) (q : ℂ) : (airyCurve h).vertexAt () q = 2 * q := by
  show q - (-q) = 2 * q
  ring

/-- Test, the source's Eq. (10-87): `dE_q(w) = q dw/(q² - w²)` on the Airy data, written
against `dw = dx(w)/(2w)`, for `w` off the segment from `q` to `q̄`, the integral running from
`q` to `q̄` as in the chart form `SpectralCurve.arrowPropagator` (Basic, footnote 3 to
Eq. (4-3)); fails for the opposite orientation.
Catalogue: qt-def-diagrammatic-rule-arrow-propagator. -/
theorem airy_arrowPropagatorAt (h : ℕ) (q w : ℂ) (hq : q ≠ 0)
    (hqw : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * q ≠ w) :
    (airyCurve h).arrowPropagatorAt 0 () q w * (2 * w) = q / (q ^ 2 - w ^ 2) := by
  show (airyCurve h).arrowPropagator 0 () q w * (2 * w) = _
  have hw : w ≠ 0 := fun e => hqw 0 (by norm_num) (by simp [e])
  have h1 : q - w ≠ 0 := sub_ne_zero.2 fun e => hqw 1 (by norm_num) (by simp [e])
  have h2 : -q - w ≠ 0 := sub_ne_zero.2 fun e => hqw (-1) (by norm_num) (by simp [e])
  have hne : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, (s : ℂ) * q - w ≠ 0 := fun s hs =>
    sub_ne_zero.2 (hqw s (by simpa [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] using hs))
  have hae : ∫ s in (-1 : ℝ)..1, (s : ℂ) * (airyCurve h).modifiedBergman 0
      (((airyCurve h).branchChart ()).chart.symm (s * q)) w =
      ∫ s in (-1 : ℝ)..1, 1 / (4 * q * w * ((s : ℂ) * q - w) ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.volume.ae_ne (0 : ℝ)] with s hs _
    rw [airy_symm, airy_bergman]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -1 / (4 * q ^ 2 * w) * ((s : ℂ) * q - w)⁻¹)
      (1 / (4 * q * w * ((s : ℂ) * q - w) ^ 2)) s := by
    intro s hs
    have hd := ((((hasDerivAt_id (s : ℂ)).mul_const q).sub_const w).inv (hne s hs)).const_mul
      (-1 / (4 * q ^ 2 * w))
    refine (hd.comp_ofReal).congr_deriv ?_
    have := hne s hs
    simp only [id]
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (4 * q * w * ((s : ℂ) * q - w) ^ 2))
      MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have := hne s hs
    simp [hq, hw, this]
  have h3 : q ^ 2 - w ^ 2 ≠ 0 := by
    rw [show q ^ 2 - w ^ 2 = -((q - w) * (-q - w)) by ring]; exact neg_ne_zero.2 (mul_ne_zero h1 h2)
  rw [SpectralCurve.arrowPropagator, hae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  field_simp
  ring

/-- The line-propagator is `B_κ`, not `B`: `1/(4 p q (p - q)²) + 2πi κ₁₁` on the Airy
data with one form; fails under the unmodified kernel.
Catalogue: qt-not-diagrammatic-rule-line-propagator. -/
theorem airy_linePropagator (κ : Matrix (Fin 1) (Fin 1) ℂ) (p q : ℂ) :
    (airyCurve 1).linePropagator κ p q =
      1 / (4 * p * q * (p - q) ^ 2) + 2 * π * I * κ 0 0 := by
  show 1 / (4 * p * q * (p - q) ^ 2) + 2 * π * I * ∑ i, ∑ j, (1 : ℂ) * κ i j * 1 = _
  simp

/-- `dE_q(w)/ω(q) = dw / (2 (q² - w²))` on the Airy data, against `dw = dx(w)/(2w)`;
fails if the kernel multiplies by the vertex.
Catalogue: qt-not-diagrammatic-graphical-notation-for-correlation-functions-an. -/
theorem airy_recursionKernel (h : ℕ) {q : ℂ} (hq : q ≠ 0) (w : ℂ)
    (hqw : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * q ≠ w) :
    (airyCurve h).recursionKernel 0 () q w * (2 * w) = 1 / (2 * (q ^ 2 - w ^ 2)) := by
  have h1 : q - w ≠ 0 := sub_ne_zero.2 fun e => hqw 1 (by norm_num) (by simp [e])
  have h2 : -q - w ≠ 0 := sub_ne_zero.2 fun e => hqw (-1) (by norm_num) (by simp [e])
  have h3 : q ^ 2 - w ^ 2 ≠ 0 := by
    rw [show q ^ 2 - w ^ 2 = -((q - w) * (-q - w)) by ring]; exact neg_ne_zero.2 (mul_ne_zero h1 h2)
  rw [SpectralCurve.recursionKernel, airy_vertexAt, div_mul_eq_mul_div,
    airy_arrowPropagatorAt h q w hq hqw, div_div,
    div_eq_div_iff (mul_ne_zero h3 (mul_ne_zero two_ne_zero hq)) (mul_ne_zero two_ne_zero h3)]
  ring

/-- Non-instance: `Φ = 0` is not a root of the Airy data, `d0 ≠ z · 2z dz`; fails for a vacuous
predicate. Catalogue: qt-def-diagrammatic-rule-root. -/
theorem airy_not_isRoot_zero (h : ℕ) : ¬ (airyCurve h).IsRoot fun _ => 0 := by
  intro hR
  obtain ⟨z, hz, hz0⟩ := ((hR ()).and self_mem_nhdsWithin).exists
  have h1 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) (z * (2 * z)) z := hz
  have h2 := h1.unique (hasDerivAt_const z 0)
  have : z = 0 := by simpa using h2
  exact hz0 this

section Generic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} (S : SpectralCurve X ι) (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ)

theorem conj_branchPoint (i : ι) :
    (S.branchChart i).conj (S.branchPoint i) = S.branchPoint i := by
  rw [SimpleBranchChart.conj, (S.branchChart i).map_base, neg_zero, ← (S.branchChart i).map_base,
    (S.branchChart i).chart.left_inv (S.branchChart i).mem_source]

/-- Degenerate: the vertex vanishes at the branch point, `ω(a_i) = 0`; fails if `q̄` is not the
chart involution or `y(q) + y(q̄)` is taken. Catalogue: qt-def-diagrammatic-rule-vertex. -/
theorem vertexAt_branchPoint (i : ι) : S.vertexAt i (S.branchPoint i) = 0 := by
  rw [SpectralCurve.vertexAt, conj_branchPoint, sub_self]

/-- Agreement with the chart form: `ω_i(z) dz = ω(q) · 2z dz` at `q = z_i⁻¹(z)`; fails under the
opposite sign or a dropped `dx`. Catalogue: qt-def-diagrammatic-rule-vertex. -/
theorem vertex_eq_vertexAt (i : ι) {z : ℂ} (hz : z ∈ (S.branchChart i).chart.target) :
    S.vertex i z = S.vertexAt i ((S.branchChart i).chart.symm z) * (2 * z) := by
  rw [SpectralCurve.vertex, SpectralCurve.vertexAt, SimpleBranchChart.conj,
    (S.branchChart i).chart.right_inv hz]

/-- Degenerate: `dE_{a_i}(p) = 0`, the integration path being a point; fails if the path does
not start at `q`. Catalogue: qt-def-diagrammatic-rule-arrow-propagator. -/
theorem arrowPropagatorAt_branchPoint (i : ι) (p : X) :
    S.arrowPropagatorAt κ i (S.branchPoint i) p = 0 := by
  simp [SpectralCurve.arrowPropagatorAt, SpectralCurve.arrowPropagator,
    (S.branchChart i).map_base]

/-- `dE_{q̄}(p) = -dE_q(p)`: the integral runs between `q` and `q̄`; fails for a fixed base
point of integration. Catalogue: qt-def-diagrammatic-rule-arrow-propagator. -/
theorem arrowPropagatorAt_conj (i : ι) {q : X} (hq : q ∈ (S.branchChart i).chart.source)
    (p : X) : S.arrowPropagatorAt κ i ((S.branchChart i).conj q) p =
      -S.arrowPropagatorAt κ i q p := by
  have hc : (S.branchChart i).chart ((S.branchChart i).conj q) = -(S.branchChart i).chart q :=
    (S.branchChart i).chart.right_inv
      ((S.branchChart i).neg_mem_target _ ((S.branchChart i).chart.map_source hq))
  rw [SpectralCurve.arrowPropagatorAt, SpectralCurve.arrowPropagatorAt, hc,
    SpectralCurve.arrowPropagator, SpectralCurve.arrowPropagator]
  set z := (S.branchChart i).chart q
  set F : ℝ → ℂ := fun s => (s : ℂ) * S.modifiedBergman κ ((S.branchChart i).chart.symm (s * z)) p
    with hF
  have h1 : (fun s : ℝ => (s : ℂ) *
      S.modifiedBergman κ ((S.branchChart i).chart.symm (s * -z)) p) = fun s => -F (-s) := by
    funext s
    simp only [hF, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
  rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
  simp only [neg_neg, neg_sq]
  ring

/-- Agreement: the line-propagator is `W_2^{(0)}`; fails under the unmodified kernel.
Catalogue: qt-not-diagrammatic-rule-line-propagator. -/
theorem linePropagator_eq_correlator [Fintype ι] (p q : X) :
    S.linePropagator κ p q = S.correlator κ 0 1 ![p, q] := by
  simp [SpectralCurve.linePropagator, SpectralCurve.correlator]

/-- For symmetric `κ` the line is unoriented: `B_κ(p, q) = B_κ(q, p)`; fails for an oriented
propagator. Catalogue: qt-not-diagrammatic-rule-line-propagator. -/
theorem linePropagator_symm (hκ : κ.transpose = κ) (p q : X) :
    S.linePropagator κ p q = S.linePropagator κ q p := by
  rw [SpectralCurve.linePropagator, SpectralCurve.linePropagator, SpectralCurve.modifiedBergman,
    SpectralCurve.modifiedBergman, S.bergman_symm p q, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hκ a) b
  rw [Matrix.transpose_apply] at h
  rw [h]
  ring

/-- Agreement: the primitive `Φ` of the spectral curve is a root; fails if `dx = 2z dz` is
forgotten. Catalogue: qt-def-diagrammatic-rule-root. -/
theorem isRoot_primitive : S.IsRoot S.primitive := S.hasDerivAt_primitive

/-- The base point `o` is arbitrary: a root plus a constant is a root; fails if the predicate
pins the value of `Φ` at a base point. Catalogue: qt-def-diagrammatic-rule-root. -/
theorem IsRoot.add_const {Φ : X → ℂ} (hΦ : S.IsRoot Φ) (c : ℂ) : S.IsRoot fun q => Φ q + c :=
  fun i => (hΦ i).mono fun _ hz => hz.add_const c

/-- Agreement with the recursion: `dE_{i,q}(p) dx(q) dx(q̄) / ω_i(q)` is the kernel times
`dx(q̄)`; fails for the wrong orientation or a multiplied vertex. Catalogue:
qt-not-diagrammatic-graphical-notation-for-correlation-functions-an. -/
theorem arrowPropagator_mul_div_vertex (i : ι) {z : ℂ}
    (hz : z ∈ (S.branchChart i).chart.target) (p : X) :
    S.arrowPropagator κ i z p * (2 * z) ^ 2 / S.vertex i z =
      S.recursionKernel κ i ((S.branchChart i).chart.symm z) p * (2 * z) := by
  rw [vertex_eq_vertexAt S i hz, SpectralCurve.recursionKernel, SpectralCurve.arrowPropagatorAt,
    (S.branchChart i).chart.right_inv hz]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rcases eq_or_ne (S.vertexAt i ((S.branchChart i).chart.symm z)) 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem iteratedResidue_of_isEmpty [Fintype ι] [IsEmpty ι] :
    ∀ (n : ℕ) (F : (Fin n → ι) → (Fin n → ℂ) → ℂ), n ≠ 0 → iteratedResidue n F = 0
  | 0, _, h => absurd rfl h
  | n + 1, F, _ => by simp [iteratedResidue]

/-- Degenerate: with no branch points every weight vanishes; fails if the first vertex is not
residued. Catalogue: qt-con-weight-of-a-graph. -/
theorem graphWeight_of_isEmpty [Fintype ι] [IsEmpty ι] {g k : ℕ} (G : TrivalentGraph g k)
    (p : X) (ps : Fin k → X) : S.graphWeight κ G p ps = 0 := by
  have hne : G.skeleton.nodeAddresses ≠ [] := by
    cases h : G.skeleton with
    | nil => exact absurd h G.skeleton_ne_nil
    | node _ l r => simp [BinaryTree.nodeAddresses]
  exact iteratedResidue_of_isEmpty _ _ fun h => hne (List.eq_nil_of_length_eq_zero h)

theorem correlator_zero_one [Fintype ι] (v : Fin 2 → X) :
    S.correlator κ 0 1 v = S.modifiedBergman κ (v 0) (v 1) := by
  simp only [SpectralCurve.correlator]

/-- Agreement with the recursion: the weight of the loop graph is `W_1^{(1)}(p)`; fails for `q`
on the right child, a dropped `(2z)²`, missing vertex addresses, the empty
residue taken as 0, left and right swapped or the slots read right to left.
Catalogue:
qt-con-weight-of-a-graph. -/
theorem graphWeight_loopGraph [Fintype ι] (p : X) :
    S.graphWeight κ loopGraph p ![] = S.correlator κ 1 0 ![p] := by
  have hB : ∀ v : Fin (0 + 1 + 1) → X,
      S.correlator κ 0 (0 + 1) v = S.modifiedBergman κ (v 0) (v 1) :=
    fun v => correlator_zero_one S κ v
  have hJ : ∀ (m : Fin (1 + 1)) (J : Finset (Fin 0)),
      (m.1 = 0 ∧ J.card = 0) ∨ (m.1 = 1 ∧ J.card = 0) := by
    intro m J; have := m.isLt; have := J.card_le_univ; simp only [Fintype.card_fin] at *; omega
  simp only [SpectralCurve.correlator, hJ, dite_true, Finset.sum_const_zero, zero_add,
    one_ne_zero, dite_false, Nat.sub_self, hB, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero]
  change iteratedResidue 1 _ = _
  simp only [iteratedResidue]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext z
  show (∏ j : Fin 1, _) * (∏ s : Fin 2, _) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_two]
  show (2 * z) ^ 2 / S.vertex i z * S.arrowPropagator κ i z p *
    (S.modifiedBergman κ ((S.branchChart i).chart.symm z)
      ((S.branchChart i).chart.symm (-z)) * 1) = _
  ring

/-- The linear extension on a single graph: `w(a G) = a w(G)`; fails if the coefficients are
ignored. Catalogue: qt-con-weight-of-a-graph. -/
theorem graphWeightLinear_single [Fintype ι] {g k : ℕ} (G : TrivalentGraph g k) (a : ℂ) (p : X)
    (ps : Fin k → X) :
    S.graphWeightLinear κ (Finsupp.single G a) p ps = a * S.graphWeight κ G p ps := by
  simp [SpectralCurve.graphWeightLinear, Finsupp.sum_single_index]

end Generic

end TopologicalRecursion.DiagramSanity
