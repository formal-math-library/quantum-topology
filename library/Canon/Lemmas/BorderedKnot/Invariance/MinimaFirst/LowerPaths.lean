/-
The paths of a leftmost minimum spelt by letters.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LowerSteps

/-!
# The paths spelt by letters

A label of a letter at the legs of a leftmost minimum is half a turn at one of them, a variable
at the downward one or the exterior generator at the upward one.  From either boundary vertex
one path has weight one at the legs and one has weight two, and their labels are determined.  A
letter with weight at one point is determined by its first state and its label, so the words are
determined by the first state too.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.letterLabels`: the labels of letters at the legs.
* `BorderedKnot.MinimaFirst.pathLabels`: the labels along the paths.

## Main results

* `BorderedKnot.MinimaFirst.labels_of_isPath`: a path has these labels.
* `BorderedKnot.MinimaFirst.spells_of_labels`: these labels spell a path.
* `BorderedKnot.MinimaFirst.word_eq_of_outerLabel`: a word is determined by start and labels.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {r : Bool}

/-- The labels of letters at the legs of a leftmost minimum. -/
def letterLabels : List (ℕ × ℕ × Bool) :=
  [(1, 0, false), (0, 1, false), (2, 0, false), (0, 0, true)]

/-- The labels along the path from a boundary vertex with weight `n` at the legs. -/
def pathLabels (v : MinimumVertex) (n : ℕ) : List (ℕ × ℕ × Bool) :=
  if v = .boundaryLC then
    if n = 1 then [(1, 0, false), (0, 1, false)] else [(2, 0, false), (0, 0, true)]
  else if n = 1 then [(0, 1, false), (1, 0, false)]
  else [(0, 1, false), (2, 0, false), (0, 1, false)]

/-- An edge depends on the label at the legs. -/
theorem edgeOf_eq_edge_legLabel (r : Bool) (a : PureElement m k S) (v : MinimumVertex) :
    edgeOf r a v = edge (legLabel r a).1 (legLabel r a).2.1 (legLabel r a).2.2 v :=
  edgeOf_eq_edge r a v

/-- The edges with the labels of letters that start at a boundary vertex or follow one of them. -/
theorem edge_letter {q : ℕ × ℕ × Bool} (hq : q ∈ letterLabels) {v u : MinimumVertex}
    (hv : v = .boundaryR ∨ v = .boundaryLC ∨ v = .innerC ∨ v = .power 0 ∨ v = .leftPower 0)
    (h : edge q.1 q.2.1 q.2.2 v = some u) :
    (v = .boundaryR ∧ q = (0, 1, false) ∧ u = .innerC) ∨
      (v = .boundaryLC ∧ q = (1, 0, false) ∧ u = .power 0) ∨
      (v = .boundaryLC ∧ q = (2, 0, false) ∧ u = .leftPower 0) ∨
      (v = .innerC ∧ q = (1, 0, false) ∧ u = .boundaryLC) ∨
      (v = .innerC ∧ q = (2, 0, false) ∧ u = .power 0) ∨
      (v = .power 0 ∧ q = (0, 1, false) ∧ u = .boundaryR) ∨
      (v = .leftPower 0 ∧ q = (0, 0, true) ∧ u = .boundaryLC) := by
  simp only [letterLabels, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp [edge] at h ⊢ <;> exact h.symm

/-- The paths of letters from an inner vertex that follows a boundary vertex. -/
theorem labels_of_isPath_inner : ∀ {as : List (PureElement m k S)} {v w : MinimumVertex},
    (v = .innerC ∨ v = .power 0 ∨ v = .leftPower 0) →
    (∀ a ∈ as, legLabel r a ∈ letterLabels) → IsPath r v as w →
      (v = .innerC ∧ (as.map (legLabel r) = [(1, 0, false)] ∨
          as.map (legLabel r) = [(2, 0, false), (0, 1, false)])) ∨
        (v = .power 0 ∧ as.map (legLabel r) = [(0, 1, false)]) ∨
        (v = .leftPower 0 ∧ as.map (legLabel r) = [(0, 0, true)])
  | [], _, _, _, _, h => h.elim
  | [a], v, w, hv, hq, ⟨he, hw⟩ => by
    rw [edgeOf_eq_edge_legLabel] at he
    have := edge_letter (hq a (List.mem_cons_self ..)) (Or.inr (Or.inr hv)) he
    rcases this with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ |
      ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;>
      simp_all [MinimumVertex.IsBoundary]
  | a :: b :: as, v, w, hv, hq, ⟨u, he, hu, hp⟩ => by
    rw [edgeOf_eq_edge_legLabel] at he
    have := edge_letter (hq a (List.mem_cons_self ..)) (Or.inr (Or.inr hv)) he
    rcases this with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ |
      ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;>
      first
      | exact absurd trivial hu
      | (simp at hv; done)
      | skip
    obtain ⟨h', -⟩ | ⟨-, hl⟩ | ⟨h', -⟩ := labels_of_isPath_inner (Or.inr (Or.inl rfl))
      (fun c hc => hq c (List.mem_cons_of_mem _ hc)) hp
    · cases h'
    · simp_all
    · cases h'

/-- A path of letters from a boundary vertex has the labels of its weight at the downward
leg. -/
theorem labels_of_isPath {as : List (PureElement m k S)} {v w : MinimumVertex}
    (hv : v = .boundaryR ∨ v = .boundaryLC) (hq : ∀ a ∈ as, legLabel r a ∈ letterLabels)
    (h : IsPath r v as w) {n : ℕ} (hn : ((as.map (legLabel r)).map Prod.fst).sum = n) :
    as.map (legLabel r) = pathLabels v n := by
  match as, h with
  | [a], ⟨he, hw⟩ =>
    rw [edgeOf_eq_edge_legLabel] at he
    have := edge_letter (hq a (List.mem_cons_self ..)) (hv.imp_right Or.inl) he
    rcases this with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ |
      ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;>
      first | exact hw.elim | simp at hv
  | a :: b :: rest, ⟨u, he, _, hp⟩ =>
    rw [edgeOf_eq_edge_legLabel] at he
    have := edge_letter (hq a (List.mem_cons_self ..)) (hv.imp_right Or.inl) he
    rcases this with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ |
      ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;> (try simp at hv) <;>
      rcases labels_of_isPath_inner (by simp)
          (fun c hc => hq c (List.mem_cons_of_mem _ hc)) hp with
        ⟨hi, hl | hl⟩ | ⟨hi, hl⟩ | ⟨hi, hl⟩ <;>
      (try cases hi) <;> obtain ⟨e1, e2⟩ := List.cons.inj hl <;>
      simp [e, e1, e2] at hn <;> subst hn <;> simp [pathLabels, e, e1, e2]

/-- The labels of a path spell one. -/
theorem spells_of_labels {as : List (PureElement m k S)} {v : MinimumVertex}
    (hv : v = .boundaryR ∨ v = .boundaryLC) {n : ℕ}
    (h : as.map (legLabel r) = pathLabels v n) : Spells r v as := by
  rcases hv with rfl | rfl <;> by_cases hn : n = 1 <;>
    simp [pathLabels, hn, List.map_eq_cons_iff] at h
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact ⟨.boundaryLC, .inr ⟨.innerC, by simp [edgeOf_eq_edge_legLabel, ha, edge],
      id, by simp [edgeOf_eq_edge_legLabel, hb, edge], trivial⟩⟩
  · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
    exact ⟨.boundaryR, .inr ⟨.innerC, by simp [edgeOf_eq_edge_legLabel, ha, edge],
      id, .power 0, by simp [edgeOf_eq_edge_legLabel, hb, edge], id,
      by simp [edgeOf_eq_edge_legLabel, hc, edge], trivial⟩⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact ⟨.boundaryR, .inr ⟨.power 0, by simp [edgeOf_eq_edge_legLabel, ha, edge],
      id, by simp [edgeOf_eq_edge_legLabel, hb, edge], trivial⟩⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact ⟨.boundaryLC, .inr ⟨.leftPower 0, by simp [edgeOf_eq_edge_legLabel, ha, edge],
      id, by simp [edgeOf_eq_edge_legLabel, hb, edge], trivial⟩⟩

/-- Elements with the same first state and monomial weight at one point end in the same state. -/
theorem right_eq_of_point {a b : PureElement m k S} {i : ℕ} (hl : a.left = b.left)
    (hW : a.weight = b.weight) (hi : ∀ t, t ≠ i → a.weight t = 0) : a.right = b.right := by
  have off : ∀ t, t ≠ i → countFrom a.left.1 t = countFrom a.right.1 t ∧
      countFrom a.left.1 t = countFrom b.right.1 t := fun t ht => by
    have h1 := a.min_le t
    have h2 := b.min_le t
    rw [← hW, ← hl] at h2
    rw [hi t ht, Nat.cast_zero, abs_nonpos_iff] at h1 h2
    omega
  refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
  rcases eq_or_ne t i with rfl | ht
  · have h1 := a.parity t
    have h2 := b.parity t
    rw [← hW, ← hl] at h2
    rw [Int.even_iff] at h1 h2
    obtain ⟨o1, o2⟩ := off (t + 1) (by omega)
    have := countFrom_eq_succ_add_ind a.left.1 t
    have := countFrom_eq_succ_add_ind a.right.1 t
    have := countFrom_eq_succ_add_ind b.right.1 t
    have := ind_le_one a.left.1 t
    have := ind_le_one a.right.1 t
    have := ind_le_one b.right.1 t
    omega
  · obtain ⟨o1, o2⟩ := off t ht
    omega

/-- A word at the points `3` and `4` is determined by its first state and its labels. -/
theorem word_eq_of_outerLabel (hdn : dn r + 2 ∉ S) :
    ∀ {w w' : List (PureElement m k S)} {x y y' : IdemState m k},
      (∀ a ∈ w, outerLabel r a ∈ letterLabels ∧
        ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens) →
      (∀ a ∈ w', ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens) →
      w.map (outerLabel r) = w'.map (outerLabel r) → Composable x w y → Composable x w' y' →
      w = w'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp at h
  | a :: w, b :: w', x, y, y', ha, hb, h, hc, hc' => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hlab, hrest⟩ := h
    obtain ⟨hmem, hoff⟩ := ha a (List.mem_cons_self ..)
    have hoff' := hb b (List.mem_cons_self ..)
    simp only [outerLabel, Prod.mk.injEq, decide_eq_decide] at hlab
    have hW : a.weight = b.weight := funext fun t => by
      rcases eq_or_ne t (dn r + 2) with rfl | h1
      · exact hlab.1
      rcases eq_or_ne t (up r + 2) with rfl | h2
      · exact hlab.2.1
      rw [(hoff t h1 h2).1, (hoff' t h1 h2).1]
    have hJ : a.gens = b.gens := Finset.ext fun t => by
      rcases eq_or_ne t (dn r + 2) with rfl | h1
      · exact iff_of_false (fun e => hdn (Finset.mem_inter.1 (a.gens_subset e)).1)
          fun e => hdn (Finset.mem_inter.1 (b.gens_subset e)).1
      rcases eq_or_ne t (up r + 2) with rfl | h2
      · exact hlab.2.2
      exact iff_of_false (hoff t h1 h2).2 (hoff' t h1 h2).2
    have hl : a.left = b.left := hc.1.trans hc'.1.symm
    have hpoint : ∃ i, ∀ t, t ≠ i → a.weight t = 0 := by
      simp only [letterLabels, outerLabel, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      by_cases hd : a.weight (dn r + 2) = 0
      · exact ⟨up r + 2, fun t ht => if h : t = dn r + 2 then h ▸ hd else (hoff t h ht).1⟩
      · exact ⟨dn r + 2, fun t ht => if h : t = up r + 2 then h ▸ by omega
          else (hoff t ht h).1⟩
    obtain ⟨i, hi⟩ := hpoint
    have hr : a.right = b.right := right_eq_of_point hl hW hi
    obtain rfl : a = b := PureElement.toPure_injective (by
      simp only [PureElement.toPure, hl, hr, hW, hJ])
    exact congrArg _ (word_eq_of_outerLabel hdn
      (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hrest hc.2 hc'.2)

end BorderedKnot.MinimaFirst
