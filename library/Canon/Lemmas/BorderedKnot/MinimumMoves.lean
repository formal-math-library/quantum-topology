/-
The elements that move one interval, and how a positive crossing reads them.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.CrossingGradings

/-!
# Moves at a crossing

An element of half weight moves one occupied interval across a point.  A positive crossing reads
such elements as other moves or as idempotents, and a southern corner is not left by inputs
without exterior generators.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.exists_move`: the moves are pure elements.
* `BorderedKnot.south_stays`: a southern corner is kept.
* `BorderedKnot.DAOperations.box_op_eq_of_unique`: a box product with one contributing sequence.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The element has half weight at `t` and nothing else. -/
def IsMove (t : ℕ) (e : PureElement m k S) : Prop :=
  (∀ s, e.weight s = if s = t then 1 else 0) ∧ e.gens = ∅

/-- The doubled weights of a move. -/
theorem IsMove.totalWeight {t : ℕ} {e : PureElement m k S} (h : IsMove t e) (s : ℕ) :
    e.totalWeight s = if s = t then 1 else 0 := by
  simp [PureElement.totalWeight, h.1 s, h.2]

/-- Moving one element changes the counts between the two places. -/
theorem countFrom_move {x : Finset ℕ} {a b : ℕ} (hb : b ∈ x) (ha : a ∉ x) (s : ℕ) :
    countFrom (insert a (x.erase b)) s + (if s ≤ b then 1 else 0) =
      countFrom x s + if s ≤ a then 1 else 0 := by
  have e : ∀ y : Finset ℕ, countFrom y s = ∑ v ∈ y, if s ≤ v then (1 : ℤ) else 0 := fun y => by
    simp [countFrom, Finset.sum_boole]
  rw [e, e, Finset.sum_insert (by simp [ha]), ← Finset.add_sum_erase x _ hb]
  ring

/-- The counts of states that differ by moving an element across one point. -/
theorem count_diff_of_move {x : Finset ℕ} {a b t : ℕ} (hb : b ∈ x) (ha : a ∉ x)
    (hab : (a = t ∧ b + 1 = t) ∨ (b = t ∧ a + 1 = t)) (s : ℕ) :
    |countFrom x s - countFrom (insert a (x.erase b)) s| = if s = t then 1 else 0 := by
  have h := countFrom_move hb ha s
  rcases abs_cases (countFrom x s - countFrom (insert a (x.erase b)) s) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rw [e] <;> split_ifs at h ⊢ <;> omega

/-- Two states one move apart are joined by a pure element. -/
theorem exists_move {x y : IdemState m k} {a b t : ℕ} (hb : b ∈ x.1) (ha : a ∉ x.1)
    (hy : y.1 = insert a (x.1.erase b)) (hab : (a = t ∧ b + 1 = t) ∨ (b = t ∧ a + 1 = t))
    (ht : t ∈ Finset.Icc 1 m) :
    ∃ e : PureElement m k S, e.left = x ∧ e.right = y ∧ IsMove t e := by
  have hd : ∀ s, |countFrom x.1 s - countFrom y.1 s| = if s = t then 1 else 0 := fun s => by
    rw [hy]; exact count_diff_of_move hb ha hab s
  rw [Finset.mem_Icc] at ht
  refine ⟨⟨x, y, fun s => if s = t then 1 else 0, ∅, fun s => ?_, fun s => ?_, fun s hs => ?_,
    Finset.empty_subset _, ?_⟩, rfl, rfl, fun _ => rfl, rfl⟩
  · rw [hd s]; split <;> simp
  · have := hd s
    rw [Int.even_iff]
    rcases abs_cases (countFrom x.1 s - countFrom y.1 s) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at this <;> split_ifs at this ⊢ <;> simp only [Nat.cast_one, Nat.cast_zero] <;> omega
  · rw [if_neg]; omega
  · rintro (hc | ⟨i, j, hij, -, -, -, h⟩)
    · refine hc fun s => ?_
      have h1 := hd s
      have h2 := hd (s + 1)
      have h3 := countFrom_eq_succ_add_ind x.1 s
      have h4 := countFrom_eq_succ_add_ind y.1 s
      have h5 : 0 ≤ ind x.1 s ∧ ind x.1 s ≤ 1 := by unfold ind; split <;> omega
      have h6 : 0 ≤ ind y.1 s ∧ ind y.1 s ≤ 1 := by unfold ind; split <;> omega
      rcases abs_cases (countFrom x.1 s - countFrom y.1 s) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (countFrom x.1 (s + 1) - countFrom y.1 (s + 1)) with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rw [e] at h1 <;> rw [e'] at h2 <;> split_ifs at h1 h2 <;> constructor <;> omega
    · have := (h j hij le_rfl).2
      beta_reduce at this
      split_ifs at this <;> omega

variable {i : ℕ}

/-- An output of a crossing with the weights of a given element is that element. -/
theorem crossingOutput_eq {X Y : CrossingState m k i} {T : ℕ → ℕ}
    (E : PureElement m k (S.image (Equiv.swap i (i + 1)))) (hl : E.left = X.lower)
    (hr : E.right = Y.lower) (hg : E.gens = ∅)
    (hw : ∀ t,
      (T (Equiv.swap i (i + 1) t) : ℤ) + crossingShift i X.corner Y.corner t = E.weight t) :
    crossingOutput (S := S) i X Y T ∅ ∅ = basisElem E := by
  unfold crossingOutput
  rw [SliceAlgebra.pureOf_eq _ _ _ E.weight]
  · rw [show ((∅ : Finset ℕ) \ ∅).image (Equiv.swap i (i + 1)) = E.gens by simp [hg], ← hl, ← hr]
    exact congrArg ofOption (PureElement.ofData_self E)
  · intro t
    simp only [Finset.empty_sdiff, Finset.image_empty, Finset.notMem_empty, if_false, add_zero]
    exact hw t

/-- Without input a side corner goes south by a move. -/
theorem positiveCrossing_op_nil {X Y : CrossingState m k i}
    (hX : X.corner = .west ∨ X.corner = .east) (hY : Y.corner = .south) (hu : X.upper = Y.upper)
    (E : PureElement m k (S.image (Equiv.swap i (i + 1)))) (hl : E.left = X.lower)
    (hr : E.right = Y.lower) (hE : IsMove (if X.corner = .west then i else i + 1) E) :
    (positiveCrossing m k S i).op X [] Y = basisElem E := by
  simp only [positiveCrossing]
  rw [if_pos (show Composable X.upper [] Y.upper from hu), if_pos ⟨hX, hY⟩]
  refine crossingOutput_eq E hl hr hE.2 fun t => ?_
  rcases hX with e | e <;> simp [e, hY, crossingShift, Corner.grading, hE.1 t]
  omega

/-- One input without exterior generators on a southern corner. -/
theorem positiveCrossing_op_south {X Y : CrossingState m k i} (hX : X.corner = .south)
    (hY : Y.corner = .south) (a : PureElement m k S) (hc : a.left = X.upper ∧ a.right = Y.upper)
    (ha : a.gens = ∅) (hpq : a.weight i = a.weight (i + 1))
    (E : PureElement m k (S.image (Equiv.swap i (i + 1)))) (hl : E.left = X.lower)
    (hr : E.right = Y.lower) (hE : E.gens = ∅)
    (hw : ∀ t, E.weight t = a.weight (Equiv.swap i (i + 1) t)) :
    (positiveCrossing m k S i).op X [a] Y = basisElem E := by
  simp only [positiveCrossing]
  rw [if_pos (show Composable X.upper [a] Y.upper from hc)]
  unfold crossingOne
  simp only [hX, hY, if_true, hpq, ha]
  refine crossingOutput_eq E hl hr hE fun t => ?_
  simp [PureElement.totalWeight, ha, hw t, hX, hY, crossingShift]

/-- One input without exterior generators away from the southern corner. -/
theorem positiveCrossing_op_moves {X Y : CrossingState m k i} (hX : X.corner ≠ .south)
    (a : PureElement m k S) (hc : a.left = X.upper ∧ a.right = Y.upper) (ha : a.gens = ∅)
    (hmv : crossingMoves (a.weight i) (a.weight (i + 1)) X.corner Y.corner)
    (hXY : X.lower = Y.lower)
    (hw : ∀ t, (a.weight (Equiv.swap i (i + 1) t) : ℤ) +
      crossingShift i X.corner Y.corner t = 0) :
    (positiveCrossing m k S i).op X [a] Y = basisElem (PureElement.idem X.lower) := by
  simp only [positiveCrossing]
  rw [if_pos (show Composable X.upper [a] Y.upper from hc)]
  unfold crossingOne
  simp only [hX, if_false, hmv, if_true, ha]
  refine crossingOutput_eq (PureElement.idem X.lower) rfl hXY rfl fun t => ?_
  simpa [PureElement.totalWeight, ha, PureElement.idem] using hw t

/-- A step from a southern corner on inputs without exterior generators. -/
theorem south_step {X Z : CrossingState m k i} {u : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (hX : X.corner = .south)
    (hb : coeff ((positiveCrossing m k S i).op X u Z) b ≠ 0) (hu : ∀ a ∈ u, a.gens = ∅) :
    (u.length = 1 ∧ Z.corner = .south ∧ ∀ a ∈ u, a.weight i = a.weight (i + 1)) ∨
      ∃ a a', u = [a, a'] ∧ a.weight i ≠ a.weight (i + 1) := by
  obtain ⟨hc, -, -, -, d, hd, hcase⟩ := positiveCrossing_coeff_cases hb
  have h0 : (u.map fun a => a.gens.card).sum = 0 :=
    List.sum_eq_zero fun n hn => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      simp [hu a ha]
  rcases hcase with ⟨-, -, hh, -⟩ | ⟨hl, -, hh⟩ | ⟨-, hd1, -⟩ | ⟨hl, -, -, hZ⟩
  · rcases hh with e | e <;> rw [hX] at e <;> cases e
  · refine Or.inl ⟨hl, hh.1 hX, ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    intro a' ha'
    obtain rfl := List.mem_singleton.1 ha'
    by_contra hne
    apply hb
    simp only [positiveCrossing]
    rw [if_pos hc]
    unfold crossingOne
    simp only [hX, hh.1 hX, if_true, if_neg hne]
    rfl
  · omega
  · obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hl
    refine Or.inr ⟨a, a', rfl, fun e => ?_⟩
    apply hb
    simp only [positiveCrossing]
    rw [if_pos hc]
    unfold crossingTwo
    rw [if_neg fun hh => hh.2.2.2.1 (compare_eq_iff_eq.2 e)]
    rfl

/-- Steps from a southern corner on at most one input without exterior generators stay there. -/
theorem south_stays : ∀ (steps : List (positiveCrossing m k S i).Step) (X Y : CrossingState m k i),
    X.corner = .south → (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0 →
      (∀ a ∈ (steps.map fun s => s.1).flatten, a.gens = ∅) →
        (steps.map fun s => s.1).flatten.length ≤ 1 →
          Y.corner = .south ∧ steps.length = (steps.map fun s => s.1).flatten.length
  | [], X, Y, hX, hc, _, _ => by
    simp only [pathCoeff] at hc
    split_ifs at hc with e
    · subst e; exact ⟨hX, rfl⟩
    · exact absurd rfl hc
  | (u, b, Z) :: r, X, Y, hX, hc, hg, hl => by
    simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons, List.mem_append, List.length_append] at hg hl ⊢
    rcases south_step hX hb fun a ha => hg a (Or.inl ha) with ⟨hu, hZ, -⟩ | ⟨a, a', rfl, -⟩
    · obtain ⟨hY, hlen⟩ := south_stays r Z Y hZ hr (fun a ha => hg a (Or.inr ha)) (by omega)
      exact ⟨hY, by simp only [List.length_cons]; omega⟩
    · simp at hl
      omega

namespace DAOperations

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

open Classical in
/-- An operation of a box product to which one sequence of steps contributes. -/
theorem box_op_eq_of_unique {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (s₀ : List Y.Step) (hfl : (s₀.map fun s => s.1).flatten = as)
    (hc : Y.pathCoeff p.1.2 s₀ q.1.2 = 1)
    (huniq : ∀ steps, (steps.map fun s => s.1).flatten = as →
      Y.pathCoeff p.1.2 steps q.1.2 ≠ 0 → steps = s₀) :
    (X.box Y).op p as q = X.op p.1.1 (Y.outputsOf s₀) q.1.1 := by
  refine (box_op_eq_boxTerm X s₀ fun steps hne => ?_).trans ?_
  rotate_left
  · rw [boxTerm, if_pos hfl, hc, one_smul]
    rfl
  · rw [boxTerm]
    split_ifs with h
    · by_cases hp : Y.pathCoeff p.1.2 steps q.1.2 = 0
      · rw [hp, zero_smul]
      · exact absurd (huniq steps h hp) hne
    · rfl

open Classical in
/-- An operation of a box product to which no sequence of steps contributes. -/
theorem box_op_eq_zero {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (h : ∀ steps, (steps.map fun s => s.1).flatten = as → Y.pathCoeff p.1.2 steps q.1.2 = 0) :
    (X.box Y).op p as q = 0 := by
  refine box_op_eq_zero_of_forall X fun steps => ?_
  rw [boxTerm]
  split_ifs with hfl
  · rw [h steps hfl, zero_smul]
  · rfl

open Classical in
/-- The coefficient of one step. -/
theorem pathCoeff_single {h h' : Y.Gen} {u : List (PureElement m₁ k₁ S₁)}
    {b : PureElement m₂ k₂ S₂} (hop : Y.op h u h' = basisElem b) :
    Y.pathCoeff h [(u, b, h')] h' = 1 := by
  simp only [pathCoeff, if_true, hop, mul_one]
  exact Finsupp.single_eq_same

/-- The only term of a basis element. -/
theorem eq_of_coeff_basisElem {m k : ℕ} {S : Finset ℕ} {b c : PureElement m k S}
    {a : SliceAlgebra m k S} (ha : a = basisElem b) (h : coeff a c ≠ 0) : c = b := by
  subst ha
  by_contra hne
  exact h (Finsupp.single_eq_of_ne hne)

end DAOperations

end BorderedKnot
