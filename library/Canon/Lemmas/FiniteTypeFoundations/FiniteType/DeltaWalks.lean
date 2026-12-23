/-
Components at the points of a diagram, and crossing weights.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# Components at the points of a diagram

The component at a point is kept along the strands of every row, and whatever is kept along the
strands is constant on each component.  The sum of a symmetric weight over the crossings is decided
by the writhes of the pairs of components.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.compAt`, `crossingWeight`.
* `FiniteTypeFoundations.QTangleDecomposition.eq_of_mem_walk`, `two_mul_weightBelow`.
-/

open Kontsevich Diagram

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X)

open Classical in
/-- The component at a point, if it is a point of the diagram. -/
def compAt (s : ℕ × ℕ) : Option X :=
  if h : s ∈ QTangle.points D.top D.levels then some (D.componentOf ⟨s, h⟩) else none

theorem compAt_eq_some_iff {s : ℕ × ℕ} {x : X} : D.compAt s = some x ↔ s ∈ D.walk x := by
  unfold compAt
  split_ifs with h
  · rw [Option.some.injEq, D.componentOf_eq_iff]
  · exact iff_of_false (by simp) fun hm => h ((D.walk_nodup x).2 s hm)

theorem exists_compAt {s : ℕ × ℕ} (h : s ∈ QTangle.points D.top D.levels) :
    ∃ x, D.compAt s = some x ∧ s ∈ D.walk x := by
  obtain ⟨x, hx, -⟩ := D.covers s h
  exact ⟨x, D.compAt_eq_some_iff.2 hx, hx⟩

/-- A successor is on the same component. -/
theorem compAt_next {s u : ℕ × ℕ} (hs : s ∈ QTangle.points D.top D.levels)
    (e : QTangle.next? D.top D.levels s = some u) : D.compAt u = D.compAt s := by
  obtain ⟨x, hx, hm⟩ := D.exists_compAt hs
  rw [hx, compAt_eq_some_iff]
  have h1 := List.mem_map_of_mem (f := QTangle.next? D.top D.levels) hm
  rw [e] at h1
  cases hc : D.closed x with
  | false =>
    rw [(D.walk_arc x hc).2, List.mem_append] at h1
    rcases h1 with h1 | h1
    · obtain ⟨a, ha, h⟩ := List.mem_map.1 h1
      exact Option.some.inj h ▸ List.mem_of_mem_tail ha
    · simp at h1
  | true =>
    rw [D.walk_circle x hc] at h1
    simpa using h1

/-- Both ends of a strand of a row are on one component. -/
theorem compAt_exitPoint {j : ℕ} (hj : j < D.levels.length) {e : Bool × ℕ}
    (he : e.2 < simpleEnds D.levels[j].shape.row e.1) :
    D.compAt (QTangle.exitPoint j (simpleThrough D.levels[j].shape.row e)) =
      D.compAt (QTangle.exitPoint j e) := by
  obtain ⟨hy, hout⟩ := QTangle.out_of_in D.joins hj he
  obtain ⟨hm, -, hn, -⟩ := QTangle.exitPoint_step D.joins hj he
  obtain ⟨hm', -, hn', -⟩ := QTangle.exitPoint_step D.joins hj hy
  rcases Bool.eq_or_eq_not (QTangle.isUp D.top D.levels (QTangle.exitPoint j e)) (!e.1) with
    h | h
  · exact D.compAt_next hm (hn h)
  · refine (D.compAt_next hm' ?_).symm
    rw [hn' (by rw [hout, h]; cases e.1 <;> cases (simpleThrough _ e).1 <;> rfl),
      simpleThrough_simpleThrough_of_lt he]

/-- What is kept along the strands of every row is constant on a component. -/
theorem eq_of_mem_walk {α : Sort*} (r : ℕ × ℕ → α)
    (hr : ∀ (j : ℕ) (hj : j < D.levels.length) (e : Bool × ℕ),
      e.2 < simpleEnds D.levels[j].shape.row e.1 →
        r (QTangle.exitPoint j (simpleThrough D.levels[j].shape.row e)) =
          r (QTangle.exitPoint j e))
    {x : X} {s t : ℕ × ℕ} (hs : s ∈ D.walk x) (ht : t ∈ D.walk x) : r s = r t := by
  suffices ∀ (i : ℕ) (hi : i < (D.walk x).length),
      r (D.walk x)[i] = r ((D.walk x).head (D.walk_ne_nil x)) by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    rw [this i hi, this k hk]
  intro i
  induction i with
  | zero => exact fun hi => congrArg r (List.head_eq_getElem _).symm
  | succ i ih =>
    intro hi
    obtain ⟨j, hj, e, he, -, e1, e2⟩ := QTangle.exists_end_of_next? D.joins
      ((D.walk_nodup x).2 _ (List.getElem_mem (by omega)))
      ((D.isOrbit_walk x).map_getElem i hi)
    rw [← e2, hr j hj e he, e1, ih]

/-- A circle does not meet the boundary lines. -/
theorem not_boundary_of_closed {x : X} (hx : D.closed x = true) {s : ℕ × ℕ}
    (hs : s ∈ D.walk x) : s.1 ≠ 0 ∧ s.1 ≠ D.levels.length := by
  have hp := (D.walk_nodup x).2 s hs
  suffices ¬(QTangle.enters D.top D.levels s = true ∨
      QTangle.next? D.top D.levels s = none) by
    constructor <;> intro h0 <;> apply this <;>
      cases hu : QTangle.isUp D.top D.levels s <;>
      simp [QTangle.enters, QTangle.next?, hu, h0]
  rintro (h | h)
  · obtain ⟨y, hy, hh⟩ := D.exists_arc_of_enters hp h
    have : y = x := (D.covers s hp).unique (hh ▸ List.head_mem _) hs
    simp [this, hx] at hy
  · obtain ⟨y, hy, hh⟩ := D.exists_arc_of_next?_eq_none hp h
    have : y = x := (D.covers s hp).unique (hh ▸ List.getLast_mem _) hs
    simp [this, hx] at hy

/-- An arc begins on a boundary line. -/
theorem exists_boundary_of_not_closed {x : X} (hx : D.closed x = false) :
    ∃ s ∈ D.walk x, s.1 = 0 ∨ s.1 = D.levels.length := by
  refine ⟨_, List.head_mem (D.walk_ne_nil x), ?_⟩
  have h := (D.walk_arc x hx).1
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x)] at h
  simp [QTangle.enters] at h
  exact h.imp And.left And.left

/-- The weight of a crossing: its sign times the weight of its two components. -/
def crossingWeight (H : Option X → Option X → ℤ) (j : ℕ) : Level.Shape → ℤ
  | .crossing pos _ i =>
    (if pos then 1 else -1) * DeltaTangle.dirWeight H (D.compAt (j, i + 1), !D.isUp (j, i + 1))
      (D.compAt (j, i), !D.isUp (j, i))
  | _ => 0

/-- The sum of the weights of the crossings of the levels from `j` on. -/
def weightBelow (H : Option X → Option X → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin D.levels.length, if j ≤ (k : ℕ) then D.crossingWeight H k D.levels[k].shape else 0

variable [Fintype X] [DecidableEq X]

theorem two_mul_crossingWeight {H : Option X → Option X → ℤ} (hH : ∀ a b, H a b = H b a)
    {j : ℕ} (hj : j < D.levels.length) :
    2 * D.crossingWeight H j D.levels[j].shape =
      ∑ a, ∑ b, D.crossingSign a b j D.levels[j].shape * H (some a) (some b) *
        (if a = b then 2 else 1) := by
  induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
  | cap | cup | move => simp [crossingWeight, crossingSign]
  | @crossing pos t i hi =>
    have hlen : t.length + 1 = D.levels[j].shape.above.length := by
      rw [hsh]
      exact (Level.Shape.width_crossing pos t i hi).1.symm
    have hmem : ∀ p ≤ i + 1, (j, p) ∈ QTangle.points D.top D.levels := fun p hp => by
      refine QTangle.mem_points.2 ⟨hj.le, ?_⟩
      rw [QTangle.getD_dirs_top D.joins hj, (Level.Shape.dirs_of_orientedRow
        D.levels[j].oriented).1, ← hlen]
      show p < t.length + 1
      omega
    obtain ⟨a0, e0, h0⟩ := D.exists_compAt (hmem i (by omega))
    obtain ⟨b0, e1, h1⟩ := D.exists_compAt (hmem (i + 1) le_rfl)
    have hiff : ∀ p a a', (j, p) ∈ D.walk a' → ((j, p) ∈ D.walk a ↔ a = a') := fun p a a' h =>
      ⟨fun h' => (D.covers _ ((D.walk_nodup a').2 _ h)).unique h' h, fun e => e ▸ h⟩
    have hterm : ∀ a b : X, D.crossingSign a b j (Level.Shape.crossing pos t i (hi := hi)) *
        H (some a) (some b) * (if a = b then 2 else 1) =
        D.crossingWeight H j (Level.Shape.crossing pos t i (hi := hi)) *
          ((if a = a0 then if b = b0 then 1 else 0 else 0) +
            (if a = b0 then if b = a0 then 1 else 0 else 0)) := fun a b => by
      simp only [crossingSign, crossingWeight, DeltaTangle.dirWeight, e0, e1, hiff i _ _ h0,
        hiff (i + 1) _ _ h1, Bool.not_inj_iff, eq_comm (a := D.isUp (j, i + 1))]
      by_cases hP : a = a0 ∧ b = b0 ∨ a = b0 ∧ b = a0
      · rw [if_pos (hP.imp_right fun h => ⟨h.2, h.1⟩)]
        have := hH (some b0) (some a0)
        rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hab : a = b
          · subst hab; simp
          · rw [if_neg hab, if_pos rfl, if_pos rfl, if_neg hab, this]
            split_ifs <;> ring
        · by_cases hab : a = b
          · subst hab; simp
          · rw [if_neg hab, if_neg hab, if_pos rfl, if_pos rfl]
            split_ifs <;> ring
      · rw [not_or] at hP
        rw [if_neg fun h => h.elim hP.1 fun h => hP.2 ⟨h.2, h.1⟩]
        have h2 : (if a = a0 then if b = b0 then (1 : ℤ) else 0 else 0) = 0 := by
          split_ifs with u v <;> first | rfl | exact absurd ⟨u, v⟩ hP.1
        have h3 : (if a = b0 then if b = a0 then (1 : ℤ) else 0 else 0) = 0 := by
          split_ifs with u v <;> first | rfl | exact absurd ⟨u, v⟩ hP.2
        simp [h2, h3]
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp [mul_comm]

/-- **The writhes decide the sum of the weights of the crossings.** -/
theorem two_mul_weightBelow {H : Option X → Option X → ℤ} (hH : ∀ a b, H a b = H b a) :
    2 * D.weightBelow H 0 =
      ∑ a, ∑ b, D.writhe a b * H (some a) (some b) * (if a = b then 2 else 1) := by
  simp only [weightBelow, Nat.zero_le, if_true, Finset.mul_sum, writhe, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => D.two_mul_crossingWeight hH k.2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end FiniteTypeFoundations.QTangleDecomposition

end
