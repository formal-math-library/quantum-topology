/-
The labellings of a row of two strands reached by a sweep.
-/
import Canon.Lemmas.CGP.Sweep.Moves

/-!
# The labellings reached by a sweep

The transfer of a sweep from the empty row, started at the labelling `true`, reaches on a row of
two strands only the labellings `true, true, false` and `false, true, true`.

Two invariants of the moves of the events give this: a labelling reached on a row of `n` strands
has `n + 1` marks, of which `n / 2 + 1` are `true`, and on a non-empty row its first and its last
mark are not both `true`, because no move turns the first or the last mark from `false` to
`true`.
-/

universe u

namespace RibbonDiagramB

variable {C : Type u}

/-- The labellings that the transfer of a sweep from the empty row can reach on a row of `n`
strands: they have `n + 1` marks, twice the number of the marks `true` is `n + 2`, and on a
non-empty row the first and the last mark are not both `true`. -/
def IsReachedLabelling (n : ℕ) (u : List Bool) : Prop :=
  u.length = n + 1 ∧ 2 * u.count true = n + 2 ∧
    (n ≠ 0 → ¬(u.head? = some true ∧ u.getLast? = some true))

/-- The only labelling reached on the empty row has the single mark `true`. -/
theorem isReachedLabelling_zero_iff {u : List Bool} : IsReachedLabelling 0 u ↔ u = [true] := by
  constructor
  · rintro ⟨h1, h2, -⟩
    match u, h1, h2 with
    | [a], _, h2 => cases a <;> simp_all
  · rintro rfl
    exact ⟨rfl, rfl, fun h => absurd rfl h⟩

/-- The labellings reached on a row of two strands are `true, true, false` and
`false, true, true`. -/
theorem isReachedLabelling_two_iff {u : List Bool} :
    IsReachedLabelling 2 u ↔ u = [true, true, false] ∨ u = [false, true, true] := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    match u, h1, h2, h3 with
    | [a, b, c], _, h2, h3 =>
      have h3' := h3 (by decide)
      revert h2 h3'
      cases a <;> cases b <;> cases c <;> simp
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, fun _ => by simp⟩

namespace SweepStep

variable {R : Type*} [CommRing R]

/-- What a move of an event does to a labelling of its source row: the new labelling has the
length of the target row plus one, the number of its marks `true` changes by half the change of
the number of strands, and neither its first nor its last mark turns from `false` to `true`;
from the labelling `true` of the empty row no labelling with first and last mark `true` is
produced. -/
theorem moves_spec (t : C → Rˣ) : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r')
    (l : List Bool), l.length = r.length + 1 → ∀ q ∈ s.moves (R := R) t l,
      q.1.length = r'.length + 1 ∧
      2 * q.1.count true + r.length = 2 * l.count true + r'.length ∧
      (q.1.head? = some true → l.head? = some true) ∧
      (q.1.getLast? = some true → l.getLast? = some true) ∧
      (r = [] → l = [true] → ¬(q.1.head? = some true ∧ q.1.getLast? = some true))
  | _, _, cup V r, l, hl, q, hq => by
    match l, hl with
    | x :: l', hl =>
      cases x
      · rw [moves_cup] at hq
        simp only [Bool.false_eq_true, if_false, List.mem_singleton] at hq
        subst hq
        refine ⟨by simpa using hl, by simp; omega, by simp, ?_, ?_⟩
        · cases l' <;> simp
        · rintro - h
          simp at h
      · rw [moves_cup] at hq
        simp only [if_true, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · refine ⟨by simpa using hl, by simp; omega, by simp, ?_, ?_⟩
          · cases l' <;> simp
          · rintro - h
            simp only [List.cons.injEq, true_and] at h
            subst h
            simp
        · refine ⟨by simpa using hl, by simp; omega, by simp, ?_, ?_⟩
          · cases l' <;> simp
          · rintro - h
            simp only [List.cons.injEq, true_and] at h
            subst h
            simp
  | _, _, cap V r, l, hl, q, hq => by
    match l, hl with
    | x :: m :: y :: l', hl =>
      rw [moves_cap] at hq
      cases m
      · cases x <;> cases y <;>
          simp only [Bool.false_eq_true, if_false, Bool.and_self, Bool.or_self,
            Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, if_true,
            List.mem_singleton, List.not_mem_nil] at hq
        · subst hq
          refine ⟨by simpa using hl, by simp; omega, by simp, ?_, by simp⟩
          cases l' <;> simp
        · subst hq
          refine ⟨by simpa using hl, by simp; omega, by simp, ?_, by simp⟩
          cases l' <;> simp
        · subst hq
          refine ⟨by simpa using hl, by simp; omega, by simp, ?_, by simp⟩
          cases l' <;> simp
      · simp at hq
  | _, _, cross o a b r, l, hl, q, hq => by
    match l, hl with
    | x :: m :: y :: l', hl =>
      rw [moves_cross] at hq
      cases m
      · cases x <;> cases y <;>
          simp only [Bool.false_eq_true, if_false, if_true, List.append_nil,
            List.nil_append, List.mem_cons, List.mem_nil_iff, or_false, List.cons_append] at hq
        · subst hq
          exact ⟨by simpa using hl, by simp, by simp, by simp, by simp⟩
        · rcases hq with rfl | rfl
          · exact ⟨by simpa using hl, by simp, by simp, by simp, by simp⟩
          · refine ⟨by simpa using hl, by simp, by simp, ?_, by simp⟩
            cases l' <;> simp
        · rcases hq with rfl | rfl
          · exact ⟨by simpa using hl, by simp, by simp, by simp, by simp⟩
          · refine ⟨by simpa using hl, by simp, by simp, ?_, by simp⟩
            cases l' <;> simp
        · rcases hq with rfl | rfl | rfl
          · exact ⟨by simpa using hl, by simp, by simp, by simp, by simp⟩
          · refine ⟨by simpa using hl, by simp, by simp, ?_, by simp⟩
            cases l' <;> simp
          · refine ⟨by simpa using hl, by simp, by simp, ?_, by simp⟩
            cases l' <;> simp
      · simp only [if_true, List.mem_singleton] at hq
        subst hq
        exact ⟨by simpa using hl, by simp, by simp, by simp, by simp⟩
  | _, _, curl o a r, l, hl, q, hq => by
    rw [moves_curl] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨by simpa using hl, by simp, fun h => h, fun h => h, by simp⟩
  | _, _, shift x (r := r) (r' := r') s, l, hl, q, hq => by
    match l, hl with
    | x₀ :: l', hl =>
      rw [moves_shift] at hq
      simp only [List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      have hl' : l'.length = r.length + 1 := by simpa using hl
      obtain ⟨h1, h2, -, h4, -⟩ := moves_spec t s l' hl' q' hq'
      refine ⟨by simp [h1], ?_, by simp, ?_, by simp⟩
      · simp only [List.count_cons, List.length_cons]
        omega
      · have hq1 : q'.1 ≠ [] := by
          intro h
          rw [h] at h1
          simp at h1
        have hl1 : l' ≠ [] := by
          intro h
          rw [h] at hl'
          simp at hl'
        obtain ⟨a, q'', hq''⟩ := List.exists_cons_of_ne_nil hq1
        obtain ⟨b, l'', hl''⟩ := List.exists_cons_of_ne_nil hl1
        rw [hq''] at h4 ⊢
        rw [hl''] at h4 ⊢
        simpa [List.getLast?_cons_cons] using h4

/-- The moves of an event send the labellings that a sweep can reach on its source row to
labellings that a sweep can reach on its target row. -/
theorem isReachedLabelling_of_mem_moves (t : C → Rˣ) {r r' : List (C × Bool)}
    (s : SweepStep C r r') {l : List Bool} (hl : IsReachedLabelling r.length l)
    {q : List Bool × R} (hq : q ∈ s.moves t l) : IsReachedLabelling r'.length q.1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := moves_spec t s l hl.1 q hq
  refine ⟨h1, by have := hl.2.1; omega, fun hr' hq' => ?_⟩
  by_cases hr : r = []
  · subst hr
    exact h5 rfl (isReachedLabelling_zero_iff.mp hl) hq'
  · exact hl.2.2 (by simpa using hr) ⟨h3 hq'.1, h4 hq'.2⟩

/-- The value at a labelling of a sum of weighted labellings. -/
theorem sum_map_single_apply (L : List (List Bool × R)) (u : List Bool) :
    (L.map fun q => Finsupp.single q.1 q.2).sum u =
      (L.map fun q => if q.1 = u then q.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons q L ih => simp [Finsupp.single_apply, ih]

/-- The transfer of an event sends combinations of labellings that a sweep can reach on its
source row to combinations of labellings that a sweep can reach on its target row. -/
theorem op_apply_eq_zero (t : C → Rˣ) {r r' : List (C × Bool)} (s : SweepStep C r r')
    {f : List Bool →₀ R} (hf : ∀ l, ¬IsReachedLabelling r.length l → f l = 0) {u : List Bool}
    (hu : ¬IsReachedLabelling r'.length u) : s.op t f u = 0 := by
  rw [op, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : IsReachedLabelling r.length l := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hl) (hf l h)
  rw [Finsupp.smul_apply, sum_map_single_apply]
  have : ((s.moves t l).map fun q => if q.1 = u then q.2 else (0 : R)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rw [if_neg]
    rintro rfl
    exact hu (isReachedLabelling_of_mem_moves t s hl' hq)
  rw [this, smul_zero]

end SweepStep

/-- The transfer of a sweep sends combinations of labellings that a sweep can reach on its
source row to combinations of labellings that a sweep can reach on its target row. -/
theorem Sweep.op_apply_eq_zero_of_not_isReachedLabelling {R : Type*} [CommRing R] (t : C → Rˣ) :
    ∀ {r r' : List (C × Bool)} (S : Sweep C r r') {f : List Bool →₀ R},
      (∀ l, ¬IsReachedLabelling r.length l → f l = 0) → ∀ {u : List Bool},
      ¬IsReachedLabelling r'.length u → S.op t f u = 0
  | _, _, Sweep.nil _, _, hf, _, hu => hf _ hu
  | _, _, Sweep.cons s S, _, hf, _, hu =>
    Sweep.op_apply_eq_zero_of_not_isReachedLabelling t S
      (fun _ hl => SweepStep.op_apply_eq_zero t s hf hl) hu

/-- On a row of two strands, the transfer of a sweep from the empty row vanishes outside the
labellings `true, true, false` and `false, true, true`. -/
theorem Sweep.op_single_apply_eq_zero {R : Type*} [CommRing R] (t : C → Rˣ) {x y : C × Bool}
    (S : Sweep C [] [x, y]) {u : List Bool} (hu : u ≠ [true, true, false])
    (hu' : u ≠ [false, true, true]) : S.op t (Finsupp.single [true] 1) u = 0 := by
  refine Sweep.op_apply_eq_zero_of_not_isReachedLabelling t S (fun l hl => ?_) ?_
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hl (isReachedLabelling_zero_iff.mpr rfl)
  · intro h
    rcases isReachedLabelling_two_iff.mp h with h | h
    · exact hu h
    · exact hu' h

end RibbonDiagramB
