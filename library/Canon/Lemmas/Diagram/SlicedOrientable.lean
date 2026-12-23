/-
Every sliced tangle diagram can be oriented.
-/
import Canon.Diagram.Sliced
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Basic

/-!
# Sliced diagrams are orientable

A sliced tangle diagram is a word of rows of elementary pieces, and an orientation of it
(`Diagram.Sliced.IsOrientation`) gives a direction to every strand at every horizontal line
between two rows, consistently along each piece.  This file proves that every sliced diagram has
an orientation: `Diagram.Sliced.exists_isOrientation`.

The strands of a diagram wander up and down through the rows, so the directions along one line
cannot be chosen independently.  The proof records the directions along a line as a list of
*literals*: a literal is a variable (a natural number) with a sign, and a list of literals
without repetition stands for all the lists of directions got by giving values to the variables.
A variable occurs at most twice in such a list, with opposite signs, which is how the two ends of
an arc that comes back to the line are kept opposite.  Adding a row on top of a diagram changes
the list: a vertical strand or a crossing moves literals, a minimum brings in a new variable with
both signs, and a maximum identifies two variables (or removes a variable that occurs twice).

The proof has two steps: one row of pieces transforms lists of literals, and by induction on the
rows the directions along the top line of a sliced diagram that extend to an orientation include
all the values of a list of literals.

## Main result

* `Diagram.Sliced.exists_isOrientation`: every sliced tangle diagram has an orientation.
-/

namespace Diagram

namespace Sliced

/-- The value of a literal, a variable `l.1` with a sign `l.2`, when the variables take the
values `ρ`: the value of the variable, reversed if the sign is `true`. -/
private def litValue (ρ : ℕ → Bool) (l : ℕ × Bool) : Bool := xor (ρ l.1) l.2

/-- The substitution that identifies the variable of the literal `q₁` with that of `q₀` in such a
way that `q₀` and `q₁` take opposite values. -/
private def litSubst (q₀ q₁ l : ℕ × Bool) : ℕ × Bool :=
  if l.1 = q₁.1 then (q₀.1, xor l.2 (q₀.2 == q₁.2)) else l

/-- The values of the variables that turn the substitution `litSubst q₀ q₁` into evaluation. -/
private def litAssign (q₀ q₁ : ℕ × Bool) (ρ : ℕ → Bool) : ℕ → Bool :=
  Function.update ρ q₁.1 (xor (ρ q₀.1) (q₀.2 == q₁.2))

/-- Evaluating after the substitution `litSubst q₀ q₁` is evaluating at the values
`litAssign q₀ q₁ ρ`. -/
private theorem litValue_litAssign (q₀ q₁ : ℕ × Bool) (ρ : ℕ → Bool) (l : ℕ × Bool) :
    litValue (litAssign q₀ q₁ ρ) l = litValue ρ (litSubst q₀ q₁ l) := by
  obtain ⟨v, s⟩ := l
  by_cases h : v = q₁.1
  · subst h
    simp only [litValue, litAssign, litSubst, Function.update_self, if_true]
    cases ρ q₀.1 <;> cases s <;> cases (q₀.2 == q₁.2) <;> rfl
  · simp [litValue, litAssign, litSubst, h]

/-- At the values `litAssign q₀ q₁ ρ` two distinct literals `q₀` and `q₁` take opposite
values. -/
private theorem litValue_litAssign_ne {q₀ q₁ : ℕ × Bool} (h : q₀ ≠ q₁) (ρ : ℕ → Bool) :
    (litValue (litAssign q₀ q₁ ρ) q₀ != litValue (litAssign q₀ q₁ ρ) q₁) = true := by
  obtain ⟨v₀, s₀⟩ := q₀
  obtain ⟨v₁, s₁⟩ := q₁
  by_cases hv : v₀ = v₁
  · subst hv
    have hs : s₀ ≠ s₁ := fun hs => h (by rw [hs])
    simp only [litValue, litAssign, Function.update_self]
    revert hs
    cases ρ v₀ <;> cases s₀ <;> cases s₁ <;> simp
  · simp only [litValue, litAssign, Function.update_self, Function.update_of_ne hv]
    cases ρ v₀ <;> cases s₀ <;> cases s₁ <;> rfl

/-- The substitution `litSubst q₀ q₁` is injective on the literals other than `q₀` and `q₁`. -/
private theorem litSubst_injOn {q₀ q₁ l l' : ℕ × Bool} (h₀ : l ≠ q₀) (h₁ : l ≠ q₁)
    (h₀' : l' ≠ q₀) (h₁' : l' ≠ q₁) (h : litSubst q₀ q₁ l = litSubst q₀ q₁ l') : l = l' := by
  obtain ⟨v₀, s₀⟩ := q₀
  obtain ⟨v₁, s₁⟩ := q₁
  obtain ⟨v, s⟩ := l
  obtain ⟨v', s'⟩ := l'
  simp only [litSubst] at h
  simp only [ne_eq, Prod.mk.injEq, not_and] at h₀ h₁ h₀' h₁'
  by_cases hv : v = v₁ <;> by_cases hv' : v' = v₁
  · subst hv hv'
    simp only [if_true, Prod.mk.injEq, true_and] at h
    have : s = s' := by
      revert h
      cases s <;> cases s' <;> cases (s₀ == s₁) <;> simp
    rw [this]
  · subst hv
    simp only [if_true, if_neg hv', Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exfalso
    have hs : s ≠ s₁ := h₁ rfl
    refine h₀' rfl ?_
    rw [← h]
    revert hs
    cases s <;> cases s₀ <;> cases s₁ <;> simp
  · subst hv'
    simp only [if_true, if_neg hv, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exfalso
    have hs : s' ≠ s₁ := h₁' rfl
    refine h₀ rfl ?_
    rw [h]
    revert hs
    cases s' <;> cases s₀ <;> cases s₁ <;> simp
  · simpa only [if_neg hv, if_neg hv'] using h

/-- One row of pieces transforms lists of literals.  Let the literals `Q` along the bottom line
of a row `s`, together with further literals `P`, be without repetition.  Then there are literals
`T` along the top line of the row and literals `P'` in place of `P`, together without repetition,
such that for all values `ρ` of the variables there are values `ρ'` for which `P` at `ρ'` has the
values of `P'` at `ρ` and the directions `T` at `ρ` and `Q` at `ρ'` fit the pieces of the row. -/
private theorem exists_literals_orientedRow (s : List Elementary) :
    ∀ P Q : List (ℕ × Bool), (Q ++ P).Nodup → Q.length = simpleEnds s false →
      ∃ P' T : List (ℕ × Bool), (T ++ P').Nodup ∧ T.length = simpleEnds s true ∧
        P'.length = P.length ∧ ∀ ρ : ℕ → Bool, ∃ ρ' : ℕ → Bool,
          P'.map (litValue ρ) = P.map (litValue ρ') ∧
            orientedRow s (T.map (litValue ρ)) (Q.map (litValue ρ')) = true := by
  induction s with
  | nil =>
    intro P Q hnd hlen
    have hQ : Q = [] := List.eq_nil_of_length_eq_zero (by simpa [simpleEnds] using hlen)
    subst hQ
    exact ⟨P, [], by simpa using hnd, by simp [simpleEnds], rfl, fun ρ => ⟨ρ, rfl, rfl⟩⟩
  | cons e s ih =>
    intro P Q hnd hlen
    have hends : ∀ b, simpleEnds (e :: s) b = e.ends b + simpleEnds s b := fun b => by
      simp [simpleEnds]
    rw [hends] at hlen
    cases e with
    | id =>
      have hb : Elementary.id.ends false = 1 := rfl
      have ht : Elementary.id.ends true = 1 := rfl
      rw [hb] at hlen
      obtain _ | ⟨q, Q⟩ := Q
      · simp only [List.length_nil] at hlen
        omega
      have hnd' : (Q ++ q :: P).Nodup := (List.perm_middle.nodup_iff).2 (by simpa using hnd)
      have hlen' : Q.length = simpleEnds s false := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨P'', T, hnd'', hT, hP, h⟩ := ih (q :: P) Q hnd' hlen'
      obtain _ | ⟨q', P'⟩ := P''
      · simp at hP
      refine ⟨P', q' :: T, ?_, ?_, by simpa using hP, fun ρ => ?_⟩
      · simpa using (List.perm_middle.nodup_iff).1 hnd''
      · rw [hends, List.length_cons, hT, ht]
        omega
      · obtain ⟨ρ', hρ, hrow⟩ := h ρ
        simp only [List.map_cons, List.cons.injEq] at hρ
        refine ⟨ρ', hρ.2, ?_⟩
        simp [orientedRow, hρ.1, hrow]
    | crossPos =>
      have hb : Elementary.crossPos.ends false = 2 := rfl
      have ht : Elementary.crossPos.ends true = 2 := rfl
      rw [hb] at hlen
      obtain _ | ⟨q₀, _ | ⟨q₁, Q⟩⟩ := Q
      · simp only [List.length_nil] at hlen
        omega
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      have hnd' : (Q ++ q₀ :: q₁ :: P).Nodup := by
        refine (List.Perm.nodup_iff ?_).1 hnd
        simpa using (List.perm_append_comm (l₁ := [q₀, q₁]) (l₂ := Q)).append_right P
      have hlen' : Q.length = simpleEnds s false := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨P'', T, hnd'', hT, hP, h⟩ := ih (q₀ :: q₁ :: P) Q hnd' hlen'
      obtain _ | ⟨q₀', _ | ⟨q₁', P'⟩⟩ := P''
      · simp at hP
      · simp at hP
      refine ⟨P', q₁' :: q₀' :: T, ?_, ?_, by simpa using hP, fun ρ => ?_⟩
      · refine (List.Perm.nodup_iff ?_).1 hnd''
        have h₁ : T ++ q₀' :: q₁' :: P' = T ++ [q₀', q₁'] ++ P' := by simp
        have h₂ : q₁' :: q₀' :: T ++ P' = [q₁', q₀'] ++ T ++ P' := by simp
        rw [h₁, h₂]
        exact (List.perm_append_comm.trans ((List.Perm.swap _ _ _).append_right T)).append_right P'
      · rw [hends, List.length_cons, List.length_cons, hT, ht]
        omega
      · obtain ⟨ρ', hρ, hrow⟩ := h ρ
        simp only [List.map_cons, List.cons.injEq] at hρ
        refine ⟨ρ', hρ.2.2, ?_⟩
        simp [orientedRow, hρ.1, hρ.2.1, hrow]
    | crossNeg =>
      have hb : Elementary.crossNeg.ends false = 2 := rfl
      have ht : Elementary.crossNeg.ends true = 2 := rfl
      rw [hb] at hlen
      obtain _ | ⟨q₀, _ | ⟨q₁, Q⟩⟩ := Q
      · simp only [List.length_nil] at hlen
        omega
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      have hnd' : (Q ++ q₀ :: q₁ :: P).Nodup := by
        refine (List.Perm.nodup_iff ?_).1 hnd
        simpa using (List.perm_append_comm (l₁ := [q₀, q₁]) (l₂ := Q)).append_right P
      have hlen' : Q.length = simpleEnds s false := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨P'', T, hnd'', hT, hP, h⟩ := ih (q₀ :: q₁ :: P) Q hnd' hlen'
      obtain _ | ⟨q₀', _ | ⟨q₁', P'⟩⟩ := P''
      · simp at hP
      · simp at hP
      refine ⟨P', q₁' :: q₀' :: T, ?_, ?_, by simpa using hP, fun ρ => ?_⟩
      · refine (List.Perm.nodup_iff ?_).1 hnd''
        have h₁ : T ++ q₀' :: q₁' :: P' = T ++ [q₀', q₁'] ++ P' := by simp
        have h₂ : q₁' :: q₀' :: T ++ P' = [q₁', q₀'] ++ T ++ P' := by simp
        rw [h₁, h₂]
        exact (List.perm_append_comm.trans ((List.Perm.swap _ _ _).append_right T)).append_right P'
      · rw [hends, List.length_cons, List.length_cons, hT, ht]
        omega
      · obtain ⟨ρ', hρ, hrow⟩ := h ρ
        simp only [List.map_cons, List.cons.injEq] at hρ
        refine ⟨ρ', hρ.2.2, ?_⟩
        simp [orientedRow, hρ.1, hρ.2.1, hrow]
    | max =>
      have hb : Elementary.max.ends false = 2 := rfl
      have ht : Elementary.max.ends true = 0 := rfl
      rw [hb] at hlen
      obtain _ | ⟨q₀, _ | ⟨q₁, Q⟩⟩ := Q
      · simp only [List.length_nil] at hlen
        omega
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      have hlen' : (Q.map (litSubst q₀ q₁)).length = simpleEnds s false := by
        simp only [List.length_cons] at hlen
        rw [List.length_map]
        omega
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨h01, h0⟩, h1, hnd⟩ := hnd
      have hnd' : (Q.map (litSubst q₀ q₁) ++ P.map (litSubst q₀ q₁)).Nodup := by
        rw [← List.map_append]
        refine List.Nodup.map_on (fun l hl l' hl' hll' => ?_) hnd
        exact litSubst_injOn (fun h : l = q₀ => h0 (h ▸ hl)) (fun h : l = q₁ => h1 (h ▸ hl))
          (fun h : l' = q₀ => h0 (h ▸ hl')) (fun h : l' = q₁ => h1 (h ▸ hl')) hll'
      obtain ⟨P', T, hnd'', hT, hP, h⟩ := ih _ _ hnd' hlen'
      refine ⟨P', T, hnd'', ?_, by simpa using hP, fun ρ => ?_⟩
      · rw [hends, hT, ht]
        omega
      · obtain ⟨ρ₁, hρ, hrow⟩ := h ρ
        refine ⟨litAssign q₀ q₁ ρ₁, ?_, ?_⟩
        · rw [hρ, List.map_map]
          exact List.map_congr_left fun l _ => (litValue_litAssign q₀ q₁ ρ₁ l).symm
        · have hQ : Q.map (litValue (litAssign q₀ q₁ ρ₁)) =
              (Q.map (litSubst q₀ q₁)).map (litValue ρ₁) := by
            rw [List.map_map]
            exact List.map_congr_left fun l _ => litValue_litAssign q₀ q₁ ρ₁ l
          simp only [List.map_cons, hQ]
          rw [orientedRow, litValue_litAssign_ne h01, hrow]
          rfl
    | min =>
      have hb : Elementary.min.ends false = 0 := rfl
      have ht : Elementary.min.ends true = 2 := rfl
      rw [hb] at hlen
      have hlen' : Q.length = simpleEnds s false := by omega
      obtain ⟨v, hv⟩ : ∃ v : ℕ, ∀ l ∈ Q ++ P, l.1 ≠ v := by
        obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((Q ++ P).map Prod.fst).toFinset
        refine ⟨v, fun l hl h => hv ?_⟩
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨l, hl, h⟩
      have hnd' : (Q ++ (v, false) :: (v, true) :: P).Nodup := by
        refine (List.Perm.nodup_iff ?_).1
          (show ((v, false) :: (v, true) :: (Q ++ P)).Nodup from ?_)
        · have h₁ : Q ++ (v, false) :: (v, true) :: P = Q ++ [(v, false), (v, true)] ++ P := by
            simp
          have h₂ : (v, false) :: (v, true) :: (Q ++ P) = [(v, false), (v, true)] ++ Q ++ P := by
            simp
          rw [h₁, h₂]
          exact List.perm_append_comm.append_right P
        · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h => hv _ h rfl, hnd⟩⟩
          simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or]
          exact fun h => hv _ h rfl
      obtain ⟨P'', T, hnd'', hT, hP, h⟩ := ih ((v, false) :: (v, true) :: P) Q hnd' hlen'
      obtain _ | ⟨a, _ | ⟨b, P'⟩⟩ := P''
      · simp at hP
      · simp at hP
      refine ⟨P', a :: b :: T, ?_, ?_, by simpa using hP, fun ρ => ?_⟩
      · refine (List.Perm.nodup_iff ?_).1 hnd''
        have h₁ : T ++ a :: b :: P' = T ++ [a, b] ++ P' := by simp
        have h₂ : a :: b :: T ++ P' = [a, b] ++ T ++ P' := by simp
        rw [h₁, h₂]
        exact List.perm_append_comm.append_right P'
      · rw [hends, List.length_cons, List.length_cons, hT, ht]
        omega
      · obtain ⟨ρ', hρ, hrow⟩ := h ρ
        simp only [List.map_cons, List.cons.injEq] at hρ
        refine ⟨ρ', hρ.2.2, ?_⟩
        simp only [List.map_cons]
        rw [orientedRow, hρ.1, hρ.2.1, hrow]
        simp [litValue]

/-- The directions along the top line of a sliced tangle diagram that extend to an orientation
of the diagram include all the values of a list of literals without repetition. -/
private theorem exists_literals_isOrientation (w : List (List Elementary)) :
    ∀ {b t : ℕ}, IsSliced w b t → ∃ L : List (ℕ × Bool), L.Nodup ∧ L.length = t ∧
      ∀ ρ : ℕ → Bool, ∃ o : List (List Bool), IsOrientation w (L.map (litValue ρ) :: o) := by
  induction w with
  | nil =>
    intro b t _
    refine ⟨(List.range t).map fun v => (v, false), ?_, by simp, fun ρ => ⟨[], trivial⟩⟩
    exact List.nodup_range.map fun v v' h => (Prod.mk.inj h).1
  | cons s w ih =>
    intro b t h
    obtain ⟨ht, hw⟩ := h
    obtain ⟨L, hL, hlen, hor⟩ := ih hw
    obtain ⟨P', T, hnd, hT, -, h⟩ :=
      exists_literals_orientedRow s [] L (by simpa using hL) hlen
    refine ⟨T, (List.nodup_append.1 hnd).1, hT.trans ht, fun ρ => ?_⟩
    obtain ⟨ρ', -, hrow⟩ := h ρ
    obtain ⟨o, ho⟩ := hor ρ'
    exact ⟨L.map (litValue ρ') :: o, hrow, ho⟩

/-- Every sliced tangle diagram can be oriented: there are directions for its strands along all
the horizontal lines that bound its rows which fit every piece of every row. -/
theorem exists_isOrientation {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t) :
    ∃ o : List (List Bool), IsOrientation w o := by
  obtain ⟨L, -, -, hor⟩ := exists_literals_isOrientation w h
  obtain ⟨o, ho⟩ := hor fun _ => false
  exact ⟨_, ho⟩

end Sliced

end Diagram
