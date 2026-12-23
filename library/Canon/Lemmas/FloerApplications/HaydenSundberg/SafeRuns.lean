/-
A faster check that all triangles of a run pass a test.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleObstacle
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Runs tested with cheaper steps

`FarFloer.HaydenSundberg.runSafe` rotates the changed component at every step.  The rotation is
repeated here with plain recursors, which the kernel unfolds faster, and a triangle is compared
with the six half spaces beside a rectangle before its sides are looked at.

## Main results

* `FarFloer.HaydenSundberg.runSafe_of_safeNow`: the faster check proves the slower one.
* `FarFloer.HaydenSundberg.clearOf_of_clearFastB`: the same for the test against a rectangle.
-/

open Knot.PolygonChain

namespace FarFloer.HaydenSundberg

variable {α : Type*}

/-- The list without its first `k` members, by plain recursion. -/
def dropBy (k : ℕ) (l : List α) : List α :=
  Nat.rec l (fun _ r => List.casesOn r [] fun _ t => t) k

/-- The first `k` members of a list, by plain recursion. -/
def takeBy (k : ℕ) : List α → List α :=
  Nat.rec (fun _ => []) (fun _ r l => List.casesOn l [] fun a t => a :: r t) k

/-- One list followed by another, by plain recursion. -/
def appendBy (l m : List α) : List α :=
  List.rec m (fun a _ r => a :: r) l

/-- A list rotated by `k` places, without computing its length if `k` is smaller. -/
def rotateBy (k : ℕ) (l : List α) : List α :=
  match dropBy k l with
  | [] => l.rotate k
  | a :: t => appendBy (a :: t) (takeBy k l)

/-- It is the rotation. -/
theorem rotateBy_eq (k : ℕ) (l : List α) : rotateBy k l = l.rotate k := by
  have hd : ∀ k, dropBy k l = l.drop k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show List.casesOn (motive := fun _ => List α) (dropBy k l) [] (fun _ t => t) = _
      rw [ih, ← List.tail_drop]
      cases l.drop k <;> rfl
  have ht : ∀ (k : ℕ) (l : List α), takeBy k l = l.take k := by
    intro k
    induction k with
    | zero => intro l; cases l <;> rfl
    | succ k ih =>
      intro l
      cases l with
      | nil => rfl
      | cons a t => exact congrArg (a :: ·) (ih t)
  have ha : ∀ l m : List α, appendBy l m = l ++ m := by
    intro l m
    induction l with
    | nil => rfl
    | cons a t ih => exact congrArg (a :: ·) ih
  unfold rotateBy
  rw [hd, ht]
  cases h : l.drop k with
  | nil => rfl
  | cons a t =>
    show appendBy (a :: t) (l.take k) = _
    rw [ha, ← h, List.rotate_eq_drop_append_take]
    by_contra hk
    rw [List.drop_eq_nil_of_le (by omega)] at h
    exact List.noConfusion rfl (heq_of_eq h)

/-- All triangles of the run pass the test, with the faster rotation. -/
def safeNow (safe : Point → Point → Point → Bool) : List Step → List (List Point) → Bool :=
  fun steps => List.rec (fun _ => true) (fun st _ r S => Step.casesOn st
    (fun i k C =>
      match rotateBy k (S.getD i []) with
      | A :: B :: l => andCase (safe A B C) (r (S.set i (A :: C :: B :: l)))
      | _ => r S)
    (fun i k =>
      match rotateBy k (S.getD i []) with
      | A :: C :: B :: D :: l => andCase (safe A B C) (r (S.set i (A :: B :: D :: l)))
      | A :: C :: B :: _ => andCase (safe A B C) (r S)
      | _ => r S)) steps

/-- The check of a run that begins with an insertion. -/
theorem safeNow_insert (safe : Point → Point → Point → Bool) (i k : ℕ) (C : Point)
    (steps : List Step) (S : List (List Point)) :
    safeNow safe (.insert i k C :: steps) S = match rotateBy k (S.getD i []) with
      | A :: B :: l => andCase (safe A B C) (safeNow safe steps (S.set i (A :: C :: B :: l)))
      | _ => safeNow safe steps S := rfl

/-- The check of a run that begins with a deletion. -/
theorem safeNow_delete (safe : Point → Point → Point → Bool) (i k : ℕ) (steps : List Step)
    (S : List (List Point)) :
    safeNow safe (.delete i k :: steps) S = match rotateBy k (S.getD i []) with
      | A :: C :: B :: D :: l =>
        andCase (safe A B C) (safeNow safe steps (S.set i (A :: B :: D :: l)))
      | A :: C :: B :: _ => andCase (safe A B C) (safeNow safe steps S)
      | _ => safeNow safe steps S := rfl

/-- **The faster check proves the check**, for any test implying the one wanted. -/
theorem runSafe_of_safeNow {safe fast : Point → Point → Point → Bool}
    (hfast : ∀ A B C, fast A B C = true → safe A B C = true) :
    ∀ {steps : List Step} {S : List (List Point)}, safeNow fast steps S = true →
      runSafe safe steps S = true
  | [], _, _ => rfl
  | .insert i k C :: steps, S, h => by
    simp only [safeNow_insert, rotateBy_eq] at h
    simp only [runSafe, stepSafe, nextState]
    generalize (S.getD i []).rotate k = r at h ⊢
    rcases r with _ | ⟨A, _ | ⟨B, l⟩⟩
    · simp only [Bool.true_and]; exact runSafe_of_safeNow hfast h
    · simp only [Bool.true_and]; exact runSafe_of_safeNow hfast h
    · simp only [andCase_eq, Bool.and_eq_true] at h ⊢
      exact ⟨hfast _ _ _ h.1, runSafe_of_safeNow hfast h.2⟩
  | .delete i k :: steps, S, h => by
    simp only [safeNow_delete, rotateBy_eq] at h
    simp only [runSafe, stepSafe, nextState]
    generalize (S.getD i []).rotate k = r at h ⊢
    rcases r with _ | ⟨A, _ | ⟨C, _ | ⟨B, _ | ⟨D, l⟩⟩⟩⟩
    · simp only [Bool.true_and]; exact runSafe_of_safeNow hfast h
    · simp only [Bool.true_and]; exact runSafe_of_safeNow hfast h
    · simp only [Bool.true_and]; exact runSafe_of_safeNow hfast h
    · simp only [andCase_eq, Bool.and_eq_true] at h ⊢
      exact ⟨hfast _ _ _ h.1, runSafe_of_safeNow hfast h.2⟩
    · simp only [andCase_eq, Bool.and_eq_true] at h ⊢
      exact ⟨hfast _ _ _ h.1, runSafe_of_safeNow hfast h.2⟩

/-- Three values are less than a bound. -/
def allBelowB (a b c m : ℤ) : Bool := andCase (ltB a m) (andCase (ltB b m) (ltB c m))

/-- Three values are greater than a bound. -/
def allAboveB (a b c m : ℤ) : Bool := andCase (ltB m a) (andCase (ltB m b) (ltB m c))

/-- The vertices are in one of six open half spaces off the rectangle with sides
`rectSides a₀ a₁ c d₀ d₁`. -/
def offPlaneB (a₀ a₁ c d₀ d₁ : ℤ) (A B C : Point) : Bool :=
  orCase (allBelowB A.2.1 B.2.1 C.2.1 c) (orCase (allAboveB A.2.1 B.2.1 C.2.1 c)
    (orCase (allBelowB A.1 B.1 C.1 a₀) (orCase (allAboveB A.1 B.1 C.1 a₁)
      (orCase (allBelowB A.2.2 B.2.2 C.2.2 d₀) (allAboveB A.2.2 B.2.2 C.2.2 d₁)))))

/-- Such a triangle is clear of the sides. -/
theorem clearOf_of_offPlaneB {a₀ a₁ c d₀ d₁ : ℤ} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁) {A B C : Point}
    (h : offPlaneB a₀ a₁ c d₀ d₁ A B C = true) :
    clearOf (rectSides a₀ a₁ c d₀ d₁) A B C = true := by
  simp only [offPlaneB, allBelowB, allAboveB, andCase_eq, orCase_eq, ltB_eq_decide,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have key : ∀ P Q : Point, (a₀ ≤ P.1 ∧ P.1 ≤ a₁ ∧ P.2.1 = c ∧ d₀ ≤ P.2.2 ∧ P.2.2 ≤ d₁) →
      (a₀ ≤ Q.1 ∧ Q.1 ≤ a₁ ∧ Q.2.1 = c ∧ d₀ ≤ Q.2.2 ∧ Q.2.2 ≤ d₁) →
      (decide (Apart A B C P Q) && decide (P ≠ A ∧ P ≠ B ∧ Q ≠ A ∧ Q ≠ B)) = true := by
    intro P Q hP hQ
    have hne : ∀ X : Point, X = A ∨ X = B →
        (a₀ ≤ X.1 ∧ X.1 ≤ a₁ ∧ X.2.1 = c ∧ d₀ ≤ X.2.2 ∧ X.2.2 ≤ d₁) → False := by
      rintro X (rfl | rfl) hX <;> omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Or.inl ?_, fun e => hne P (.inl e) hP, fun e => hne P (.inr e) hP,
      fun e => hne Q (.inl e) hQ, fun e => hne Q (.inr e) hQ⟩
    simp only [boxApart, beside, Bool.cond_eq_ite, ltB_eq_decide, Bool.or_eq_true,
      decide_eq_true_eq]
    rcases h with h | h | h | h | h | h
    · exact Or.inl (Or.inr (by split_ifs <;> simp <;> omega))
    · exact Or.inl (Or.inr (by split_ifs <;> simp <;> omega))
    · exact Or.inl (Or.inl (by split_ifs <;> simp <;> omega))
    · exact Or.inl (Or.inl (by split_ifs <;> simp <;> omega))
    · exact Or.inr (by split_ifs <;> simp <;> omega)
    · exact Or.inr (by split_ifs <;> simp <;> omega)
  simp only [clearOf, rectSides, List.all_cons, List.all_nil, Bool.and_true]
  simp only [Bool.and_eq_true] at key ⊢
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_⟩ <;> simp <;> omega

/-- The triangle is clear of the rectangle, the half spaces being tried first. -/
def clearFastB (a₀ a₁ c d₀ d₁ : ℤ) (A B C : Point) : Bool :=
  orCase (offPlaneB a₀ a₁ c d₀ d₁ A B C) (clearOf (rectSides a₀ a₁ c d₀ d₁) A B C)

/-- **The faster test against a rectangle proves the test.** -/
theorem clearOf_of_clearFastB {a₀ a₁ c d₀ d₁ : ℤ} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁) {A B C : Point}
    (h : clearFastB a₀ a₁ c d₀ d₁ A B C = true) :
    clearOf (rectSides a₀ a₁ c d₀ d₁) A B C = true := by
  simp only [clearFastB, orCase_eq, Bool.or_eq_true] at h
  exact h.elim (clearOf_of_offPlaneB ha hd) id

end FarFloer.HaydenSundberg
