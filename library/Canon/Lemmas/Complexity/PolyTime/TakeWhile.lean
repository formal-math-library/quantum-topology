/-
The beginning of a list up to the first member that fails a test, and the rest, in polynomial
time.
-/
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Cases

/-!
# `takeWhile` and `dropWhile` in polynomial time

For a test and a list computed in polynomial time (`Complexity.PolyTime`), the members of the
list before the first one that fails the test, and the members from that one on, are computed in
polynomial time: `Complexity.PolyTime.takeWhile`, `Complexity.PolyTime.dropWhile`.
-/

namespace Complexity

open PCode

variable {α γ : Type} [PCode α] [PCode γ]

section TakeWhile

omit [PCode α] in
/-- The fold that gathers the members of a list up to the first one that fails a test. -/
theorem foldl_takeWhile (p : α → Bool) (l u : List α) :
    l.foldl (fun (acc : List α × Bool) a => if acc.2 && p a then (a :: acc.1, true)
      else (acc.1, false)) (u, true) = ((l.takeWhile p).reverse ++ u, l.all p) ∧
    l.foldl (fun (acc : List α × Bool) a => if acc.2 && p a then (a :: acc.1, true)
      else (acc.1, false)) (u, false) = (u, false) := by
  set f : List α × Bool → α → List α × Bool := fun acc a =>
    if acc.2 && p a then (a :: acc.1, true) else (acc.1, false) with hf
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    have h2 : f (u, false) a = (u, false) := by simp [hf]
    constructor
    · rw [List.foldl_cons]
      by_cases h : p a
      · have h1 : f (u, true) a = (a :: u, true) := by simp [hf, h]
        rw [h1, (ih (a :: u)).1]
        simp [h]
      · have h1 : f (u, true) a = (u, false) := by simp [hf, h]
        rw [h1, (ih u).2]
        simp [h]
    · rw [List.foldl_cons, h2]
      exact (ih u).2

/-- The members of a list before the first one that fails a test depending on the parameter,
both computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.takeWhile {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyTime fun x : γ × α => p x.1 x.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).takeWhile (p c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  have hfold : PolyTime fun c => (l c).foldl (fun (acc : List α × Bool) a =>
      if acc.2 && p c a then (a :: acc.1, true) else (acc.1, false)) ([], true) := by
    refine PolyTime.foldl_of_size_le_add (f := fun c (acc : List α × Bool) a =>
      if acc.2 && p c a then (a :: acc.1, true) else (acc.1, false)) ?_ (by fun_prop) hl
      (ql + 1) fun c b a ha => ?_
    · have h1 : PolyTime fun x : γ × (List α × Bool) × α => x.2.1.2 && p x.1 x.2.2 := by
        have h2 : PolyTime fun x : γ × (List α × Bool) × α => p (x.1, x.2.2).1 (x.1, x.2.2).2 :=
          hp.comp (g := fun x : γ × (List α × Bool) × α => (x.1, x.2.2)) (by fun_prop)
        exact PolyTime.band (by fun_prop) h2
      have h3 : PolyTime fun x : γ × (List α × Bool) × α =>
          cond (x.2.1.2 && p x.1 x.2.2) (x.2.2 :: x.2.1.1, true) (x.2.1.1, false) :=
        PolyTime.bif h1 (by fun_prop) (by fun_prop)
      refine h3.congr fun x => ?_
      cases x.2.1.2 && p x.1 x.2.2 <;> rfl
    · have h1 : size a ≤ ql.eval (size c) := (size_le_of_mem ha).trans (hql c)
      have hb : ∀ t : Bool, size t = 1 := fun t => rfl
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      split_ifs
      · simp only [size_prod, size_cons, hb]
        omega
      · simp only [size_prod, hb]
        omega
  have hrev : PolyTime fun c => ((l c).foldl (fun (acc : List α × Bool) a =>
      if acc.2 && p c a then (a :: acc.1, true) else (acc.1, false)) ([], true)).1.reverse := by
    fun_prop
  refine hrev.congr fun c => ?_
  rw [(foldl_takeWhile (p c) (l c) []).1]
  simp

/-- The members of a list from the first one that fails a test depending on the parameter, both
computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.dropWhile {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyTime fun x : γ × α => p x.1 x.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).dropWhile (p c) := by
  have h : PolyTime fun c => (l c).drop ((l c).takeWhile (p c)).length :=
    PolyTime.drop (n := fun c => ((l c).takeWhile (p c)).length)
      (PolyTime.length (PolyTime.takeWhile hp hl)) hl
  refine h.congr fun c => ?_
  have h1 := List.takeWhile_append_dropWhile (p := p c) (l := l c)
  have h2 : ((l c).takeWhile (p c) ++ (l c).dropWhile (p c)).drop
      ((l c).takeWhile (p c)).length = (l c).dropWhile (p c) := List.drop_left
  rwa [h1] at h2

end TakeWhile

end Complexity
