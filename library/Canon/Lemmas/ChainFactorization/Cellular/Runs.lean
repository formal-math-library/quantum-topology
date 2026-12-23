/-
Cutting a list at marked entries.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Forall2

/-!
# Runs after marked entries

`ChainFactorization.runs p S` cuts `S` before each entry marked by `p`; `expandRuns` puts a list of
heads with their runs together again.  Re-cutting the blocks inserted along a circle, as
associativity of closed gluing needs, is cutting one list at two sets of marks.

* `ChainFactorization.runs_expandRuns`, `ChainFactorization.expandRuns_runs`: the two are inverse.
-/

namespace ChainFactorization

variable {E F : Type*}

/-- Heads followed by their runs, as one list. -/
def expandRuns (T : List (E × List E)) : List E := T.flatMap fun t => t.1 :: t.2

/-- Each marked entry with the unmarked entries that follow it. -/
def runs (p : E → Bool) : List E → List (E × List E)
  | [] => []
  | a :: S => if p a then (a, S.takeWhile fun b => !p b) :: runs p S else runs p S

/-- The heads of the runs are the marked entries. -/
theorem map_fst_runs (p : E → Bool) (S : List E) : (runs p S).map Prod.fst = S.filter p := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [runs, List.filter_cons]
    split <;> simp [ih]

/-- Runs consist of unmarked entries. -/
theorem not_of_mem_runs {p : E → Bool} {S : List E} {t : E × List E} (ht : t ∈ runs p S) {b : E}
    (hb : b ∈ t.2) : p b = false := by
  induction S with
  | nil => simp [runs] at ht
  | cons a S ih =>
    simp only [runs] at ht
    split at ht
    · rcases List.mem_cons.1 ht with rfl | ht
      · simpa using (List.all_eq_true.1 (List.all_takeWhile (p := fun b => !p b)) b hb)
      · exact ih ht
    · exact ih ht

/-- Unmarked entries in front are not seen. -/
theorem runs_append_of_false {p : E → Bool} {A : List E} (hA : ∀ a ∈ A, p a = false)
    (S : List E) : runs p (A ++ S) = runs p S := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.cons_append, runs, hA a List.mem_cons_self, if_neg Bool.false_ne_true]
    exact ih fun b hb => hA b (List.mem_cons_of_mem _ hb)

/-- Cutting recovers marked heads with unmarked runs. -/
theorem runs_expandRuns {p : E → Bool} {T : List (E × List E)}
    (h : ∀ t ∈ T, p t.1 = true ∧ ∀ b ∈ t.2, p b = false) : runs p (expandRuns T) = T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    have e : expandRuns (t :: T) = t.1 :: (t.2 ++ expandRuns T) := by simp [expandRuns]
    rw [e, runs, if_pos h1, runs_append_of_false h2, ih fun u hu => h u (List.mem_cons_of_mem _ hu),
      List.takeWhile_append_of_pos fun b hb => by simp [h2 b hb]]
    suffices hT : (expandRuns T).takeWhile (fun b => !p b) = [] by simp [hT]
    cases T with
    | nil => rfl
    | cons u T =>
      simp [expandRuns, (h u (List.mem_cons_of_mem _ List.mem_cons_self)).1]

/-- A list is its unmarked front followed by its runs. -/
theorem takeWhile_append_expandRuns (p : E → Bool) (S : List E) :
    (S.takeWhile fun b => !p b) ++ expandRuns (runs p S) = S := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [runs]
    cases ha : p a
    · simpa [ha] using ih
    · simp only [List.takeWhile_cons, ha, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        List.nil_append, expandRuns, List.flatMap_cons, List.cons_append]
      exact congrArg (a :: ·) ih

/-- A list that starts with a marked entry is its runs put together. -/
theorem expandRuns_runs {p : E → Bool} {a : E} (ha : p a = true) (S : List E) :
    expandRuns (runs p (a :: S)) = a :: S := by
  simpa [ha] using takeWhile_append_expandRuns p (a :: S)

/-- The concatenated runs are the unmarked entries, given a marked first entry. -/
theorem flatMap_snd_runs (p : E → Bool) {a : E} (ha : p a = true) (S : List E) :
    (runs p (a :: S)).flatMap Prod.snd = S.filter fun b => !p b := by
  have key : ∀ T : List (E × List E), (∀ t ∈ T, p t.1 = true ∧ ∀ b ∈ t.2, p b = false) →
      (expandRuns T).filter (fun b => !p b) = T.flatMap Prod.snd := by
    intro T hT
    induction T with
    | nil => rfl
    | cons t T ih =>
      obtain ⟨h1, h2⟩ := hT t List.mem_cons_self
      rw [expandRuns, List.flatMap_cons, List.cons_append, List.filter_cons_of_neg (by simp [h1]),
        List.filter_append, List.filter_eq_self.2 fun b hb => by simp [h2 b hb],
        List.flatMap_cons]
      exact congrArg (t.2 ++ ·) (ih fun u hu => hT u (List.mem_cons_of_mem _ hu))
  rw [← key _ fun t ht => ⟨?_, fun b hb => not_of_mem_runs ht hb⟩, expandRuns_runs ha,
    List.filter_cons_of_neg (by simp [ha])]
  exact (List.mem_filter.1 (map_fst_runs p _ ▸ List.mem_map_of_mem ht)).2

end ChainFactorization
