import Canon.Lemmas.Complexity.PolyTime.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Functions on a finite coded type

Whatever the code of a finite type is, the sizes of its values are bounded
(`Complexity.PCode.exists_size_le`) and every function on it is computed in polynomial time
(`Complexity.PolyTime.of_finite`): a transducer whose states are the words of bounded length
reads the code and writes, at the end, the code of the value.
-/

namespace Complexity

open PCode

variable {α β : Type} [PCode α] [PCode β]

/-- The sizes of the values of a finite coded type are bounded. -/
theorem PCode.exists_size_le (α : Type) [PCode α] [Finite α] : ∃ s, ∀ a : α, size a ≤ s := by
  cases nonempty_fintype α
  exact ⟨Finset.univ.sup fun a : α => size a, fun a =>
    Finset.le_sup (f := fun a : α => size a) (Finset.mem_univ a)⟩

/-- Every function on a finite coded type is computed in polynomial time. -/
theorem PolyTime.of_finite [Finite α] (f : α → β) : PolyTime f := by
  classical
  obtain ⟨s, hs⟩ := PCode.exists_size_le α
  have : Finite {w : List (Letter α) // w.length ≤ s} :=
    (List.finite_length_le (Letter α) s).to_subtype
  have : Fintype (Option {w : List (Letter α) // w.length ≤ s}) := Fintype.ofFinite _
  -- the state is the word read so far, or `none` once it is longer than every code
  let step : Option {w : List (Letter α) // w.length ≤ s} → Letter α →
      Option {w : List (Letter α) // w.length ≤ s} × List (Letter β) := fun q x =>
    (q.bind fun w => if h : (w.1 ++ [x]).length ≤ s then some ⟨w.1 ++ [x], h⟩ else none, [])
  let out : Option {w : List (Letter α) // w.length ≤ s} → List (Letter β) := fun q =>
    q.elim [] fun w => if h : ∃ a : α, enc a = w.1 then enc (f h.choose) else []
  have key : ∀ (v u : List (Letter α)) (hu : u.length ≤ s) (huv : (u ++ v).length ≤ s),
      fwdRun step out (some ⟨u, hu⟩) v = out (some ⟨u ++ v, huv⟩) := by
    intro v
    induction v with
    | nil =>
      intro u hu huv
      rw [fwdRun_nil]
      congr 3
      exact (List.append_nil u).symm
    | cons x v ih =>
      intro u hu huv
      have h1 : (u ++ [x]).length ≤ s := by
        rw [List.length_append, List.length_cons] at huv
        rw [List.length_append, List.length_singleton]
        omega
      have h2 : ((u ++ [x]) ++ v).length ≤ s := by rwa [List.append_assoc]
      have h3 : step (some ⟨u, hu⟩) x = (some ⟨u ++ [x], h1⟩, []) :=
        Prod.ext (dif_pos h1) rfl
      rw [fwdRun_cons, h3, List.nil_append, ih (u ++ [x]) h1 h2]
      congr 3
      exact List.append_assoc u [x] v
  refine PolyTime.of_polyFun (polyFun_fwdRun step out (some ⟨[], Nat.zero_le s⟩)) fun a => ?_
  have h : ∃ a' : α, enc a' = [] ++ enc a := ⟨a, rfl⟩
  rw [key (enc a) [] (Nat.zero_le s) (hs a)]
  change (if h : ∃ a' : α, enc a' = [] ++ enc a then enc (f h.choose) else []) = enc (f a)
  rw [dif_pos h, enc_injective h.choose_spec]

end Complexity
