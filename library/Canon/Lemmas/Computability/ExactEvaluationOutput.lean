import Canon.Computability.Counting.ExactEvaluation

/-!
# The output of an exact evaluation problem

The word that lists a nonempty list of integers has the letter `0` at its first or second place:
it begins with the sign of the first integer, written `1 0` for a number that is not negative and
`0 1 1 0` for a negative one.  So the output of an exact evaluation problem on the word of an
instance with at least one value is not made of letters `1` alone, as its output on other words is.
-/

namespace Computability

/-- The word of a nonempty list of integers has the letter `0` at its first or second place. -/
theorem intListCode_getD_eq_zero (l : List ℤ) (h : l ≠ []) :
    (intListCode l).getD 0 1 = 0 ∨ (intListCode l).getD 1 1 = 0 := by
  obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil h
  by_cases hz : z < 0
  · left
    simp [intListCode, hz, natCode]
  · right
    simp [intListCode, hz, natCode]

/-- On a word that is decoded to an instance with at least one value, the output of the exact
evaluation problem is not made of letters `1` alone, provided that it is as long as the word of
the values. -/
theorem exactEvaluation_ne_one {α : Type*} (e : Encoding α (Fin 2)) (S : Set α) (v : α → List ℤ)
    (q : Polynomial ℕ) (n : ℕ) (w : Fin n → Fin 2) (a : α)
    (hd : e.decode (List.ofFn w) = some a) (ha : a ∈ S) (hv : v a ≠ [])
    (hq : (intListCode (v a)).length ≤ q.eval n) :
    ¬ ∀ i : Fin ((exactEvaluation e S v q).outLength n),
      (exactEvaluation e S v q).toFun n w i = 1 := by
  intro h
  have key : ∀ i : Fin (q.eval n), (intListCode (v a)).getD i 1 = 1 := by
    intro i
    have := h i
    simp only [exactEvaluation] at this
    rw [hd] at this
    simpa [ha] using this
  have hlt : ∀ k : ℕ, (intListCode (v a)).getD k 1 = 0 → k < q.eval n := by
    intro k hk
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hk
    exact absurd hk (by decide)
  rcases intListCode_getD_eq_zero (v a) hv with h0 | h0
  · exact absurd ((key ⟨0, hlt 0 h0⟩).symm.trans h0) (by decide)
  · exact absurd ((key ⟨1, hlt 1 h0⟩).symm.trans h0) (by decide)

/-- On a word that is decoded to something that is no instance, the output of the exact
evaluation problem is made of letters `1`. -/
theorem exactEvaluation_eq_one_of_notMem {α : Type*} (e : Encoding α (Fin 2)) (S : Set α)
    (v : α → List ℤ) (q : Polynomial ℕ) (n : ℕ) (w : Fin n → Fin 2) (a : α)
    (hd : e.decode (List.ofFn w) = some a) (ha : a ∉ S)
    (i : Fin ((exactEvaluation e S v q).outLength n)) :
    (exactEvaluation e S v q).toFun n w i = 1 := by
  simp only [exactEvaluation]
  rw [hd]
  simp [ha]

end Computability
