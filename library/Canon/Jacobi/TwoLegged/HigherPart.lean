/-
The part of degree at least two of a two-legged series.
-/
import Canon.Jacobi.TwoLegged
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The higher part of a two-legged series

A series `β` of connected open diagrams with two legs is `c s + β'`, with the strut `s`, the only
such diagram of degree one, and a part `β'` of degree at least two.

## Main definition

* `StatementNotions.higherPart`: the part `β'`.
-/

noncomputable section

namespace StatementNotions

open Jacobi Jacobi.TangleSpace

variable (k : Type*) [Field k] [CharZero k]
  (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))

/-- The part `β'` of degree at least two of a series `β = c s + β'` of connected open diagrams
with two legs, `s` the strut: its terms are those of `β` in the degrees from two on, and zero in
the degrees zero and one.

See more: standard textbooks -/
def higherPart (hβ : IsTwoLegged k β) :
    {γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) //
      IsTwoLegged k γ ∧ γ ∈ GradedCompletion.degreeGE _ 2} :=
  ⟨GradedCompletion.mk _ fun d =>
      ⟨if 2 ≤ d then GradedCompletion.component _ d β else 0, by
        split_ifs
        · exact GradedCompletion.component_mem d β
        · exact zero_mem _⟩,
    fun d => by
      rw [GradedCompletion.component_mk]
      dsimp only
      split_ifs
      · exact hβ d
      · exact zero_mem _,
    GradedCompletion.mem_degreeGE.mpr fun d hd => by
      rw [GradedCompletion.component_mk]
      exact if_neg (by omega)⟩

/-- The terms of the part of degree at least two. -/
theorem component_higherPart (hβ : IsTwoLegged k β) (d : ℕ) :
    GradedCompletion.component _ d (higherPart k β hβ).1 =
      if 2 ≤ d then GradedCompletion.component _ d β else 0 := by
  rw [higherPart, GradedCompletion.component_mk]

end StatementNotions

end
