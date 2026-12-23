/-
Statement of the existence and uniqueness of sign assignments.
-/
import Canon.Grid.SignAssignment
import Canon.Grid.State

namespace Grid

/-- Existence and uniqueness up to gauge of sign assignments (Theorem 4.2 of Manolescu, Ozsváth,
Szabó and Thurston): for every grid number `n ≥ 1` there is a sign assignment on the toroidal grid
of size `n`, and any two sign assignments `S₁`, `S₂` differ by a function `f` from the set of
grid states to the signs, in the sense that `S₁ r = f x * f y * S₂ r` for every empty rectangle
`r` from a grid state `x` to a grid state `y`.

Catalogue: qt-thm-existence-and-uniqueness-of-sign-assignments
First proved or stated (we believe): Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology. -/
theorem exists_signAssignment_and_eq_up_to_gauge (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SignAssignment n) ∧
      ∀ S₁ S₂ : SignAssignment n, ∃ f : State n → ℤˣ,
        ∀ r : EmptyRectB n, S₁.sign r = f r.src * f r.tgt * S₂.sign r := sorry

end Grid
