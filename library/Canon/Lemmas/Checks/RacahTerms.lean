/-
Racah's sum for a 6j-symbol has a term exactly if the 6-tuple of spins is admissible.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic

/-!
# The terms of Racah's sum

A 6-tuple `b` of half-integers has the four triangle sums `T₀, …, T₃` and the three quadrilateral
sums `Q₁, Q₂, Q₃`. Racah's formula for the `6j`-symbol of `b` is a sum over the integers `z`
between the `T`s and the `Q`s. The twelve differences `Q_j - T_i` are the twelve differences of the
triangle inequalities, so that the formula has a term exactly if `b` is admissible.

## Main results

* `Checks.RacahTerms.isAdmissibleSpinTuple_iff`: a 6-tuple of half-integers with integral triangle
  sums is admissible exactly if Racah's sum has a term.
* `Checks.RacahTerms.isAdmissibleSpinTuple_swap`, `Checks.RacahTerms.isAdmissibleSpinTuple_rotate`,
  `Checks.RacahTerms.isAdmissibleSpinTuple_turn`: the symmetries of the tetrahedron, which permute
  the columns of the symbol and turn two columns upside down, keep the admissible tuples.
-/

namespace Checks.RacahTerms

open QuantumGroup

/-- The sums `T₀, …, T₃` over the four triples of a 6-tuple. -/
def triangleSum (b : Fin 6 → ℚ) : Fin 4 → ℚ :=
  ![b 0 + b 1 + b 2, b 0 + b 4 + b 5, b 3 + b 1 + b 5, b 3 + b 4 + b 2]

/-- The sums `Q₁, Q₂, Q₃` over the three quadruples of a 6-tuple. -/
def squareSum (b : Fin 6 → ℚ) : Fin 3 → ℚ :=
  ![b 0 + b 3 + b 1 + b 4, b 0 + b 3 + b 2 + b 5, b 1 + b 4 + b 2 + b 5]

/-- A 6-tuple is admissible exactly if it consists of non-negative half-integers, its four
triangle sums are integers, and there is an integer `z` for which all factorials `[z - T_i]!` and
`[Q_j - z]!` of Racah's sum are defined. -/
theorem isAdmissibleSpinTuple_iff (b : Fin 6 → ℚ) :
    IsAdmissibleSpinTuple b ↔
      (∀ i, ∃ n : ℕ, 2 * b i = n) ∧ (∀ i, ∃ n : ℕ, triangleSum b i = n) ∧
        ∃ z : ℤ, (∀ i, triangleSum b i ≤ z) ∧ ∀ j, (z : ℚ) ≤ squareSum b j := by
  constructor
  · rintro ⟨⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, a₁, a₂, a₃, t₀, k₀⟩,
      ⟨⟨_, n₄, n₅, _, h₄, h₅⟩, b₁, b₂, b₃, t₁, k₁⟩,
      ⟨⟨n₃, _, _, h₃, _, _⟩, c₁, c₂, c₃, t₂, k₂⟩, ⟨_, d₁, d₂, d₃, t₃, k₃⟩⟩
    have hT : ∀ i, triangleSum b i = (![t₀, t₁, t₂, t₃] i : ℕ) := by
      intro i; fin_cases i <;> assumption
    refine ⟨fun i => ⟨![n₀, n₁, n₂, n₃, n₄, n₅] i, by fin_cases i <;> assumption⟩,
      fun i => ⟨_, hT i⟩, ?_⟩
    obtain ⟨k, hk⟩ := Finite.exists_max ![t₀, t₁, t₂, t₃]
    refine ⟨(![t₀, t₁, t₂, t₃] k : ℕ), fun i => ?_, fun j => ?_⟩
    · rw [hT]
      exact_mod_cast hk i
    · rw [Int.cast_natCast, ← hT]
      fin_cases k <;> fin_cases j <;> simp [triangleSum, squareSum] <;> linarith
  · rintro ⟨hb, hT, z, hz, hQ⟩
    have h := fun i j => (hz i).trans (hQ j)
    simp only [triangleSum, squareSum, Fin.forall_fin_succ, Fin.isValue, Fin.reduceSucc,
      Matrix.cons_val] at h
    choose n hn using hb
    refine ⟨⟨⟨_, _, _, hn 0, hn 1, hn 2⟩, ?_, ?_, ?_, hT 0⟩,
      ⟨⟨_, _, _, hn 0, hn 4, hn 5⟩, ?_, ?_, ?_, hT 1⟩,
      ⟨⟨_, _, _, hn 3, hn 1, hn 5⟩, ?_, ?_, ?_, hT 2⟩,
      ⟨⟨_, _, _, hn 3, hn 4, hn 2⟩, ?_, ?_, ?_, hT 3⟩⟩ <;> linarith

/-- Two entries of an admissible triple can be exchanged. -/
theorem isAdmissibleSpinTriple_swap {x y z : ℚ} (h : IsAdmissibleSpinTriple x y z) :
    IsAdmissibleSpinTriple y x z := by
  obtain ⟨⟨k, l, m, hk, hl, hm⟩, h₁, h₂, h₃, n, hn⟩ := h
  exact ⟨⟨l, k, m, hl, hk, hm⟩, by linarith, h₃, h₂, n, by linarith⟩

/-- The entries of an admissible triple can be turned. -/
theorem isAdmissibleSpinTriple_rotate {x y z : ℚ} (h : IsAdmissibleSpinTriple x y z) :
    IsAdmissibleSpinTriple y z x := by
  obtain ⟨⟨k, l, m, hk, hl, hm⟩, h₁, h₂, h₃, n, hn⟩ := h
  exact ⟨⟨l, m, k, hl, hm, hk⟩, h₃, by linarith, by linarith, n, by linarith⟩

/-- The first two columns of an admissible 6-tuple can be exchanged. -/
theorem isAdmissibleSpinTuple_swap {b : Fin 6 → ℚ} (h : IsAdmissibleSpinTuple b) :
    IsAdmissibleSpinTuple ![b 1, b 0, b 2, b 4, b 3, b 5] :=
  ⟨isAdmissibleSpinTriple_swap h.1, isAdmissibleSpinTriple_swap h.2.2.1,
    isAdmissibleSpinTriple_swap h.2.1, isAdmissibleSpinTriple_swap h.2.2.2⟩

/-- The columns of an admissible 6-tuple can be turned. -/
theorem isAdmissibleSpinTuple_rotate {b : Fin 6 → ℚ} (h : IsAdmissibleSpinTuple b) :
    IsAdmissibleSpinTuple ![b 1, b 2, b 0, b 4, b 5, b 3] :=
  ⟨isAdmissibleSpinTriple_rotate h.1, isAdmissibleSpinTriple_rotate h.2.2.1,
    isAdmissibleSpinTriple_rotate h.2.2.2, isAdmissibleSpinTriple_rotate h.2.1⟩

/-- The first two columns of an admissible 6-tuple can be turned upside down together. -/
theorem isAdmissibleSpinTuple_turn {b : Fin 6 → ℚ} (h : IsAdmissibleSpinTuple b) :
    IsAdmissibleSpinTuple ![b 3, b 4, b 2, b 0, b 1, b 5] :=
  ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

end Checks.RacahTerms
