import Canon.Algebra.ContinuedFractions.Elementary
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Data.Rat.Floor

namespace ContinuedFractionsElementarySanity

open GenContFract Polynomial

/-- The terms of a continued fraction built from a stream are the stream's values. -/
theorem seq_get?_ofStream {α : Type*} (f : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream f).get? n = some (f n) :=
  rfl

/-- A continued fraction built from a stream does not terminate. -/
theorem not_terminates_ofStream (a : ℚ) (f : Stream' (GenContFract.Pair ℚ)) :
    ¬ (⟨a, Stream'.Seq.ofStream f⟩ : GenContFract ℚ).Terminates := by
  rintro ⟨n, hn⟩
  exact Option.some_ne_none _ hn

/-- `[1, 2, 1, 2, …]`. -/
def oneTwo : GenContFract ℚ :=
  ⟨1, Stream'.Seq.ofStream fun n ↦ ⟨1, if n % 2 = 0 then 2 else 1⟩⟩

/-- `[1, 3, 1, 2, 1, 2, …]`, periodic only after its first partial denominator. -/
def threeOneTwo : GenContFract ℚ :=
  ⟨1, Stream'.Seq.ofStream fun n ↦ ⟨1, if n = 0 then 3 else if n % 2 = 1 then 1 else 2⟩⟩

/-- `[0, 1, 2, 3, …]`. -/
def naturals : GenContFract ℚ :=
  ⟨0, Stream'.Seq.ofStream fun n ↦ ⟨1, (n : ℚ) + 1⟩⟩

/-- The bracket `[1, 2, 3]` has value `1 + 1/(2 + 1/3) = 10/7`.
See more: Stein, *Elementary Number Theory*, §5.1, unnumbered, prose.
Catalogue: nt-not-continued-fraction-bracket-notation. -/
theorem evalList_one_two_three : evalList (1 : ℚ) [2, 3] = 10 / 7 := by
  norm_num [evalList, ofList, convs', convs'Aux]

/-- `[1, 2]` is a continued fraction (entries after the head positive, numerators `1`),
and its value is `1 + 1/2 = 3/2`.
See more: Stein, *Elementary Number Theory*, §5.1, unnumbered, prose.
Catalogue: nt-def-continued-fraction. -/
theorem contFract_one_two :
    ∃ c : ContFract ℚ, (c : GenContFract ℚ) = ofList 1 [2] ∧ evalList (1 : ℚ) [2] = 3 / 2 := by
  refine ⟨⟨⟨ofList 1 [2], ?_⟩, ?_⟩, rfl, ?_⟩
  · intro n a h
    rcases n with _ | n <;> simp [GenContFract.partNums, ofList] at h
    exact h.symm
  · intro n b h
    rcases n with _ | n <;> simp [GenContFract.partDens, ofList] at h
    all_goals (subst h; norm_num)
  · norm_num [evalList, ofList, convs', convs'Aux]

/-- The one-term continued fraction `[a₀]` terminates and has value `a₀`.
See more: Stein, *Elementary Number Theory*, Definition 5.2.1.
Catalogue: nt-def-finite-continued-fraction. -/
theorem finite_singleton (a₀ : ℚ) : (ofList a₀ []).Terminates ∧ evalList a₀ [] = a₀ :=
  ⟨⟨0, rfl⟩, by simp [evalList, ofList, convs']⟩

/-- `[2, 1, 2]` is simple and `[2, 1, 5/2]` is not.
See more: Stein, *Elementary Number Theory*, Definition 5.2.2.
Original citation: Milne, Algebraic Number Theory, p. 91.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 5.2.2; de
Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, 5.4.
Catalogue: nt-def-simple-continued-fraction. -/
theorem hasIntegerTerms_test :
    (ofList (2 : ℚ) [1, 2]).HasIntegerTerms ∧ ¬ (ofList (2 : ℚ) [1, 5 / 2]).HasIntegerTerms := by
  refine ⟨⟨⟨2, by simp [ofList]⟩, fun n b h ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rcases n with _ | _ | n <;> simp [GenContFract.partDens, ofList] at h
    · exact ⟨1, by rw [← h]; norm_num⟩
    · exact ⟨2, by rw [← h]; norm_num⟩
  · obtain ⟨z, hz⟩ := h 1 (5 / 2) (by simp [GenContFract.partDens, ofList])
    have h1 : (2 : ℚ) < z := by rw [← hz]; norm_num
    have h2 : (z : ℚ) < 3 := by rw [← hz]; norm_num
    have h1' : (2 : ℤ) < z := by exact_mod_cast h1
    have h2' : z < 3 := by exact_mod_cast h2
    omega

/-- A continued fraction with a non-integer head, `[1/2, 2]`, is not simple.
See more: Stein, *Elementary Number Theory*, Definition 5.2.2.
Original citation: Milne, Algebraic Number Theory, p. 91.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 5.2.2; de
Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, 5.4.
Catalogue: nt-def-simple-continued-fraction. -/
theorem not_hasIntegerTerms_half : ¬ (ofList ((1 : ℚ) / 2) [2]).HasIntegerTerms := by
  rintro ⟨⟨z, hz⟩, -⟩
  have hz' : (1 : ℚ) / 2 = z := hz
  have h1 : (0 : ℚ) < z := by rw [← hz']; norm_num
  have h2 : (z : ℚ) < 1 := by rw [← hz']; norm_num
  have h1' : (0 : ℤ) < z := by exact_mod_cast h1
  have h2' : z < 1 := by exact_mod_cast h2
  omega

/-- The continued fraction algorithm produces a simple continued fraction, for every rational
`x` (also negative: the head `⌊x⌋` is any integer).
See more: Stein, *Elementary Number Theory*, Definition 5.2.2.
Original citation: Milne, Algebraic Number Theory, p. 91.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 5.2.2; de
Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, 5.4.
Catalogue: nt-def-simple-continued-fraction. -/
theorem hasIntegerTerms_of (x : ℚ) : (GenContFract.of x).HasIntegerTerms :=
  ⟨⟨⌊x⌋, GenContFract.of_h_eq_floor⟩, fun _ _ h ↦ GenContFract.exists_int_eq_of_partDen h⟩

/-- The partial convergents of `[2, 1, 2, 1, 1, 4, 1, 1, 6]` are
`2, 3, 8/3, 11/4, 19/7, 87/32, 106/39, 193/71`.
See more: Stein, *Elementary Number Theory*, Definition 5.2.4.
Catalogue: nt-def-convergent-of-a-continued-fraction. -/
theorem convs'_test :
    let g := ofList (2 : ℚ) [1, 2, 1, 1, 4, 1, 1, 6]
    g.convs' 0 = 2 ∧ g.convs' 1 = 3 ∧ g.convs' 2 = 8 / 3 ∧ g.convs' 3 = 11 / 4 ∧
      g.convs' 4 = 19 / 7 ∧ g.convs' 5 = 87 / 32 ∧ g.convs' 6 = 106 / 39 ∧
      g.convs' 7 = 193 / 71 := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [g, ofList, convs', convs'Aux]

/-- `[1, 2, 1, 2, …]` is periodic with period `2`.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
theorem oneTwo_period : oneTwo.IsPeriodic ∧ oneTwo.period = 2 := by
  have hp : oneTwo.IsPeriod 2 := by
    refine ⟨not_terminates_ofStream _ _, by norm_num, 0, fun n _ ↦ ?_⟩
    simp only [oneTwo, seq_get?_ofStream, Nat.add_mod_right]
  have hge : ∀ h, oneTwo.IsPeriod h → 2 ≤ h := by
    rintro h ⟨-, hpos, N, hN⟩
    by_contra hlt
    obtain rfl : h = 1 := by omega
    have key := hN N le_rfl
    simp only [oneTwo, seq_get?_ofStream, Option.some.injEq, GenContFract.Pair.mk.injEq,
      true_and] at key
    split_ifs at key <;> first | omega | norm_num at key
  refine ⟨⟨2, hp⟩, ?_⟩
  have hmem : oneTwo.IsPeriod oneTwo.period :=
    Nat.sInf_mem (s := {h | oneTwo.IsPeriod h}) ⟨2, hp⟩
  exact le_antisymm (Nat.sInf_le (s := {h | oneTwo.IsPeriod h}) hp) (hge _ hmem)

/-- A finite continued fraction, `[1, 2]`, is not periodic.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
theorem not_isPeriodic_finite : ¬ (ofList (1 : ℚ) [2]).IsPeriodic := by
  rintro ⟨_, ht, -⟩
  exact ht ⟨1, rfl⟩

/-- The pre-periodic `[1, 3, 1, 2, 1, 2, …]` is periodic: periodicity is only required for all
sufficiently large indices.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
theorem threeOneTwo_isPeriodic : threeOneTwo.IsPeriodic := by
  refine ⟨2, not_terminates_ofStream _ _, by norm_num, 1, fun n hn ↦ ?_⟩
  have h0 : n ≠ 0 := by omega
  simp [threeOneTwo, seq_get?_ofStream, h0]

/-- `[0, 1, 2, 3, …]` is infinite but not periodic.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
theorem not_isPeriodic_naturals : ¬ naturals.IsPeriodic := by
  rintro ⟨h, -, hpos, N, hN⟩
  have key := hN N le_rfl
  simp only [naturals, seq_get?_ofStream, Option.some.injEq, GenContFract.Pair.mk.injEq,
    true_and] at key
  have h0 : ((N + h : ℕ) : ℚ) = (N : ℚ) := by linarith
  have : N + h = N := by exact_mod_cast h0
  omega

/-- The initial values `x₀ = 1`, `x₁ = 3`, `y₀ = y₁ = 1`.
See more: Stein, *Elementary Number Theory*, §5.4.2, prose.
Catalogue: nt-con-integer-sequences-x-n-y-n-for-the-continued-fraction-of-e. -/
theorem expOne_initial :
    expOneNum ℚ 0 = 1 ∧ expOneNum ℚ 1 = 3 ∧ expOneDen ℚ 0 = 1 ∧ expOneDen ℚ 1 = 1 := by
  decide +kernel

/-- The recurrence `zₙ = 2(2n − 1) zₙ₋₁ + zₙ₋₂` at `n = 2, 3`: `x₂ = 19`, `y₂ = 7`, `x₃ = 193`,
`y₃ = 71`, so `x₃/y₃ = 193/71`, a convergent of `e`.
See more: Stein, *Elementary Number Theory*, §5.4.2, prose.
Catalogue: nt-con-integer-sequences-x-n-y-n-for-the-continued-fraction-of-e. -/
theorem expOne_two_three :
    expOneNum ℚ 2 = 19 ∧ expOneDen ℚ 2 = 7 ∧ expOneNum ℚ 3 = 193 ∧ expOneDen ℚ 3 = 71 := by
  decide +kernel

/-- Newton's method for `x² − 2` from `x₀ = 1` gives `3/2, 17/12, 577/408`,
approaching `√2`.
See more: Stein, *Elementary Number Theory*, §5.6, unnumbered, prose.
Catalogue: nt-def-newton-s-method. -/
theorem newtonMap_sqrt_two :
    (X ^ 2 - C 2 : ℚ[X]).newtonMap (1 : ℚ) = 3 / 2 ∧
      (X ^ 2 - C 2 : ℚ[X]).newtonMap (3 / 2 : ℚ) = 17 / 12 ∧
      (X ^ 2 - C 2 : ℚ[X]).newtonMap (17 / 12 : ℚ) = 577 / 408 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Polynomial.newtonMap_apply, Ring.inverse_eq_inv]

end ContinuedFractionsElementarySanity
