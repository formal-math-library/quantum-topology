/-
Tests of the genus two Macdonald recursion.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis
import Canon.Lemmas.DAHA.GenusTwo.TwistRelations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for genus two Macdonald polynomials
-/

noncomputable section

namespace GenusTwoDAHA

namespace MacdonaldTests

theorem isAdmissible_zero : IsAdmissible (0 : Fin 3 → ℤ) :=
  ⟨fun _ => le_rfl, fun _ => by simp, by simp⟩

theorem isAdmissible_one_one_zero : IsAdmissible ![1, 1, 0] :=
  ⟨fun k => by fin_cases k <;> simp, fun k => by fin_cases k <;> simp, by simp⟩

theorem isAdmissible_two_two_two : IsAdmissible ![2, 2, 2] :=
  ⟨fun k => by fin_cases k <;> simp, fun k => by fin_cases k <;> simp, by decide⟩

theorem not_isAdmissible_odd : ¬ IsAdmissible ![1, 1, 1] := by
  rintro ⟨-, -, h⟩
  revert h
  decide

theorem not_isAdmissible_triangle : ¬ IsAdmissible ![4, 1, 1] := by
  rintro ⟨-, h, -⟩
  simpa using h 0

theorem not_isAdmissible_negative : ¬ IsAdmissible ![-2, 0, 0] := by
  rintro ⟨h, -, -⟩
  simpa using h 0

/-- Admissibility is the usual condition `|j₁ - j₂| ≤ j₃ ≤ j₁ + j₂`. -/
theorem isAdmissible_iff (j : Fin 3 → ℤ) : IsAdmissible j ↔
    (∀ k, 0 ≤ j k) ∧ |j 0 - j 1| ≤ j 2 ∧ j 2 ≤ j 0 + j 1 ∧ Even (j 0 + j 1 + j 2) := by
  simp only [IsAdmissible, Fin.forall_fin_succ, abs_le]
  simp
  intros
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, he⟩
    exact ⟨⟨by omega, by omega⟩, by omega, he⟩
  · rintro ⟨⟨h0, h1⟩, h2, he⟩
    exact ⟨⟨by omega, by omega, by omega⟩, he⟩

variable {K : Type*} [Field K]

/-- The bracket at `(1, 0)` is one. -/
theorem bracket_two_zero (u w : Kˣ) (h : (u : K) ^ (2 : ℤ) - (u : K) ^ (-2 : ℤ) ≠ 0) :
    bracket u w 2 0 = 1 := by
  simpa [bracket] using h

/-- The coefficient is symmetric in the two entries that it changes, with their signs. -/
theorem pieriCoefficient_comm (u w : Kˣ) (a b j₁ j₂ j₃ : ℤ) :
    pieriCoefficient u w a b j₁ j₂ j₃ = pieriCoefficient u w b a j₂ j₁ j₃ := by
  simp only [pieriCoefficient, add_comm b a, add_comm (b * j₂) (a * j₁), mul_comm b a]
  ring

/-- A value at `q = 16`, `t = 81`. -/
theorem pieriCoefficient_value :
    pieriCoefficient (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
      1 (-1) 1 1 2 = 2214 / 20995 := by
  norm_num [pieriCoefficient, bracket, zpow_neg]

/-- At `(0, 0, 0)` the coefficient is `1 / (t^{1/2} + t^{-1/2})`. -/
theorem pieriCoefficient_zero_value :
    pieriCoefficient (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
      1 1 0 0 0 = 1 / (3 ^ 2 + 1 / 3 ^ 2) := by
  norm_num [pieriCoefficient, bracket, zpow_neg]

/-- At `q = t` the leading coefficient is the ratio of quantum integers of the theory of
Reshetikhin and Turaev: `[(S + 4)/2] [(j₁ + j₂ - j₃ + 2)/2] / ([j₁ + 2] [j₂ + 2])`. -/
theorem pieriCoefficient_self (u : Kˣ) (j₁ j₂ j₃ : ℤ)
    (h₁ : bracket u u (2 * j₁ + 2) 0 ≠ 0) (h₂ : bracket u u (2 * j₂ + 2) 0 ≠ 0) :
    pieriCoefficient u u 1 1 j₁ j₂ j₃ =
      bracket u u (j₁ + j₂ + j₃ + 4) 0 * bracket u u (j₁ + j₂ - j₃ + 2) 0 /
        (bracket u u (2 * j₁ + 4) 0 * bracket u u (2 * j₂ + 4) 0) := by
  have hb : ∀ N M : ℤ, bracket u u N M = bracket u u (N + M) 0 := fun N M => by
    simp only [bracket, neg_zero, zpow_zero, mul_one, neg_add, zpow_add₀ u.ne_zero]
  rw [pieriCoefficient]
  simp only [hb _ (1 + 1 + 2), hb _ (1 + 1), hb _ 4, hb _ (1 + 3)]
  ring_nf at h₁ h₂ ⊢
  field_simp

/-- The coefficient vanishes where `(j₁ + a, j₂ + b, j₃)` leaves the admissible triples, for
opposite signs. -/
theorem pieriCoefficient_eq_zero_of_opposite (u w : Kˣ) {a j₁ j₂ j₃ : ℤ}
    (h : a * j₁ + -a * j₂ = j₃) : pieriCoefficient u w a (-a) j₁ j₂ j₃ = 0 := by
  simp [pieriCoefficient, bracket, ← h]

/-- The coefficient vanishes where `(j₁ - 1, j₂ - 1, j₃)` leaves the admissible triples. -/
theorem pieriCoefficient_eq_zero_of_neg (u w : Kˣ) {j₁ j₂ j₃ : ℤ} (h : j₁ + j₂ = j₃) :
    pieriCoefficient u w (-1) (-1) j₁ j₂ j₃ = 0 := by
  have h1 : -1 * j₁ + -1 * j₂ + j₃ = 0 := by omega
  rw [pieriCoefficient, h1]
  simp [bracket]

variable {u w : Kˣ} {Ψ : (Fin 3 → ℤ) → RatFun K}

/-- The first Pieri rule: `x₁₂ + x₁₂⁻¹` is a multiple of the polynomial of `(1, 1, 0)`. -/
theorem pieri_one_one_zero (h : IsMacdonaldFamily u w Ψ) :
    (X 2 + (X 2)⁻¹ : RatFun K) = pieriCoefficient u w 1 1 0 0 0 • Ψ ![1, 1, 0] := by
  have h' := h.2.2.1 0 isAdmissible_zero 2
  unfold pieriRightSide at h'
  rw [h.2.1, mul_one] at h'
  have hz : ∀ a b : ℤ, a < 0 ∨ b < 0 →
      Ψ (0 + Pi.single (2 + 1 : Fin 3) a + Pi.single (2 + 2) b) = 0 := fun a b hab =>
    h.1 _ fun ⟨h1, _, _⟩ => by
      have := h1 0; have := h1 1
      simp at *
      omega
  rw [h', Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton, Finset.sum_insert (by simp), Finset.sum_singleton,
    hz 1 (-1) (by omega), hz (-1) 1 (by omega), hz (-1) (-1) (by omega)]
  simp only [smul_zero, add_zero, Pi.zero_apply]
  congr 1
  congr 1
  funext k
  fin_cases k <;> simp

/-- The rule leaving out the third entry, at `(2, 1, 1)`, on the family supported at `(3, 2, 1)`:
the first entry is the first argument of the coefficient, the third entry its last. -/
theorem pieriRightSide_single (u w : Kˣ) :
    pieriRightSide u w (Pi.single ![3, 2, 1] (1 : RatFun K)) ![2, 1, 1] 2 =
      pieriCoefficient u w 1 1 2 1 1 • (1 : RatFun K) := by
  simp [pieriRightSide, Pi.single_apply, funext_iff, Fin.forall_fin_succ, Matrix.vecHead,
    Matrix.vecTail]

/-- The constant family one does not satisfy the recursion. -/
theorem not_isMacdonaldFamily_one : ¬ IsMacdonaldFamily u w fun _ => (1 : RatFun K) :=
  fun h => one_ne_zero (h.1 _ not_isAdmissible_odd)

/-- The family supported at the zero triple does not satisfy the recursion. -/
theorem not_isMacdonaldFamily_single :
    ¬ IsMacdonaldFamily u w (Pi.single 0 (1 : RatFun K)) := by
  intro h
  have h2 := pieri_one_one_zero h
  have hne : (![1, 1, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [Pi.single_eq_of_ne hne, smul_zero] at h2
  have hx := X_ne_zero (K := K) 2
  field_simp at h2
  have h3 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using h2)
  simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3

/-- A triple is admissible if and only if it is `(x + d, y + d, x + y)` with `x, y, d ≥ 0`. -/
theorem isAdmissible_iff_exists_excess (j : Fin 3 → ℤ) :
    IsAdmissible j ↔ ∃ x y d : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ d ∧
      j 0 = x + d ∧ j 1 = y + d ∧ j 2 = x + y := by
  refine ⟨fun hj => ?_, fun ⟨x, y, d, hx, hy, hd, h₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨a, b, c, ha, hb, hc, h₀, h₁, h₂⟩ := exists_excess hj
    exact ⟨b, a, c, hb, ha, hc, h₀, h₁, by omega⟩
  · exact (isAdmissible_iff j).2 ⟨fun k => by fin_cases k <;> simp <;> omega,
      abs_le.2 ⟨by omega, by omega⟩, by omega, x + y + d, by omega⟩

variable [CharZero K]

omit [CharZero K] in
/-- For generic parameters the coefficient vanishes exactly where the new triple is not
admissible. -/
theorem pieriCoefficient_ne_zero_iff (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {j : Fin 3 → ℤ} (hj : IsAdmissible j)
    {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    pieriCoefficient u w a b (j 0) (j 1) (j 2) ≠ 0 ↔
      IsAdmissible ![j 0 + a, j 1 + b, j 2] := by
  obtain ⟨x, y, z, hx, hy, hz, e₀, e₁, e₂⟩ := exists_excess hj
  obtain ⟨R, S, S', L⟩ := pieriCoefficient_rescale hg h₂ hx hy hz
  have F := fun m n : ℤ => mul_ne_zero (labelFactor_ne_zero hg m) (labelFactor_ne_zero hg n)
  have iff_of : ∀ (C c : K) (m n m' n' : ℤ), C * (labelFactor u w m * labelFactor u w n) =
      c * (labelFactor u w m' * labelFactor u w n') → (C ≠ 0 ↔ c ≠ 0) :=
    fun C c m n m' n' e => ⟨fun hC hc => mul_ne_zero hC (F m n) (by rw [e, hc, zero_mul]),
      fun hc hC => mul_ne_zero hc (F m' n') (by rw [← e, hC, zero_mul])⟩
  have d := hg.pieriDen_ne_zero (a := x) (b := y) (c := z) (by omega) (by omega)
  have d' := hg.pieriDen_ne_zero (a := y) (b := x) (c := z) (by omega) (by omega)
  have p1 := fun n : ℤ => hg.bracket_one_ne_zero (n := n)
  have p0 : ∀ n : ℤ, 0 ≤ n → (qtBracket ((u : K) ^ 2) ((w : K) ^ 2) n 0 ≠ 0 ↔ 0 < n) := by
    intro n hn
    refine ⟨fun h => hn.lt_of_ne ?_, fun h => hg.bracket_ne_zero n 0 hn le_rfl (by omega)⟩
    rintro rfl
    exact h (qtBracket_zero_zero _ _)
  rw [e₀, e₁, e₂, isAdmissible_iff_exists_excess]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [iff_of _ _ _ _ _ _ R]
    exact iff_of_true (hg.raiseCoeff_ne_zero hx hy hz)
      ⟨y, x, z + 1, hy, hx, by omega, by simp; omega, by simp; omega, by simp; omega⟩
  · rw [iff_of _ _ _ _ _ _ S', shiftCoeff]
    simp only [div_ne_zero_iff, mul_ne_zero_iff, d', p1 y hy, p0 x hx, ne_eq, not_false_iff,
      true_and, and_true]
    refine ⟨fun h => ⟨y + 1, x - 1, z, by omega, by omega, hz, by simp; omega, by simp; omega,
      by simp; omega⟩, ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, f₀, f₁, f₂⟩
    simp at f₀ f₁ f₂
    omega
  · rw [iff_of _ _ _ _ _ _ S, shiftCoeff]
    simp only [div_ne_zero_iff, mul_ne_zero_iff, d, p1 x hx, p0 y hy, ne_eq, not_false_iff,
      true_and, and_true]
    refine ⟨fun h => ⟨y - 1, x + 1, z, by omega, by omega, hz, by simp; omega, by simp; omega,
      by simp; omega⟩, ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, f₀, f₁, f₂⟩
    simp at f₀ f₁ f₂
    omega
  · rw [iff_of _ _ _ _ _ _ L, lowerCoeff]
    simp only [div_ne_zero_iff, mul_ne_zero_iff, d, p1 (x + y + z) (by omega), p0 z hz, ne_eq,
      not_false_iff, and_true]
    refine ⟨fun h => ⟨y, x, z - 1, hy, hx, by omega, by simp; omega, by simp; omega,
      by simp; omega⟩, ?_⟩
    rintro ⟨a, b, c, ha, hb, hc, f₀, f₁, f₂⟩
    simp at f₀ f₁ f₂
    omega

/-- The recursion determines the family when the parameters are generic. -/
theorem eq_of_isMacdonaldFamily (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {Ψ' : (Fin 3 → ℤ) → RatFun K}
    (h : IsMacdonaldFamily u w Ψ) (h' : IsMacdonaldFamily u w Ψ') : Ψ = Ψ' := by
  suffices key : ∀ (n : ℕ) (j : Fin 3 → ℤ), j 0 + j 1 + j 2 ≤ n → Ψ j = Ψ' j from
    funext fun j => key (j 0 + j 1 + j 2).toNat j (Int.self_le_toNat _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn
    by_cases hj : IsAdmissible j
    swap
    · rw [h.1 j hj, h'.1 j hj]
    obtain ⟨hnn, htri, m, hm⟩ := hj
    by_cases h0 : j = 0
    · rw [h0, h.2.1, h'.2.1]
    obtain ⟨k, hk⟩ : ∃ k, j k < j (k + 1) + j (k + 2) := by
      by_contra! hle
      refine h0 (funext fun i => ?_)
      have := hnn 0; have := hnn 1; have := hnn 2
      have e0 : j 1 + j 2 ≤ j 0 := hle 0
      have e1 : j 2 + j 0 ≤ j 1 := hle 1
      have e2 : j 0 + j 1 ≤ j 2 := hle 2
      fin_cases i <;> simp <;> omega
    set i : Fin 3 → ℤ := j - Pi.single (k + 1) 1 - Pi.single (k + 2) 1 with hi
    have hi' : IsAdmissible i ∧ IsAdmissible ![i (k + 1), i (k + 2), i k] ∧
        IsAdmissible ![i (k + 1) + 1, i (k + 2) + 1, i k] := by
      simp only [isAdmissible_iff, hi, abs_le, Fin.forall_fin_succ]
      have := hnn 0; have := hnn 1; have := hnn 2
      have t0 : j 0 ≤ j 1 + j 2 := htri 0
      have t1 : j 1 ≤ j 2 + j 0 := htri 1
      have t2 : j 2 ≤ j 0 + j 1 := htri 2
      fin_cases k <;> simp [show ∀ a : ℤ, Even a ↔ a % 2 = 0 from fun a => Int.even_iff] at * <;>
        omega
    obtain ⟨hia, hib, hic⟩ := hi'
    have hc : pieriCoefficient u w 1 1 (i (k + 1)) (i (k + 2)) (i k) ≠ 0 :=
      (pieriCoefficient_ne_zero_iff hg h₂ hib (.inl rfl) (.inl rfl)).2 hic
    have ej : i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1 = j := by rw [hi]; abel
    have low : ∀ a b : ℤ, a + b ≤ 0 →
        Ψ (i + Pi.single (k + 1) a + Pi.single (k + 2) b) =
          Ψ' (i + Pi.single (k + 1) a + Pi.single (k + 2) b) := by
      intro a b hab
      have hn1 : 1 ≤ n := by
        have := hnn 0; have := hnn 1; have := hnn 2
        fin_cases k <;> simp at hk <;> omega
      refine ih (n - 1) (by omega) _ ?_
      rw [hi]
      fin_cases k <;> simp <;> omega
    have e := (h.2.2.1 i hia k)
    have e' := (h'.2.2.1 i hia k)
    rw [ih (n - 1) (by have := hnn 0; have := hnn 1; have := hnn 2; fin_cases k <;>
      simp at hk <;> omega) i (by rw [hi]; fin_cases k <;> simp <;> omega), e'] at e
    simp only [pieriRightSide, Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by simp),
      Finset.sum_singleton, low 1 (-1) le_rfl, low (-1) 1 le_rfl, low (-1) (-1) (by omega),
      ej] at e
    exact (smul_right_injective _ hc (add_right_cancel (add_right_cancel e))).symm

omit [CharZero K] in
/-- For `j₃ = 0` the leading coefficient is `t^{1/2} (1 - q^l t) / (1 - q^l t^2)`, as for the
Macdonald polynomials of one variable. -/
theorem pieriCoefficient_genusOne (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (l : ℕ) :
    pieriCoefficient u w 1 1 l l 0 =
      (w : K) ^ 2 * (1 - ((u : K) ^ 4) ^ l * (w : K) ^ 4) /
        (1 - ((u : K) ^ 4) ^ l * ((w : K) ^ 4) ^ 2) := by
  have R := (pieriCoefficient_rescale hg h₂ (x := 0) (y := 0) (z := l) le_rfl le_rfl
    (by omega)).1
  simp only [zero_add, raiseCoeff, pieriDen, labelFactor_succ u w (Int.natCast_nonneg l)] at R
  have hl := labelFactor_ne_zero hg (l : ℤ)
  have b1 := hg.bracket_one_ne_zero (Int.natCast_nonneg l)
  have b2 := hg.bracket_ne_zero l 2 (by omega) (by omega) (by omega)
  have hC : pieriCoefficient u w 1 1 l l 0 = qtBracket ((u : K) ^ 2) ((w : K) ^ 2) l 1 /
      qtBracket ((u : K) ^ 2) ((w : K) ^ 2) l 2 := by
    field_simp at R ⊢
    linear_combination R
  have den : ((u : K) ^ 4) ^ l * ((w : K) ^ 4) ^ 2 ≠ 1 := fun e => b2 (by
    have := u.ne_zero
    have := w.ne_zero
    rw [qtBracket, zpow_natCast, zpow_two]
    field_simp
    linear_combination e)
  rw [hC, qtBracket, qtBracket, zpow_natCast, zpow_one, zpow_two]
  rw [show ((u : K) ^ 4) ^ l = (((u : K) ^ 2) ^ l) ^ 2 by ring] at den ⊢
  have hv : ((u : K) ^ 2) ^ l ≠ 0 := pow_ne_zero _ (pow_ne_zero _ u.ne_zero)
  have := w.ne_zero
  generalize ((u : K) ^ 2) ^ l = v at *
  have hd : (1 : K) - v ^ 2 * ((w : K) ^ 4) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm den)
  field_simp
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- For generic parameters a family exists whose members are a basis of the symmetric polynomials
and are eigenfunctions of the operators of the `A` loops. -/
theorem exists_isMacdonaldFamily_basis (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) :
    ∃ Φ : (Fin 3 → ℤ) → symmetricPolynomials K,
      IsMacdonaldFamily u w (fun j => (Φ j : RatFun K)) ∧
      LinearIndependent K (fun j : {j // IsAdmissible j} => Φ j) ∧
      Submodule.span K (Set.range Φ) = ⊤ ∧
      ∀ j, IsAdmissible j → ∀ k : Fin 3, knotOperator u w (.A k) (Φ j) =
        ((u : K) ^ (2 * j k) * (w : K) ^ (2 : ℤ) + (u : K) ^ (-(2 * j k)) * (w : K) ^ (-2 : ℤ)) •
          (Φ j : RatFun K) :=
  ⟨_, isMacdonaldFamily_macdonaldElement hg h₂, linearIndependent_macdonaldElement hg,
    span_macdonaldElement hg, fun _ hj k => knotOperator_A_macdonaldElement hg hj k⟩

/-- A family exists at `q = 16`, `t = 81`. -/
theorem exists_isMacdonaldFamily_two_three :
    ∃ Φ, IsMacdonaldFamily (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
      Φ := by
  refine ⟨_, isMacdonaldFamily_macdonaldElement isGeneric_two_three ?_⟩
  norm_num [qtBracket, zpow_neg]

/-- The general first step of the recursion: `x_{ij} + x_{ij}⁻¹` is a multiple of the polynomial
of the triple with ones at `i` and `j`, for each of the three pairs. -/
theorem pieri_zero_each (h : IsMacdonaldFamily u w Ψ) (k : Fin 3) :
    (X k + (X k)⁻¹ : RatFun K) =
      pieriCoefficient u w 1 1 0 0 0 • Ψ (Pi.single (k + 1) 1 + Pi.single (k + 2) 1) := by
  have h' := h.2.2.1 0 isAdmissible_zero k
  unfold pieriRightSide at h'
  have hz : ∀ a b : ℤ, a < 0 ∨ b < 0 →
      Ψ (0 + Pi.single (k + 1) a + Pi.single (k + 2) b) = 0 := fun a b hab =>
    h.1 _ fun ⟨h1, _, _⟩ => by
      have := h1 (k + 1); have := h1 (k + 2)
      fin_cases k <;> simp at * <;> omega
  rw [h.2.1, mul_one, Finset.sum_insert (by simp), Finset.sum_singleton,
    Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton, hz 1 (-1) (by omega), hz (-1) 1 (by omega),
    hz (-1) (-1) (by omega)] at h'
  simpa using h'

/-- The permutation of the three variables along a permutation of their indices. -/
def permVariables (σ : Equiv.Perm (Fin 3)) : RatFun K ≃ₐ[K] RatFun K :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ)

omit [CharZero K] in
/-- The permutation sends a variable to the variable of the permuted index. -/
theorem permVariables_X (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    permVariables σ (X k : RatFun K) = X (σ k) := by
  rw [permVariables, X, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [X]

/-- **The symmetry of the source.** Permuting the three labels and, correspondingly, the three
variables leaves a family of genus two Macdonald polynomials unchanged; the variable of index `k`
is the one of the pair without `k + 1`, so its index is permuted like the labels. -/
theorem permVariables_apply (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (h : IsMacdonaldFamily u w Ψ)
    (σ : Equiv.Perm (Fin 3)) (j : Fin 3 → ℤ) :
    permVariables σ (Ψ (j ∘ σ)) = Ψ j := by
  have pair : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 3),
      (τ (k + 1) = τ k + 1 ∧ τ (k + 2) = τ k + 2) ∨
        (τ (k + 1) = τ k + 2 ∧ τ (k + 2) = τ k + 1) := fun τ k =>
    (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1)) _ _ _
      (τ.injective.ne ((by decide : ∀ k : Fin 3, k ≠ k + 1) k))
      (τ.injective.ne ((by decide : ∀ k : Fin 3, k ≠ k + 2) k))
      (τ.injective.ne ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k))
  have adm : ∀ (τ : Equiv.Perm (Fin 3)) (i : Fin 3 → ℤ), IsAdmissible i →
      IsAdmissible (i ∘ τ) := fun τ i ⟨h0, h1, h2⟩ => by
    refine ⟨fun k => h0 _, fun k => ?_, ?_⟩
    · have := h1 (τ k)
      rcases pair τ k with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [Function.comp_apply, e1, e2] <;>
        omega
    · have := Equiv.sum_comp τ i
      simp only [Fin.sum_univ_three] at this
      simpa [Function.comp_apply, this] using h2
  refine congrFun (eq_of_isMacdonaldFamily hg h₂ (Ψ := fun i => permVariables σ (Ψ (i ∘ σ)))
    ⟨fun i hi => ?_, ?_, fun i hi k => ?_, fun i => ?_⟩ h) j
  · have : ¬ IsAdmissible (i ∘ σ) := fun hc => hi (by
      simpa [Function.comp_assoc] using adm σ.symm _ hc)
    simp [h.1 _ this]
  · simp [show (0 : Fin 3 → ℤ) ∘ σ = 0 from rfl, h.2.1]
  · obtain ⟨m, rfl⟩ := σ.surjective k
    have hr := congrArg (permVariables (K := K) σ) (h.2.2.1 _ (adm σ i hi) m)
    simp only [map_mul, map_add, map_inv₀, permVariables_X, pieriRightSide, map_sum,
      map_smul] at hr
    refine hr.trans ?_
    have hs : ∀ (n : Fin 3) (a : ℤ), (Pi.single (σ n) a : Fin 3 → ℤ) ∘ σ = Pi.single n a :=
      fun n a => funext fun x => by simp [Pi.single_apply]
    have hadd : ∀ f g : Fin 3 → ℤ, (f + g) ∘ σ = f ∘ σ + g ∘ σ := fun f g => rfl
    unfold pieriRightSide
    rcases pair σ m with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [← e1, ← e2, hadd, hs, Function.comp_apply]
    · rw [Finset.sum_comm]
      simp only [← e1, ← e2, hadd, hs, Function.comp_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [pieriCoefficient_comm u w b a, add_right_comm]
  · obtain ⟨p, hp⟩ := h.2.2.2 (i ∘ σ)
    suffices hs : ∀ p, ((permVariables (K := K) σ).toAlgHom.comp
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom)) p ∈
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).range by
      have := hs p
      simp only [AlgHom.comp_apply, hp] at this
      exact this
    intro q
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add x y hx hy => simp only [map_add]; exact add_mem hx hy
    | single e c =>
      refine ⟨AddMonoidAlgebra.single (e ∘ σ.symm) c, ?_⟩
      have key : (∏ k, X k ^ e (σ.symm k) : RatFun K) =
          permVariables σ (∏ k, X k ^ e k : RatFun K) := by
        rw [map_prod, ← Equiv.prod_comp σ fun k => (X k : RatFun K) ^ e (σ.symm k)]
        simp [map_zpow₀, permVariables_X]
      simp [AddMonoidAlgebra.lift_single, monomialHom, key]

/-- The exponents allowed at the triple `j` by the expansion of the source around its leading
term. -/
def InCone (j e : Fin 3 → ℤ) : Prop :=
  (∀ k, e (k + 1) + e (k + 2) ≤ j k ∧ (2 : ℤ) ∣ j k - (e (k + 1) + e (k + 2))) ∧
    -(j 0 + j 1 + j 2) ≤ 2 * (e 0 + e 1 + e 2)

/-- The exponents `(d₁, d₂, d₃)` of the leading term at `j`. -/
def leadingExponent (j : Fin 3 → ℤ) : Fin 3 → ℤ := fun k => (j (k + 1) + j (k + 2) - j k) / 2

/-- One step up in a rule moves the cone of exponents into the new one. -/
theorem inCone_step {i v : Fin 3 → ℤ} (k : Fin 3) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : InCone i (v + Pi.single k s)) :
    InCone (i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1) v := by
  obtain ⟨hc, hsum⟩ := h
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  clear hc
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases k <;> fin_cases l <;> simp at * <;> omega
  · fin_cases k <;> simp at * <;> omega

/-- The cones of the three lower neighbours lie in the new one. -/
theorem inCone_down {i v : Fin 3 → ℤ} (k : Fin 3) {a b : ℤ}
    (hab : a = 1 ∧ b = -1 ∨ a = -1 ∧ b = 1 ∨ a = -1 ∧ b = -1)
    (h : InCone (i + Pi.single (k + 1) a + Pi.single (k + 2) b) v) :
    InCone (i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1) v := by
  obtain ⟨hc, hsum⟩ := h
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  clear hc
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases k <;> fin_cases l <;> simp at * <;> omega
  · fin_cases k <;> simp at * <;> omega

/-- The leading exponent of the new triple is one step above that of the old one. -/
theorem leadingExponent_step (i : Fin 3 → ℤ) (k : Fin 3) :
    leadingExponent (i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1) - Pi.single k 1 =
      leadingExponent i := by
  funext l
  fin_cases k <;> fin_cases l <;> simp [leadingExponent] <;> omega

/-- The leading exponent of the new triple is outside the cones of the lower terms. -/
theorem leadingExponent_not_inCone (i : Fin 3 → ℤ) (k : Fin 3) :
    ¬ InCone i (leadingExponent (i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1) + Pi.single k 1) ∧
      ∀ a b : ℤ, (a = 1 ∧ b = -1 ∨ a = -1 ∧ b = 1 ∨ a = -1 ∧ b = -1) →
        ¬ InCone (i + Pi.single (k + 1) a + Pi.single (k + 2) b)
          (leadingExponent (i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1)) := by
  refine ⟨fun h => ?_, fun a b hab h => ?_⟩
  · obtain ⟨hc, -⟩ := h
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    clear hc
    fin_cases k <;> simp [leadingExponent] at * <;> omega
  · obtain ⟨hc, -⟩ := h
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    clear hc
    fin_cases k <;> simp [leadingExponent] at * <;> omega

omit [CharZero K] in
/-- Multiplying a Laurent polynomial by `x + x⁻¹` adds the coefficients at the two neighbouring
exponents. -/
theorem coeff_symVar_mul (k : Fin 3) (p : AddMonoidAlgebra K (Fin 3 → ℤ)) (e : Fin 3 → ℤ) :
    ((AddMonoidAlgebra.single (Pi.single k 1) 1 + AddMonoidAlgebra.single (Pi.single k (-1)) 1) *
        p).coeff e = p.coeff (e - Pi.single k 1) + p.coeff (e + Pi.single k 1) := by
  have e1 : ∀ v : Fin 3 → ℤ, (AddMonoidAlgebra.single v (1 : K) * p).coeff e = p.coeff (e - v) :=
    fun v => by rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  simp [add_mul, e1, Pi.single_neg]

/-- **The leading term.** The polynomial of an admissible triple `j` is
`x₂₃^{d₁} x₁₃^{d₂} x₁₂^{d₃}` times a combination of products of `(x₂₃ / (x₁₂ x₁₃))^{n₁}` and its
two companions with `n₁ + n₂ + n₃ ≤ j₁ + j₂ + j₃`, the coefficient of `n = 0` being non-zero. -/
theorem exists_leadingTerm (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (h : IsMacdonaldFamily u w Ψ)
    {j : Fin 3 → ℤ} (hj : IsAdmissible j) :
    ∃ p : AddMonoidAlgebra K (Fin 3 → ℤ),
      AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom p = Ψ j ∧
      p.coeff (leadingExponent j) ≠ 0 ∧
      ∀ e, p.coeff e ≠ 0 → ∃ n : Fin 3 → ℕ, ((n 0 + n 1 + n 2 : ℕ) : ℤ) ≤ j 0 + j 1 + j 2 ∧
        ∀ k, e k = leadingExponent j k + n k - n (k + 1) - n (k + 2) := by
  suffices key : ∀ (n : ℕ) (j : Fin 3 → ℤ), j 0 + j 1 + j 2 ≤ n →
      ∃ p : AddMonoidAlgebra K (Fin 3 → ℤ),
        AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom p = Ψ j ∧
        (IsAdmissible j → p.coeff (leadingExponent j) ≠ 0) ∧
        ∀ e, p.coeff e ≠ 0 → InCone j e by
    obtain ⟨p, hp, htop, hcone⟩ := key (j 0 + j 1 + j 2).toNat j (Int.self_le_toNat _)
    refine ⟨p, hp, htop hj, fun e he => ?_⟩
    obtain ⟨hc, hs⟩ := hcone e he
    refine ⟨fun k => ((j k - (e (k + 1) + e (k + 2))) / 2).toNat, ?_, fun k => ?_⟩
    · have := hc 0; have := hc 1; have := hc 2
      simp at *
      omega
    · have := hc 0; have := hc 1; have := hc 2
      obtain ⟨-, -, m, hm⟩ := hj
      fin_cases k <;> simp [leadingExponent] at * <;> omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn
    by_cases hj : IsAdmissible j
    swap
    · exact ⟨0, by simp [h.1 j hj], fun hj' => absurd hj' hj, fun e he => absurd (by simp) he⟩
    obtain ⟨hnn, htri, m, hm⟩ := hj
    by_cases h0 : j = 0
    · subst h0
      refine ⟨1, by simp [h.2.1], fun _ => ?_, fun e he => ?_⟩
      · have : leadingExponent (0 : Fin 3 → ℤ) = 0 := funext fun k => by simp [leadingExponent]
        simp [this, AddMonoidAlgebra.one_def]
      · obtain rfl : e = 0 := by
          by_contra hne
          exact he (by simp [AddMonoidAlgebra.one_def, Ne.symm hne])
        exact ⟨fun k => by simp, by simp⟩
    obtain ⟨k, hk⟩ : ∃ k, j k < j (k + 1) + j (k + 2) := by
      by_contra! hle
      refine h0 (funext fun i => ?_)
      have := hnn 0; have := hnn 1; have := hnn 2
      have e0 : j 1 + j 2 ≤ j 0 := hle 0
      have e1 : j 2 + j 0 ≤ j 1 := hle 1
      have e2 : j 0 + j 1 ≤ j 2 := hle 2
      fin_cases i <;> simp <;> omega
    have := hnn 0; have := hnn 1; have := hnn 2
    have t0 : j 0 ≤ j 1 + j 2 := htri 0
    have t1 : j 1 ≤ j 2 + j 0 := htri 1
    have t2 : j 2 ≤ j 0 + j 1 := htri 2
    set i : Fin 3 → ℤ := j - Pi.single (k + 1) 1 - Pi.single (k + 2) 1 with hi
    have hi' : IsAdmissible i ∧ IsAdmissible ![i (k + 1), i (k + 2), i k] ∧
        IsAdmissible ![i (k + 1) + 1, i (k + 2) + 1, i k] := by
      simp only [isAdmissible_iff, hi, abs_le, Fin.forall_fin_succ]
      fin_cases k <;> simp [show ∀ a : ℤ, Even a ↔ a % 2 = 0 from fun a => Int.even_iff] at * <;>
        omega
    obtain ⟨hia, hib, hic⟩ := hi'
    have hc : pieriCoefficient u w 1 1 (i (k + 1)) (i (k + 2)) (i k) ≠ 0 :=
      (pieriCoefficient_ne_zero_iff hg h₂ hib (.inl rfl) (.inl rfl)).2 hic
    have ej : i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1 = j := by rw [hi]; abel
    have hn1 : 1 ≤ n := by fin_cases k <;> simp at hk <;> omega
    obtain ⟨p, hp, htop, hpc⟩ :=
      ih (n - 1) (by omega) i (by rw [hi]; fin_cases k <;> simp <;> omega)
    have low : ∀ a b : ℤ, a + b ≤ 0 → _ := fun a b hab =>
      ih (n - 1) (by omega) (i + Pi.single (k + 1) a + Pi.single (k + 2) b)
        (by rw [hi]; fin_cases k <;> simp <;> omega)
    obtain ⟨q₁, hq₁, -, hc₁⟩ := low 1 (-1) le_rfl
    obtain ⟨q₂, hq₂, -, hc₂⟩ := low (-1) 1 le_rfl
    obtain ⟨q₃, hq₃, -, hc₃⟩ := low (-1) (-1) (by omega)
    have e := h.2.2.1 i hia k
    simp only [pieriRightSide, Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by simp),
      Finset.sum_singleton, ej, ← hp, ← hq₁, ← hq₂, ← hq₃] at e
    set c := pieriCoefficient u w 1 1 (i (k + 1)) (i (k + 2)) (i k)
    set c₁ := pieriCoefficient u w 1 (-1) (i (k + 1)) (i (k + 2)) (i k)
    set c₂ := pieriCoefficient u w (-1) 1 (i (k + 1)) (i (k + 2)) (i k)
    set c₃ := pieriCoefficient u w (-1) (-1) (i (k + 1)) (i (k + 2)) (i k)
    set P := (AddMonoidAlgebra.single (Pi.single k 1) (1 : K) +
      AddMonoidAlgebra.single (Pi.single k (-1)) 1) * p with hP
    refine ⟨c⁻¹ • (P - c₁ • q₁ - c₂ • q₂ - c₃ • q₃), ?_, fun _ => ?_, fun v hv => ?_⟩
    · have hPl : AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom P =
          (X k + (X k)⁻¹) * AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom p := by
        simp [hP, monomialHom, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
      rw [map_smul, inv_smul_eq_iff₀ hc]
      simp only [map_sub, map_smul, hPl, e]
      module
    · have hz : ∀ (f : Fin 3 → ℤ) (q : AddMonoidAlgebra K (Fin 3 → ℤ)) (v : Fin 3 → ℤ),
          (∀ e, q.coeff e ≠ 0 → InCone f e) → ¬ InCone f v → q.coeff v = 0 :=
        fun f q v hq hv => by_contra fun hne => hv (hq v hne)
      have z0 : p.coeff (leadingExponent j + Pi.single k 1) = 0 := hz i p _ hpc
        (ej ▸ (leadingExponent_not_inCone i k).1)
      have z : ∀ (a b : ℤ), (a = 1 ∧ b = -1 ∨ a = -1 ∧ b = 1 ∨ a = -1 ∧ b = -1) →
          ∀ q : AddMonoidAlgebra K (Fin 3 → ℤ), (∀ e, q.coeff e ≠ 0 →
            InCone (i + Pi.single (k + 1) a + Pi.single (k + 2) b) e) →
          q.coeff (leadingExponent j) = 0 := fun a b hab q hq =>
        hz _ q _ hq (ej ▸ (leadingExponent_not_inCone i k).2 a b hab)
      have etop : leadingExponent j - Pi.single k 1 = leadingExponent i :=
        ej ▸ leadingExponent_step i k
      simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
        Finsupp.sub_apply, hP, coeff_symVar_mul, z0, etop, z 1 (-1) (.inl ⟨rfl, rfl⟩) q₁ hc₁,
        z (-1) 1 (.inr (.inl ⟨rfl, rfl⟩)) q₂ hc₂, z (-1) (-1) (.inr (.inr ⟨rfl, rfl⟩)) q₃ hc₃,
        smul_eq_mul, mul_zero, sub_zero, add_zero]
      exact mul_ne_zero (inv_ne_zero hc) (htop hia)
    · by_contra hv'
      refine hv ?_
      have hz : ∀ (f : Fin 3 → ℤ) (q : AddMonoidAlgebra K (Fin 3 → ℤ)) (x : Fin 3 → ℤ),
          (∀ e, q.coeff e ≠ 0 → InCone f e) → (InCone f x → InCone j v) → q.coeff x = 0 :=
        fun f q x hq himp => by_contra fun hne => hv' (himp (hq x hne))
      have step : ∀ s : ℤ, (s = 1 ∨ s = -1) → InCone i (v + Pi.single k s) → InCone j v :=
        fun s hs hc => ej ▸ inCone_step k hs hc
      have down : ∀ a b : ℤ, (a = 1 ∧ b = -1 ∨ a = -1 ∧ b = 1 ∨ a = -1 ∧ b = -1) →
          InCone (i + Pi.single (k + 1) a + Pi.single (k + 2) b) v → InCone j v :=
        fun a b hab hc => ej ▸ inCone_down k hab hc
      simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
        Finsupp.sub_apply, hP, coeff_symVar_mul,
        hz i p (v - Pi.single k 1) hpc (by
          simpa [sub_eq_add_neg, Pi.single_neg] using step (-1) (.inr rfl)),
        hz i p (v + Pi.single k 1) hpc (step 1 (.inl rfl)),
        hz _ q₁ v hc₁ (down 1 (-1) (.inl ⟨rfl, rfl⟩)),
        hz _ q₂ v hc₂ (down (-1) 1 (.inr (.inl ⟨rfl, rfl⟩))),
        hz _ q₃ v hc₃ (down (-1) (-1) (.inr (.inr ⟨rfl, rfl⟩))), smul_eq_mul, mul_zero, sub_zero,
        add_zero]

/-- **Reduction to one variable.** After multiplication by
`d_l = t^{l/2} ∏_{i < l} (1 - q^i t) / (1 - q^i t²)` the polynomials of the triples `(l, l, 0)`
satisfy the monic recursion of the Macdonald polynomials of type `A₁` in `x₁₂`. -/
theorem macdonald_reduction (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (h : IsMacdonaldFamily u w Ψ) :
    ∀ P : ℕ → RatFun K,
      (∀ l : ℕ, P l = ((w : K) ^ (2 * l) * ∏ i ∈ Finset.range l,
        (1 - ((u : K) ^ 4) ^ i * (w : K) ^ 4) / (1 - ((u : K) ^ 4) ^ i * ((w : K) ^ 4) ^ 2)) •
          Ψ ![l, l, 0]) →
      P 0 = 1 ∧ (X 2 + (X 2)⁻¹) * P 0 = P 1 ∧
        ∀ l : ℕ, (X 2 + (X 2)⁻¹) * P (l + 1) = P (l + 2) +
          ((1 - ((u : K) ^ 4) ^ (l + 1)) * (1 - ((u : K) ^ 4) ^ l * ((w : K) ^ 4) ^ 2) /
            ((1 - ((u : K) ^ 4) ^ (l + 1) * (w : K) ^ 4) *
              (1 - ((u : K) ^ 4) ^ l * (w : K) ^ 4))) • P l := by
  intro P hP
  have hP0 : P 0 = 1 := by
    rw [hP 0, show (![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), 0] : Fin 3 → ℤ) = 0 from
      funext fun i => by fin_cases i <;> simp]
    simp [h.2.1]
  refine ⟨hP0, ?_, fun l => ?_⟩
  · rw [hP0, mul_one, pieri_one_one_zero h, hP 1]
    simp only [Finset.prod_range_one, pow_zero, one_mul, Nat.cast_one, mul_one]
    rw [show pieriCoefficient u w 1 1 0 0 0 = (w : K) ^ 2 * (1 - (w : K) ^ 4) /
      (1 - ((w : K) ^ 4) ^ 2) by simpa using pieriCoefficient_genusOne hg h₂ 0]
    congr 1
    ring
  have adm : IsAdmissible ![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ), 0] :=
    (isAdmissible_iff _).2 ⟨fun k => by fin_cases k <;> simp <;> omega, by simp,
      by simp; omega, ((l + 1 : ℕ) : ℤ), by simp⟩
  have e := h.2.2.1 _ adm 2
  have hz : ∀ a b : ℤ, a + b = 0 → a ≠ 0 →
      Ψ (![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ), 0] + Pi.single (2 + 1 : Fin 3) a +
        Pi.single (2 + 2) b) = 0 := fun a b hab ha => h.1 _ fun hc => by
    have := (isAdmissible_iff _).1 hc
    simp [abs_le, Matrix.vecHead, Matrix.vecTail] at this
    omega
  have e1 : (![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ), 0] + Pi.single (2 + 1 : Fin 3) (1 : ℤ) +
      Pi.single (2 + 2) 1 : Fin 3 → ℤ) = ![((l + 2 : ℕ) : ℤ), ((l + 2 : ℕ) : ℤ), 0] :=
    funext fun i => by fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have e2 : (![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ), 0] + Pi.single (2 + 1 : Fin 3) (-1 : ℤ) +
      Pi.single (2 + 2) (-1) : Fin 3 → ℤ) = ![(l : ℤ), (l : ℤ), 0] :=
    funext fun i => by fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  simp only [pieriRightSide, Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by simp),
    Finset.sum_singleton, hz 1 (-1) (by norm_num) one_ne_zero,
    hz (-1) 1 (by norm_num) (by norm_num), e1, e2, smul_zero, add_zero, zero_add] at e
  have R := (pieriCoefficient_rescale hg h₂ (x := 0) (y := 0) (z := ((l + 1 : ℕ) : ℤ)) le_rfl
    le_rfl (by omega)).2.2.2
  have hup := pieriCoefficient_genusOne hg h₂ (l + 1)
  have bne := fun (n m : ℤ) (hn : 0 ≤ n) (hm : 0 < m) =>
    hg.bracket_ne_zero n m hn hm.le (by omega)
  have hne : ∀ (i : ℕ) (m : ℕ), 0 < m → (1 : K) - ((u : K) ^ 4) ^ i * ((w : K) ^ 4) ^ m ≠ 0 := by
    intro i m hm hc
    refine bne i m (by omega) (by omega) ?_
    have := u.ne_zero
    have := w.ne_zero
    rw [qtBracket, zpow_natCast, zpow_natCast]
    field_simp
    linear_combination -hc
  have n1 := hne l 1 one_pos
  have n2 := hne l 2 two_pos
  have n3 := hne (l + 1) 1 one_pos
  have n4 := hne (l + 1) 2 two_pos
  simp only [pow_one] at n1 n3
  have hlow : pieriCoefficient u w (-1) (-1) ((l + 1 : ℕ) : ℤ) ((l + 1 : ℕ) : ℤ) 0 =
      ((w : K) ^ 2)⁻¹ * (1 - ((u : K) ^ 4) ^ (l + 1)) *
        (1 - ((u : K) ^ 4) ^ l * ((w : K) ^ 4) ^ 2) ^ 2 /
          ((1 - ((u : K) ^ 4) ^ (l + 1) * (w : K) ^ 4) *
            (1 - ((u : K) ^ 4) ^ l * (w : K) ^ 4) ^ 2) := by
    simp only [zero_add, lowerCoeff, pieriDen, show ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) by simp,
      show labelFactor u w ((l + 1 : ℕ) : ℤ) = labelFactor u w ((l : ℤ) + 1) by simp,
      labelFactor_succ u w (Int.natCast_nonneg l)] at R
    have hl := labelFactor_ne_zero hg (l : ℤ)
    have b1 := bne l 1 (by omega) one_pos
    have b2 := bne l 2 (by omega) two_pos
    have b3 := bne ((l + 1 : ℕ) : ℤ) 1 (by omega) one_pos
    have hC : pieriCoefficient u w (-1) (-1) ((l + 1 : ℕ) : ℤ) ((l + 1 : ℕ) : ℤ) 0 =
        qtBracket ((u : K) ^ 2) ((w : K) ^ 2) ((l + 1 : ℕ) : ℤ) 0 /
            qtBracket ((u : K) ^ 2) ((w : K) ^ 2) ((l + 1 : ℕ) : ℤ) 1 *
          (qtBracket ((u : K) ^ 2) ((w : K) ^ 2) l 2 /
            qtBracket ((u : K) ^ 2) ((w : K) ^ 2) l 1) ^ 2 := by
      field_simp at R ⊢
      linear_combination R
    rw [hC]
    simp only [qtBracket, zpow_natCast, zpow_one, zpow_two, zpow_zero, mul_one] at b1 b2 b3 ⊢
    simp only [show ((u : K) ^ 4) ^ (l + 1) = (((u : K) ^ 2) ^ (l + 1)) ^ 2 by ring,
      show ((u : K) ^ 4) ^ l = (((u : K) ^ 2) ^ l) ^ 2 by ring] at n1 n3 ⊢
    have := pow_ne_zero (l + 1) (pow_ne_zero 2 u.ne_zero)
    have := pow_ne_zero l (pow_ne_zero 2 u.ne_zero)
    have := w.ne_zero
    generalize ((u : K) ^ 2) ^ (l + 1) = a at *
    generalize ((u : K) ^ 2) ^ l = b at *
    have m1 : b ^ 2 * (w : K) ^ 4 - 1 ≠ 0 := fun h => n1 (by linear_combination -h)
    have m3 : (w : K) ^ 4 * a ^ 2 - 1 ≠ 0 := fun h => n3 (by linear_combination -h)
    field_simp
    have m1' : (w : K) ^ 4 * b ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
    have m3' : a ^ 2 * (w : K) ^ 4 - 1 ≠ 0 := by rwa [mul_comm]
    have n1' : 1 - (w : K) ^ 4 * b ^ 2 ≠ 0 := by rwa [mul_comm]
    have n3' : 1 - (w : K) ^ 4 * a ^ 2 ≠ 0 := by rwa [mul_comm]
    rw [div_eq_div_iff (by simp [*]) (by simp [*])]
    ring
  rw [hP (l + 1), hP (l + 2), hP l, mul_smul_comm]
  change (X 2 + (X 2)⁻¹) * Ψ ![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ), 0] =
    pieriCoefficient u w 1 1 ((l + 1 : ℕ) : ℤ) ((l + 1 : ℕ) : ℤ) 0 •
      Ψ ![((l + 2 : ℕ) : ℤ), ((l + 2 : ℕ) : ℤ), 0] +
    pieriCoefficient u w (-1) (-1) ((l + 1 : ℕ) : ℤ) ((l + 1 : ℕ) : ℤ) 0 •
      Ψ ![(l : ℤ), (l : ℤ), 0] at e
  rw [e, hup, hlow]
  simp only [Finset.prod_range_succ, smul_add, smul_smul]
  have := w.ne_zero
  congr 2
  · rw [show 2 * (l + 2) = 2 * (l + 1) + 2 by ring, pow_add]
    ring
  · rw [show 2 * (l + 1) = 2 * l + 2 by ring, pow_add]
    field_simp

/-- The operators of the six loops act on the family as in the definition of Cooke and Samuelson:
those of the `B` loops by the Pieri rules, those of the `A` loops by the eigenvalues. -/
theorem knotOperator_apply_family (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (h : IsMacdonaldFamily u w Ψ)
    {j : Fin 3 → ℤ} (hj : IsAdmissible j) (k : Fin 3) :
    knotOperator u w (.B k) (Ψ j) = pieriRightSide u w Ψ j k ∧
      knotOperator u w (.A k) (Ψ j) =
        ((u : K) ^ (2 * j k) * (w : K) ^ (2 : ℤ) + (u : K) ^ (-(2 * j k)) * (w : K) ^ (-2 : ℤ)) •
          Ψ j := by
  refine ⟨h.2.2.1 j hj k, ?_⟩
  rw [eq_of_isMacdonaldFamily hg h₂ h (isMacdonaldFamily_macdonaldElement hg h₂)]
  exact knotOperator_A_macdonaldElement hg hj k

omit [CharZero K] in
/-- A family with a non-zero member off the admissible triples, here at the odd triple `(1, 1, 1)`,
is no Macdonald family. -/
theorem not_isMacdonaldFamily_odd (hΨ : Ψ ![1, 1, 1] ≠ 0) : ¬ IsMacdonaldFamily u w Ψ :=
  fun h => hΨ (h.1 _ not_isAdmissible_odd)

omit [CharZero K] in
/-- The zero family is no Macdonald family. -/
theorem not_isMacdonaldFamily_zero : ¬ IsMacdonaldFamily u w fun _ => (0 : RatFun K) :=
  fun h => zero_ne_one h.2.1

/-- At `q = 16`, `t = 81` the polynomial of `(1, 1, 0)` is a multiple of `x₁₂ + x₁₂⁻¹`. -/
theorem exists_family_value :
    ∃ Φ : (Fin 3 → ℤ) → RatFun ℚ,
      IsMacdonaldFamily (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) Φ ∧
      (X 2 + (X 2)⁻¹ : RatFun ℚ) ∈ Submodule.span ℚ {Φ ![1, 1, 0]} := by
  obtain ⟨Φ, hΦ⟩ := exists_isMacdonaldFamily_two_three
  exact ⟨Φ, hΦ, Submodule.mem_span_singleton.2 ⟨_, (pieri_one_one_zero hΦ).symm⟩⟩

end MacdonaldTests

end GenusTwoDAHA

end
