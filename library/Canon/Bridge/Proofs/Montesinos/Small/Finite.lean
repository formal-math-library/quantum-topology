/-
The finitely many families of rows of excess at most zero.
-/
import Canon.Bridge.Proofs.Montesinos.Small.States
import Mathlib.Data.ZMod.Basic

/-!
# Related rows in the finite families

At `1 + ε` the value of a row with band `e` is `γ (1 + 3 σ ε)` with `γ ≠ 0` and `σ` affine in `e`
for each parity, so of two related rows the power of `-A³` between them is the difference of the
two `σ`.  Hence the value times `(-A³) ^ (-σ)` is an invariant.  Read at two units of order `48`
in the field of `433` elements, and with the determinant and the phase, it separates all rows of
the twenty-seven families of excess at most zero with denominators up to six, apart from eight
mirror pairs of the types `(2,3,4)` and `(2,3,5)` and one pair of the type `(2,4,4)`.

## Main definitions

* `Canon.RowBracket.finiteForms`: the families.
* `Canon.RowBracket.shift`, `Canon.RowBracket.rowCodeAt`: the invariant.

## Main results

* `Canon.RowBracket.value_eq_of_related`: the power of `-A³` between related rows.
* `Canon.RowBracket.eq_or_exception_of_related`
-/

noncomputable section

namespace Canon

namespace RowBracket

open TrivSqZeroExt (fst snd)

/-! ### The power between related rows -/

/-- Of related rows with values `γ (1 + 3 σ ε)` at `1 + ε`, one is the other times the power
`σ' - σ` of `-A³`, in every ring. -/
theorem value_eq_of_related {ls ls' : List (List ℤ)} (h : Related ls ls') {γ γ' σ σ' : ℤ}
    (hγ : γ ≠ 0)
    (h₁ : fst (value (oneAdd ℤ) ls) = γ) (h₂ : snd (value (oneAdd ℤ) ls) = 3 * σ * γ)
    (h₁' : fst (value (oneAdd ℤ) ls') = γ') (h₂' : snd (value (oneAdd ℤ) ls') = 3 * σ' * γ')
    {R : Type} [CommRing R] (A : Rˣ) :
    value A ls' = (((-(A ^ 3)) ^ (σ' - σ) : Rˣ) : R) * value A ls := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, hu0, hu⟩ := exists_neg_oneAdd_pow_three_zpow (S := ℤ) k
  have h := hk (oneAdd ℤ)
  rw [hu] at h
  have hf := congrArg fst h
  have hs := congrArg snd h
  simp [h₁, h₁', h₂, h₂', -Int.cast_mul] at hf hs
  have hσ : σ' = σ + k := by
    subst hf
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero three_ne_zero hu0) hγ)
      (by linear_combination hs)
  rw [hσ, add_sub_cancel_left]
  exact hk A

/-- The sign of the parity of a band. -/
def paritySign (i : ℤ) : ℤ :=
  if i % 2 = 0 then 1 else -1

/-- The two coefficients of a row at `1 + ε`. -/
def linearTerms (ls : List (List ℤ)) : DualNumber ℤ × DualNumber ℤ :=
  ((loop (oneAdd ℤ) ^ 2 - 1) * (rowPair (oneAdd ℤ) ls).1,
    (rowPair (oneAdd ℤ) ls).1 + loop (oneAdd ℤ) * (rowPair (oneAdd ℤ) ls).2)

/-- The value at one. -/
def gamma (ls : List (List ℤ)) (i : ℤ) : ℤ :=
  (fst (linearTerms ls).1 + paritySign i * fst (linearTerms ls).2) / -2

/-- The slope of `σ` in the band. -/
def slope (ls : List (List ℤ)) (i : ℤ) : ℤ :=
  (3 * paritySign i * fst (linearTerms ls).2 - fst (linearTerms ls).1) / (-6 * gamma ls i)

/-- The constant of `σ`. -/
def offset (ls : List (List ℤ)) (i : ℤ) : ℤ :=
  (snd (linearTerms ls).1 + paritySign i * snd (linearTerms ls).2) / (-6 * gamma ls i)

/-- The number `σ` of a row with a band. -/
def shift (ls : List (List ℤ)) (i : ℤ) : ℤ :=
  slope ls i * i + offset ls i

/-- `σ` is an integer for both parities of the band. -/
def HasShift (ls : List (List ℤ)) : Prop :=
  ∀ i ∈ [(0 : ℤ), 1], gamma ls i ≠ 0 ∧
    -2 * gamma ls i = fst (linearTerms ls).1 + paritySign i * fst (linearTerms ls).2 ∧
    -6 * gamma ls i * slope ls i =
      3 * paritySign i * fst (linearTerms ls).2 - fst (linearTerms ls).1 ∧
    -6 * gamma ls i * offset ls i =
      snd (linearTerms ls).1 + paritySign i * snd (linearTerms ls).2

instance (ls : List (List ℤ)) : Decidable (HasShift ls) := by
  unfold HasShift; infer_instance

theorem slope_congr (ls : List (List ℤ)) {i j : ℤ} (h : i % 2 = j % 2) :
    gamma ls i = gamma ls j ∧ slope ls i = slope ls j ∧ offset ls i = offset ls j := by
  simp only [gamma, slope, offset, paritySign, h, and_self]

theorem val_inv_oneAdd_zpow (e : ℤ) :
    ((((oneAdd ℤ)⁻¹) ^ e : (DualNumber ℤ)ˣ) : DualNumber ℤ) =
      1 - (e : DualNumber ℤ) * DualNumber.eps := by
  induction e using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [zpow_add_one, Units.val_mul, hi, coe_oneAdd_inv]
    push_cast
    linear_combination (i : DualNumber ℤ) * (DualNumber.eps_mul_eps (R := ℤ))
  | pred i hi =>
    rw [zpow_sub_one, Units.val_mul, hi, inv_inv, coe_oneAdd]
    push_cast
    linear_combination (i : DualNumber ℤ) * (DualNumber.eps_mul_eps (R := ℤ))

theorem val_neg_oneAdd_pow_three_zpow (e : ℤ) :
    (((-(oneAdd ℤ ^ 3)) ^ e : (DualNumber ℤ)ˣ) : DualNumber ℤ) =
      (paritySign e : DualNumber ℤ) * (1 + ((3 * e : ℤ) : DualNumber ℤ) * DualNumber.eps) := by
  have hflip : ∀ i : ℤ, paritySign (i + 1) = -paritySign i ∧ paritySign (i - 1) = -paritySign i :=
    fun i => by constructor <;> simp only [paritySign] <;> split_ifs <;> omega
  induction e using Int.induction_on with
  | zero => simp [paritySign]
  | succ i hi =>
    rw [zpow_add_one, Units.val_mul, hi, (hflip i).1, Units.val_neg, Units.val_pow_eq_pow_val,
      coe_oneAdd]
    push_cast
    linear_combination (-(paritySign i : DualNumber ℤ)) * (3 + DualNumber.eps + 3 *
      (i : DualNumber ℤ) * (3 + 3 * DualNumber.eps + DualNumber.eps ^ 2)) *
        (DualNumber.eps_mul_eps (R := ℤ))
  | pred i hi =>
    rw [zpow_sub_one, Units.val_mul, hi, (hflip (-i)).2, inv_neg, ← inv_pow, Units.val_neg,
      Units.val_pow_eq_pow_val, coe_oneAdd_inv]
    push_cast
    linear_combination (-(paritySign (-i) : DualNumber ℤ)) * (3 - DualNumber.eps + 3 *
      (i : DualNumber ℤ) * (3 - 3 * DualNumber.eps + DualNumber.eps ^ 2)) *
        (DualNumber.eps_mul_eps (R := ℤ))

/-- The value of a row with a band at `1 + ε`. -/
theorem value_oneAdd_band {ls : List (List ℤ)} (h : HasShift ls) (e : ℤ) :
    gamma ls e ≠ 0 ∧ fst (value (oneAdd ℤ) (ls ++ [[e]])) = gamma ls e ∧
      snd (value (oneAdd ℤ) (ls ++ [[e]])) = 3 * shift ls e * gamma ls e := by
  obtain ⟨h0, h1, h2, h3⟩ := h (e % 2) (by
    rcases Int.emod_two_eq_zero_or_one e with h | h <;> simp [h])
  obtain ⟨c0, c1, c2⟩ := slope_congr ls (show (e % 2) % 2 = e % 2 from Int.emod_emod _ _)
  have hsign : paritySign (e % 2) = paritySign e := by simp [paritySign]
  rw [c0] at h0 h1 h2 h3
  rw [c1, hsign] at h2
  rw [c2, hsign] at h3
  rw [hsign] at h1
  have key := loop_mul_value_append_band (oneAdd ℤ) ls e
  rw [val_inv_oneAdd_zpow, val_neg_oneAdd_pow_three_zpow, loop_oneAdd] at key
  set V := value (oneAdd ℤ) (ls ++ [[e]]) with hV
  have hf := congrArg fst key
  have hs := congrArg snd key
  simp only [linearTerms, loop_oneAdd] at h1 h2 h3
  have h3f : fst (3 : DualNumber ℤ) = 3 := TrivSqZeroExt.fst_natCast (R := ℤ) (M := ℤ) 3
  simp [fst_two, snd_two, h3f] at hf hs h1 h2 h3
  have h2' := congrArg (fun t => t * e) h2
  refine ⟨h0, by linarith, ?_⟩
  rw [shift]
  linarith

/-! ### The invariant -/

/-- A unit of order `48`. -/
def sepUnit (second : Bool) : (ZMod 433)ˣ :=
  if second then ⟨45, 77, by decide, by decide⟩ else ⟨21, 165, by decide, by decide⟩

/-- The sum of the two exponentials of a band, times the inverse of the power `σ` of `-A³`. -/
def shiftedTerm (A : (ZMod 433)ˣ) (ls : List (List ℤ)) (i : ℕ) : ZMod 433 :=
  ((loop A ^ 2 - 1) * (rowPair A ls).1 * ((A⁻¹ : (ZMod 433)ˣ) : ZMod 433) ^ i +
      ((rowPair A ls).1 + loop A * (rowPair A ls).2) * ((-(A ^ 3) : (ZMod 433)ˣ) : ZMod 433) ^ i) *
    (((-(A ^ 3))⁻¹ : (ZMod 433)ˣ) : ZMod 433) ^ (shift ls i % 48).toNat

/-- The invariant at both units as a number. -/
def rowCodeAt (ls : List (List ℤ)) (i : ℕ) : ℕ :=
  (shiftedTerm (sepUnit false) ls i).val * 433 + (shiftedTerm (sepUnit true) ls i).val

/-- The values of the invariant as a set of bits. -/
def codeSet (ls : List (List ℤ)) : ℕ :=
  (List.range 48).foldr (fun i s => 2 ^ rowCodeAt ls i ||| s) 0

/-- The numerator of a row with a band. -/
def bandNumerator (ls : List (List ℤ)) (e : ℤ) : ℤ :=
  (rowFraction ls).1 + e * (rowFraction ls).2

/-- The exponent of `ζ` shifted by `σ`. -/
def shiftedPhase (ls : List (List ℤ)) (e : ℤ) : ℤ :=
  rowPhase ls - e + shift ls e

theorem testBit_codeSet (ls : List (List ℤ)) {i : ℕ} (hi : i < 48) :
    (codeSet ls).testBit (rowCodeAt ls i) = true := by
  have h : ∀ l : List ℕ, i ∈ l →
      (l.foldr (fun i s => 2 ^ rowCodeAt ls i ||| s) 0).testBit (rowCodeAt ls i) = true := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl (Nat.testBit_two_pow_self ..)
      · exact Or.inr (ih hl)
  exact h _ (List.mem_range.2 hi)

theorem zetaPow_four_mul (n : ℤ) : zetaPow (4 * n) = (-1) ^ n := by
  induction n using Int.induction_on with
  | zero => simp [zetaPow_zero]
  | succ i hi => rw [mul_add, mul_one, zetaPow_add, hi, zetaPow_four, zpow_add_one₀ (by norm_num)]
  | pred i hi =>
    refine mul_right_cancel₀ (zetaPow_ne_zero 4) ?_
    rw [← zetaPow_add, show 4 * (-(i : ℤ) - 1) + 4 = 4 * -(i : ℤ) by ring, hi, zetaPow_four,
      zpow_sub_one₀ (by norm_num)]
    ring

theorem neg_one_zpow_eq_one_iff {n : ℤ} : (-1 : ℂ) ^ n = 1 ↔ Even n := by
  rw [neg_one_zpow_eq_ite]
  split_ifs with h
  · simp [h]
  · simp [h]; norm_num

/-- The powers of `ζ` that are one. -/
theorem eight_dvd_of_zetaPow_eq_one {d : ℤ} (h : zetaPow d = 1) : 8 ∣ d := by
  have h4 : zetaPow (4 * d) = 1 := by
    rw [show 4 * d = d + d + (d + d) by ring, zetaPow_add, zetaPow_add, h, one_mul, one_mul]
  rw [zetaPow_four_mul, neg_one_zpow_eq_one_iff] at h4
  obtain ⟨m, rfl⟩ := h4
  have h2 : zetaPow (4 * m) = 1 := by
    rw [show 4 * m = m + m + (m + m) by ring, zetaPow_add, h, one_mul]
  rw [zetaPow_four_mul, neg_one_zpow_eq_one_iff] at h2
  obtain ⟨n, rfl⟩ := h2
  rw [show n + n + (n + n) = 4 * n by ring, zetaPow_four_mul,
    neg_one_zpow_eq_one_iff] at h
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, by ring⟩

/-- The invariants of related rows with bands. -/
theorem invariants_of_related {ls ls' : List (List ℤ)} (hls : HasShift ls) (hls' : HasShift ls')
    {e e' : ℤ} (h : Related (ls ++ [[e]]) (ls' ++ [[e']])) :
    rowCodeAt ls (e % 48).toNat = rowCodeAt ls' (e' % 48).toNat ∧
      (bandNumerator ls' e' = bandNumerator ls e ∨ bandNumerator ls' e' = -bandNumerator ls e) ∧
      (bandNumerator ls e ≠ 0 → bandNumerator ls' e' = -bandNumerator ls e →
        8 ∣ shiftedPhase ls' e' - shiftedPhase ls e - 4) := by
  obtain ⟨g0, g1, g2⟩ := value_oneAdd_band hls e
  obtain ⟨-, g1', g2'⟩ := value_oneAdd_band hls' e'
  have hval := @value_eq_of_related _ _ h _ _ _ _ g0 g1 g2 g1' g2'
  refine ⟨?_, ?_, fun hN hneg => ?_⟩
  · have key : ∀ A : (ZMod 433)ˣ, A ^ 48 = 1 →
        shiftedTerm A ls (e % 48).toNat = shiftedTerm A ls' (e' % 48).toNat := by
      intro A hA
      have hB : (-(A ^ 3)) ^ 48 = 1 := by
        rw [Even.neg_pow (by decide), ← pow_mul, mul_comm, pow_mul, hA, one_pow]
      have hpow : ∀ u : (ZMod 433)ˣ, u ^ 48 = 1 → ∀ z : ℤ,
          (u : ZMod 433) ^ (z % 48).toNat = ((u ^ z : (ZMod 433)ˣ) : ZMod 433) := fun u hu z => by
        conv_rhs => rw [← Int.mul_ediv_add_emod z 48, zpow_add, zpow_mul,
          show (48 : ℤ) = ((48 : ℕ) : ℤ) from rfl, zpow_natCast, hu, one_zpow, one_mul,
          ← Int.toNat_of_nonneg (Int.emod_nonneg z (b := ((48 : ℕ) : ℤ)) (by norm_num)),
          zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      have hterm : ∀ (l : List (List ℤ)) (z : ℤ), shiftedTerm A l (z % 48).toNat =
          loop A * value A (l ++ [[z]]) *
            (((-(A ^ 3)) ^ (-shift l z) : (ZMod 433)ˣ) : ZMod 433) := by
        intro l z
        have h0 : ((z % 48).toNat : ℤ) = z % 48 := by omega
        obtain ⟨-, c1, c2⟩ := slope_congr l (show (z % 48) % 2 = z % 2 by omega)
        rw [shiftedTerm, h0, loop_mul_value_append_band,
          ← hpow A⁻¹ (by rw [inv_pow, hA, inv_one]) z, ← hpow _ hB z, zpow_neg, ← inv_zpow, ← hpow _ (by rw [inv_pow, hB, inv_one]) (shift l z)]
        have he : shift l (z % 48) % 48 = shift l z % 48 := by
          rw [shift, shift, c1, c2, Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
            ← Int.add_emod]
        rw [he]
      rw [hterm, hterm, hval A, zpow_neg, zpow_neg, zpow_sub]
      simp only [Units.val_mul]
      have hc := ((-(A ^ 3)) ^ shift ls' e').mul_inv
      linear_combination (-(loop A * value A (ls ++ [[e]]) *
        (((-(A ^ 3)) ^ shift ls e)⁻¹ : (ZMod 433)ˣ))) * hc
    rw [rowCodeAt, rowCodeAt, key _ (by decide +kernel), key _ (by decide +kernel)]
  · have := natAbs_eq_of_related h
    rw [(rowFraction_append_band ls e).1, (rowFraction_append_band ls' e').1] at this
    simp only at this
    exact Int.natAbs_eq_natAbs_iff.1 this
  · have hz := hval zeta
    rw [neg_zeta_pow_three, inv_zpow', value_append_band_zeta, value_append_band_zeta,
      show ((zeta ^ (-(shift ls' e' - shift ls e)) : ℂˣ) : ℂ) =
        zetaPow (-(shift ls' e' - shift ls e)) from rfl] at hz
    simp only [bandNumerator] at hN hneg
    rw [hneg] at hz
    set N := (rowFraction ls).1 + e * (rowFraction ls).2
    have hI : Complex.I * (N : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hN)
    have h1 : -zetaPow (rowPhase ls' - e') =
        zetaPow (-(shift ls' e' - shift ls e)) * zetaPow (rowPhase ls - e) := by
      refine mul_right_cancel₀ hI ?_
      push_cast at hz ⊢
      linear_combination hz
    refine eight_dvd_of_zetaPow_eq_one (mul_right_cancel₀
      (zetaPow_ne_zero (4 + (rowPhase ls - e - (shift ls' e' - shift ls e)))) ?_)
    rw [← zetaPow_add, one_mul, zetaPow_add 4, zetaPow_four,
      show rowPhase ls - e - (shift ls' e' - shift ls e) =
        -(shift ls' e' - shift ls e) + (rowPhase ls - e) by ring, zetaPow_add (-_), ← h1,
      neg_one_mul, neg_neg]
    congr 1
    rw [shiftedPhase, shiftedPhase]
    ring

/-! ### The families -/

/-- The families of excess at most zero whose denominators are at most six, apart from those with
two halves and a third fraction. -/
def finiteForms : List (List ℚ) :=
  [[1/2, 1/3, 1/3], [1/2, 1/3, 2/3], [1/2, 2/3, 2/3],
    [1/2, 1/3, 1/4], [1/2, 1/3, 3/4], [1/2, 2/3, 1/4], [1/2, 2/3, 3/4],
    [1/2, 1/3, 1/5], [1/2, 1/3, 2/5], [1/2, 1/3, 3/5], [1/2, 1/3, 4/5],
    [1/2, 2/3, 1/5], [1/2, 2/3, 2/5], [1/2, 2/3, 3/5], [1/2, 2/3, 4/5],
    [1/3, 1/3, 1/3], [1/3, 1/3, 2/3], [1/3, 2/3, 2/3], [2/3, 2/3, 2/3],
    [1/2, 1/4, 1/4], [1/2, 1/4, 3/4], [1/2, 3/4, 3/4],
    [1/2, 1/3, 1/6], [1/2, 1/3, 5/6], [1/2, 2/3, 1/6], [1/2, 2/3, 5/6],
    [1/2, 1/2, 1/2, 1/2]]

/-- The pairs of families with rows `e` and `-e-3` that the invariants do not separate. -/
def mirrorPairs : List (List ℚ × List ℚ) :=
  [([1/2, 1/3, 1/4], [1/2, 2/3, 3/4]), ([1/2, 2/3, 3/4], [1/2, 1/3, 1/4]),
    ([1/2, 1/3, 2/5], [1/2, 2/3, 3/5]), ([1/2, 2/3, 3/5], [1/2, 1/3, 2/5]),
    ([1/2, 1/3, 3/5], [1/2, 2/3, 2/5]), ([1/2, 2/3, 2/5], [1/2, 1/3, 3/5]),
    ([1/2, 1/3, 4/5], [1/2, 2/3, 1/5]), ([1/2, 2/3, 1/5], [1/2, 1/3, 4/5])]

/-- The pairs of families with rows `e` and `e + d` that the invariants do not separate. -/
def eulerPairs : List ((List ℚ × List ℚ) × ℤ) :=
  [(([1/2, 1/4, 1/4], [1/2, 3/4, 3/4]), -1), (([1/2, 3/4, 3/4], [1/2, 1/4, 1/4]), 1)]

/-- The fractions of a family. -/
abbrev formRow (r : List ℚ) : List (List ℤ) :=
  r.map Diagram.continuedFraction

/-- The invariants leave no further coincidence between two families. -/
def Separated (r r' : List ℚ) : Prop :=
  codeSet (formRow r) &&& codeSet (formRow r') = 0 ∨
    ((rowFraction (formRow r')).2 = (rowFraction (formRow r)).2 ∧
      (rowFraction (formRow r)).2 ≠ 0 ∧
      (¬(rowFraction (formRow r)).2 ∣ (rowFraction (formRow r)).1 - (rowFraction (formRow r')).1 ∨
        (r = r' ∧ (rowFraction (formRow r)).1 = (rowFraction (formRow r')).1) ∨
        ((r, r'), ((rowFraction (formRow r)).1 - (rowFraction (formRow r')).1) /
          (rowFraction (formRow r)).2) ∈ eulerPairs) ∧
      (¬(rowFraction (formRow r)).2 ∣ -(rowFraction (formRow r)).1 - (rowFraction (formRow r')).1 ∨
        ((r, r') ∈ mirrorPairs ∧ -(rowFraction (formRow r)).1 - (rowFraction (formRow r')).1 =
          -3 * (rowFraction (formRow r)).2) ∨
        ∀ i < 48, rowCodeAt (formRow r) i ≠ rowCodeAt (formRow r')
            ((-(i : ℤ) + (-(rowFraction (formRow r)).1 - (rowFraction (formRow r')).1) /
              (rowFraction (formRow r)).2) % 48).toNat ∨
          ¬8 ∣ shiftedPhase (formRow r') ((-(i : ℤ) + (-(rowFraction (formRow r)).1 -
              (rowFraction (formRow r')).1) / (rowFraction (formRow r)).2) % 48) -
            shiftedPhase (formRow r) i - 4))

instance (r r' : List ℚ) : Decidable (Separated r r') := by
  unfold Separated; infer_instance

theorem hasShift_finiteForms : ∀ r ∈ finiteForms, HasShift (formRow r) := by
  decide +kernel

theorem separated_finiteForms : ∀ r ∈ finiteForms, ∀ r' ∈ finiteForms, Separated r r' := by
  decide +kernel

theorem shiftedPhase_emod (ls : List (List ℤ)) (e : ℤ) :
    shiftedPhase ls e % 8 = shiftedPhase ls (e % 48) % 8 := by
  obtain ⟨-, c1, c2⟩ := slope_congr ls (show (e % 48) % 2 = e % 2 by omega)
  rw [shiftedPhase, shiftedPhase, shift, shift, c1, c2]
  generalize slope ls e = S, offset ls e = T
  have h : e = 48 * (e / 48) + e % 48 := (Int.mul_ediv_add_emod e 48).symm
  conv_lhs => rw [h]
  rw [show rowPhase ls - (48 * (e / 48) + e % 48) +
      (S * (48 * (e / 48) + e % 48) + T) =
    rowPhase ls - e % 48 + (S * (e % 48) + T) +
      8 * (6 * (e / 48) * (S - 1)) by ring, Int.add_mul_emod_self_left]

/-- **Related rows of the finite families** are equal, a mirror pair of the types `(2,3,4)`,
`(2,3,5)`, or the pair of the type `(2,4,4)`. -/
theorem eq_or_exception_of_related {r r' : List ℚ} (hr : r ∈ finiteForms)
    (hr' : r' ∈ finiteForms) {e e' : ℤ} (h : Related (montesinosRow e r) (montesinosRow e' r')) :
    (e = e' ∧ r = r') ∨ (e' = -e - 3 ∧ (r, r') ∈ mirrorPairs) ∨
      ((r, r'), e' - e) ∈ eulerPairs := by
  obtain ⟨hcode, habs, hphase⟩ :=
    invariants_of_related (hasShift_finiteForms r hr) (hasShift_finiteForms r' hr') h
  set ls := formRow r
  set ls' := formRow r'
  have hlt : ∀ z : ℤ, (z % 48).toNat < 48 := fun z => by omega
  rcases separated_finiteForms r hr r' hr' with hdis | ⟨hden, hden0, hplus, hminus⟩
  · exfalso
    have h1 := testBit_codeSet ls (hlt e)
    have h2 := testBit_codeSet ls' (hlt e')
    rw [← hcode] at h2
    have h3 : (codeSet ls &&& codeSet ls').testBit (rowCodeAt ls (e % 48).toNat) = true := by
      rw [Nat.testBit_and, h1, h2]; rfl
    rw [hdis] at h3
    simp at h3
  set p := (rowFraction ls).1
  set p' := (rowFraction ls').1
  set q := (rowFraction ls).2
  have plus : bandNumerator ls' e' = bandNumerator ls e →
      (e = e' ∧ r = r') ∨ ((r, r'), e' - e) ∈ eulerPairs := by
    intro heq
    simp only [bandNumerator] at heq
    have hc : p - p' = q * (e' - e) := by linear_combination -heq + e' * hden
    rcases hplus with hnd | ⟨rfl, hp⟩ | hmem
    · exact absurd ⟨_, hc⟩ hnd
    · refine Or.inl ⟨?_, rfl⟩
      rw [hp, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at hc
      exact (hc.resolve_left hden0).symm
    · rw [hc, Int.mul_ediv_cancel_left _ hden0] at hmem
      exact Or.inr hmem
  by_cases hN : bandNumerator ls e = 0
  · rcases plus (by rcases habs with e' | e' <;> simp [e', hN]) with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]
  rcases habs with heq | heq
  · rcases plus heq with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]
  have hphase' := hphase hN heq
  simp only [bandNumerator] at heq
  have hc : -p - p' = q * (e' + e) := by linear_combination -heq + e' * hden
  rcases hminus with hnd | ⟨hmem, h3⟩ | hall
  · exact absurd ⟨_, hc⟩ hnd
  · refine Or.inr (Or.inl ⟨?_, hmem⟩)
    rw [hc, mul_comm (-3 : ℤ)] at h3
    linarith [mul_left_cancel₀ hden0 h3]
  · exfalso
    have hi : ((e % 48).toNat : ℤ) = e % 48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hj : (-((e % 48).toNat : ℤ) + (-p - p') / q) % 48 = e' % 48 := by
      rw [hi, hc, Int.mul_ediv_cancel_left _ hden0]
      omega
    rcases hall _ (hlt e) with hne | hnd
    · exact hne (by rw [hj]; exact hcode)
    · refine hnd ?_
      rw [hj, hi]
      change 8 ∣ shiftedPhase ls' (e' % 48) - shiftedPhase ls (e % 48) - 4
      have a := shiftedPhase_emod ls e
      have b := shiftedPhase_emod ls' e'
      omega

end RowBracket

end Canon

end
