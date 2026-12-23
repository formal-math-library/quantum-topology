/-
The character of the Ising representation of the braid group on the functions on `(ℤ/2)ⁿ`.
-/
import Canon.Lemmas.BraidRep.WeilTrace

/-!
# The character of the Ising representation

For a primitive character `χ` of `ℤ/2` the operators `u i = BraidRep.shiftClock χ i 1` of the
generators on the functions on `(ℤ/2)ⁿ` are involutions, those of neighbours anticommute and the
others commute.  The operators `1 - i u` of the generators, with inverses `(1 + i u) / 2`,
represent the braid group, and they normalise the Weyl operators: the operator of a letter
carries the Weyl operator of a point `x` of the phase space to a multiple of the Weyl operator of
the image of `x` under the transvection of the letter.  Averaging over the Weyl operators gives
the square modulus of the trace of the operator of a braid word as `2 ^ L`, for the length `L`
of the word, times the sum of these multipliers over the fixed points of the map of the word;
the multipliers form a character of the group of fixed points, so the sum is zero or the number
of fixed points.

## Main definitions

* `BraidRep.isingWord χ w`: the product of the operators `1 - i u` of the generators and
  `1 + i u` of their inverses along a braid word.

## Main results

* `BraidRep.isingWord_mul_weyl`: the operator of a word normalises the Weyl operators.
* `BraidRep.isingWord_mul_isingWord_invWord`, `BraidRep.trace_isingWord_invWord`: the operator
  of the inverse word.
* `BraidRep.normSq_trace_isingWord`: the square modulus of the character.
-/

namespace BraidRep

open Finset Matrix

variable {n : ℕ}

/-- The operator of a braid word in the Ising representation on the functions on `(ℤ/2)ⁿ`: the
product of the operators `1 - i u` of the generators and `1 + i u` of their inverses, where
`u = BraidRep.shiftClock χ i 1` is the operator of the generator `i`. -/
noncomputable def isingWord (χ : AddChar (ZMod 2) ℂ) :
    List (Fin (n - 1) × Bool) → Module.End ℂ ((Fin n → ZMod 2) → ℂ)
  | [] => 1
  | a :: w =>
    (1 + (bif a.2 then -Complex.I else Complex.I) • shiftClock χ a.1 1) * isingWord χ w

/-! ### The operators of the generators -/

/-- A primitive character of `ℤ/2` takes the value `-1` at `1`. -/
theorem addChar_zmod_two_one {χ : AddChar (ZMod 2) ℂ} (hχ : χ.IsPrimitive) : χ 1 = -1 := by
  have h1 : χ 1 * χ 1 = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, AddChar.map_zero_eq_one]
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exfalso
    refine hχ (a := 1) (by decide) ?_
    ext y
    rw [AddChar.mulShift_apply, one_mul, AddChar.one_apply]
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with rfl | rfl
    · exact AddChar.map_zero_eq_one χ
    · exact h
  · exact h

/-- The coefficient of the operator of a letter squares to `-1`. -/
theorem letterCoeff_mul_self (b : Bool) :
    (bif b then -Complex.I else Complex.I) * (bif b then -Complex.I else Complex.I) = -1 := by
  cases b <;> simp

/-- The operator of a generator is an involution. -/
theorem shiftClock_one_mul_self (χ : AddChar (ZMod 2) ℂ) (i : Fin (n - 1)) :
    shiftClock χ i 1 * shiftClock χ i 1 = 1 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [shiftClock_mul, h2, shiftClock_zero]

/-- The operator of a generator is the Weyl operator of its direction. -/
theorem shiftClock_one_eq_weyl (χ : AddChar (ZMod 2) ℂ) (i : Fin (n - 1)) :
    shiftClock χ i 1 =
      weyl χ (genDir i : (Fin n → ZMod 2) × (Fin n → ZMod 2)).1 (genDir i).2 := by
  rw [shiftClock, one_smul, one_smul]
  rfl

/-- Over `ℤ/2` the transvection of a letter does not depend on the sign of the letter. -/
theorem letterTransv_two (a : Fin (n - 1) × Bool) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    letterTransv a x = x - symp (genDir a.1) x • genDir a.1 := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rcases a with ⟨i, _ | _⟩
  · simp [letterTransv, letterSign, h1]
  · simp [letterTransv, letterSign]

/-- The operator of a letter carries the Weyl operator of a point of the phase space to a
multiple of the Weyl operator of the image of the point under the transvection of the
letter. -/
theorem letter_mul_weyl {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) (a : Fin (n - 1) × Bool)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ∃ γ : ℂ, (1 + (bif a.2 then -Complex.I else Complex.I) • shiftClock χ a.1 1) *
        weyl χ x.1 x.2 =
      γ • (weyl χ (letterTransv a x).1 (letterTransv a x).2 *
        (1 + (bif a.2 then -Complex.I else Complex.I) • shiftClock χ a.1 1)) := by
  set c : ℂ := bif a.2 then -Complex.I else Complex.I with hc
  have hcc : c * c = -1 := letterCoeff_mul_self a.2
  set u := shiftClock χ a.1 1 with hu
  have huu : u * u = 1 := shiftClock_one_mul_self χ a.1
  have hcomm : u * weyl χ x.1 x.2 = χ (symp (genDir a.1) x) • (weyl χ x.1 x.2 * u) := by
    rw [hu, shiftClock_one_eq_weyl, weyl_mul_comm]
    rfl
  rw [letterTransv_two]
  rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) (symp (genDir a.1) x) with hs | hs
  · refine ⟨1, ?_⟩
    rw [hs, zero_smul, sub_zero, one_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, hcomm, hs, AddChar.map_zero_eq_one, one_smul]
  · set e : ZMod 2 := (genDir a.1 : (Fin n → ZMod 2) × (Fin n → ZMod 2)).2 ⬝ᵥ
      (x.1 - (genDir a.1 : (Fin n → ZMod 2) × (Fin n → ZMod 2)).1) with he
    have hκ : weyl χ (x - genDir a.1).1 (x - genDir a.1).2 * u =
        χ (-e) • weyl χ x.1 x.2 := by
      rw [hu, shiftClock_one_eq_weyl, weyl_mul, Prod.fst_sub, Prod.snd_sub, sub_add_cancel,
        sub_add_cancel]
    have hW : weyl χ (x - genDir a.1).1 (x - genDir a.1).2 =
        χ (-e) • (weyl χ x.1 x.2 * u) := by
      rw [← smul_mul_assoc, ← hκ, mul_assoc, huu, mul_one]
    have hee : χ e * χ (-e) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    refine ⟨-c * χ e, ?_⟩
    have e1 : -c * χ e * χ (-e) = -c := by rw [mul_assoc, hee, mul_one]
    have e2 : -c * χ e * (c * χ (-e)) = 1 := by
      linear_combination (-c * c) * hee - hcc
    have key : ∀ Y Z : Module.End ℂ ((Fin n → ZMod 2) → ℂ),
        (-c * χ e) • (χ (-e) • Y + c • χ (-e) • Z) =
          (-c * χ e * χ (-e)) • Y + (-c * χ e * (c * χ (-e))) • Z := fun Y Z => by module
    rw [hs, one_smul, hW, add_mul, one_mul, smul_mul_assoc, hcomm, hs, hχ, mul_add, mul_one,
      mul_smul_comm, smul_mul_assoc, mul_assoc, huu, mul_one, key, e1, e2]
    module

/-! ### The operator of a word and the Weyl operators -/

/-- The operator of a concatenation of braid words is the product of the operators. -/
theorem isingWord_append (χ : AddChar (ZMod 2) ℂ) (u v : List (Fin (n - 1) × Bool)) :
    isingWord χ (u ++ v) = isingWord χ u * isingWord χ v := by
  induction u with
  | nil => simp [isingWord]
  | cons a u ih => rw [List.cons_append, isingWord, isingWord, ih, mul_assoc]

/-- The operator of a braid word carries the Weyl operator of a point of the phase space to a
multiple of the Weyl operator of the image of the point under the map of the word. -/
theorem isingWord_mul_weyl {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1)
    (w : List (Fin (n - 1) × Bool)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ∃ γ : ℂ, isingWord χ w * weyl χ x.1 x.2 =
      γ • (weyl χ (wordTransv w x).1 (wordTransv w x).2 * isingWord χ w) := by
  induction w generalizing x with
  | nil => exact ⟨1, by simp [isingWord, wordTransv]⟩
  | cons a w ih =>
    obtain ⟨γ₁, h₁⟩ := ih x
    obtain ⟨γ₂, h₂⟩ := letter_mul_weyl hχ a (wordTransv w x)
    refine ⟨γ₁ * γ₂, ?_⟩
    rw [isingWord, mul_assoc, h₁, mul_smul_comm, ← mul_assoc, h₂, smul_mul_assoc, smul_smul,
      mul_assoc]
    rfl

/-- The operator of a word times the operator of the inverse word. -/
theorem isingWord_mul_isingWord_invWord (χ : AddChar (ZMod 2) ℂ)
    (w : List (Fin (n - 1) × Bool)) :
    isingWord χ w * isingWord χ (invWord w) = ((2 : ℂ) ^ w.length) • 1 := by
  induction w with
  | nil => simp [invWord, isingWord]
  | cons a w ih =>
    have ha : (bif !a.2 then -Complex.I else Complex.I) =
        -(bif a.2 then -Complex.I else Complex.I) := by
      rcases a with ⟨i, _ | _⟩ <;> simp
    have hcc := letterCoeff_mul_self a.2
    have huu := shiftClock_one_mul_self χ a.1
    have hG : (1 + (bif a.2 then -Complex.I else Complex.I) • shiftClock χ a.1 1) *
        (1 + (-(bif a.2 then -Complex.I else Complex.I)) • shiftClock χ a.1 1) =
        (2 : ℂ) • (1 : Module.End ℂ ((Fin n → ZMod 2) → ℂ)) := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, huu,
        mul_neg, hcc, neg_neg]
      module
    rw [invWord_cons, isingWord_append, isingWord, isingWord, isingWord, mul_one, mul_assoc,
      ← mul_assoc (isingWord χ w), ih, smul_mul_assoc, one_mul, mul_smul_comm, ha, hG, smul_smul,
      List.length_cons, pow_succ]

/-- The matrix of the operator of the inverse word is the conjugate transpose of the matrix of
the operator of the word. -/
theorem toMatrix'_isingWord_invWord (χ : AddChar (ZMod 2) ℂ) (w : List (Fin (n - 1) × Bool)) :
    LinearMap.toMatrix' (isingWord χ (invWord w)) = (LinearMap.toMatrix' (isingWord χ w))ᴴ := by
  have hu : ∀ i : Fin (n - 1), (LinearMap.toMatrix' (shiftClock χ i 1))ᴴ =
      LinearMap.toMatrix' (shiftClock χ i 1) := fun i => by
    have h0 : ((1 : ZMod 2) • (Pi.single (Burau.hi i) 1 : Fin n → ZMod 2)) ⬝ᵥ
        ((1 : ZMod 2) • (Pi.single (Burau.lo i) 1 : Fin n → ZMod 2)) = 0 := by
      simp [Burau.hi_ne_lo]
    have hneg : ∀ v : Fin n → ZMod 2, -v = v := fun v =>
      funext fun j => ZMod.neg_eq_self_mod_two (v j)
    rw [shiftClock, conjTranspose_toMatrix'_weyl χ h0, hneg, hneg]
  induction w with
  | nil => simp [invWord, isingWord]
  | cons a w ih =>
    have ha : (bif !a.2 then -Complex.I else Complex.I) =
        star (bif a.2 then -Complex.I else Complex.I) := by
      rcases a with ⟨i, _ | _⟩ <;> simp
    rw [invWord_cons, isingWord_append, isingWord, isingWord, isingWord, mul_one,
      LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, conjTranspose_mul, ih, ha]
    congr 1
    rw [map_add, map_add, map_smul, map_smul, conjTranspose_add, conjTranspose_smul, hu,
      LinearMap.toMatrix'_one, conjTranspose_one]

/-- The trace of the operator of the inverse word is the conjugate of the trace. -/
theorem trace_isingWord_invWord (χ : AddChar (ZMod 2) ℂ) (w : List (Fin (n - 1) × Bool)) :
    LinearMap.trace ℂ _ (isingWord χ (invWord w)) =
      (starRingEnd ℂ) (LinearMap.trace ℂ _ (isingWord χ w)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n → ZMod 2)),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n → ZMod 2)),
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_isingWord_invWord, trace_conjTranspose]
  rfl

/-! ### The multipliers -/

/-- The map of a braid word on the phase space is additive. -/
theorem wordTransv_add {p : ℕ} (w : List (Fin (n - 1) × Bool))
    (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    wordTransv w (x + y) = wordTransv w x + wordTransv w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordTransv, wordTransv, wordTransv, ih, letterTransv, letterTransv, letterTransv,
      symp_add_right, mul_add, add_smul]
    abel

/-- A Weyl operator is not zero. -/
theorem weyl_ne_zero {p : ℕ} (χ : AddChar (ZMod p) ℂ) (a b : Fin n → ZMod p) :
    weyl χ a b ≠ 0 := by
  intro h
  have h1 := weyl_mul_weyl_neg χ a b
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The multipliers by which the operator of a word acts on the Weyl operators that it keeps
are multiplicative. -/
theorem mul_eq_of_isingWord_mul_weyl {χ : AddChar (ZMod 2) ℂ} (w : List (Fin (n - 1) × Bool))
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} {γx γy γxy : ℂ}
    (hx : isingWord χ w * weyl χ x.1 x.2 = γx • (weyl χ x.1 x.2 * isingWord χ w))
    (hy : isingWord χ w * weyl χ y.1 y.2 = γy • (weyl χ y.1 y.2 * isingWord χ w))
    (hxy : isingWord χ w * weyl χ (x + y).1 (x + y).2 =
      γxy • (weyl χ (x + y).1 (x + y).2 * isingWord χ w)) : γxy = γx * γy := by
  have hW : weyl χ x.1 x.2 * weyl χ y.1 y.2 =
      χ (-(y.2 ⬝ᵥ x.1)) • weyl χ (x + y).1 (x + y).2 := weyl_mul χ _ _ _ _
  have hk : χ (-(y.2 ⬝ᵥ x.1)) ≠ 0 := by
    intro h
    have h1 : χ (-(y.2 ⬝ᵥ x.1)) * χ (y.2 ⬝ᵥ x.1) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hZ : weyl χ (x + y).1 (x + y).2 * isingWord χ w ≠ 0 := by
    intro h
    have h1 := congrArg (fun Z => Z * isingWord χ (invWord w)) h
    simp only [zero_mul] at h1
    rw [mul_assoc, isingWord_mul_isingWord_invWord, mul_smul_comm, mul_one] at h1
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ two_ne_zero)
    · exact weyl_ne_zero χ _ _ h2
  have e1 : isingWord χ w * (weyl χ x.1 x.2 * weyl χ y.1 y.2) =
      (γx * γy * χ (-(y.2 ⬝ᵥ x.1))) • (weyl χ (x + y).1 (x + y).2 * isingWord χ w) := by
    rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, ← mul_assoc,
      hW, smul_mul_assoc, smul_smul]
  have e2 : isingWord χ w * (weyl χ x.1 x.2 * weyl χ y.1 y.2) =
      (χ (-(y.2 ⬝ᵥ x.1)) * γxy) • (weyl χ (x + y).1 (x + y).2 * isingWord χ w) := by
    rw [hW, mul_smul_comm, hxy, smul_smul]
  have e3 := smul_left_injective ℂ hZ (e1.symm.trans e2)
  apply mul_left_cancel₀ hk
  linear_combination -e3

/-! ### The character -/

/-- **The character of the Ising representation.**  For a primitive character `χ` of `ℤ/2`, the
trace of the operator of a braid word `w` on `n` strands, of length `L`, vanishes or has square
modulus `2 ^ L * 2 ^ n` times the number of vectors over `ℤ/2` fixed by the Burau matrix of the
braid at `t = -1`. -/
theorem normSq_trace_isingWord (χ : AddChar (ZMod 2) ℂ) (hχ : χ.IsPrimitive)
    (w : List (Fin (n - 1) × Bool)) :
    Complex.normSq (LinearMap.trace ℂ _ (isingWord χ w)) = 0 ∨
      Complex.normSq (LinearMap.trace ℂ _ (isingWord χ w)) =
        2 ^ w.length * (2 ^ n * Burau.numFixed 2 (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  classical
  have hχ1 := addChar_zmod_two_one hχ
  choose γ hγ using fun x => isingWord_mul_weyl hχ1 w x
  -- the terms of the average over the Weyl operators
  have hterm : ∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      LinearMap.trace ℂ _ (isingWord χ w * (χ (-(x.2 ⬝ᵥ x.1)) •
        (weyl χ x.1 x.2 * isingWord χ (invWord w) * weyl χ (-x.1) (-x.2)))) =
        if wordTransv w x = x then γ x * ((2 : ℂ) ^ w.length * (2 : ℂ) ^ n) else 0 := by
    intro x
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hγ x, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (weyl χ (wordTransv w x).1 (wordTransv w x).2),
      isingWord_mul_isingWord_invWord, mul_smul_comm, mul_one, smul_mul_assoc, weyl_mul,
      smul_smul, smul_smul, smul_smul, map_smul, trace_weyl χ hχ, smul_eq_mul, Nat.cast_ofNat]
    by_cases hx : wordTransv w x = x
    · have h1 : χ (-(x.2 ⬝ᵥ x.1)) * χ (-(-x.2 ⬝ᵥ x.1)) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_dotProduct, neg_neg, neg_add_cancel,
          AddChar.map_zero_eq_one]
      rw [if_pos hx, hx, if_pos ⟨add_neg_cancel _, add_neg_cancel _⟩]
      linear_combination (γ x * 2 ^ w.length * 2 ^ n) * h1
    · rw [if_neg hx, if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hx (Prod.ext (add_neg_eq_zero.mp h1) (add_neg_eq_zero.mp h2))
  have h1 := congrArg (fun Y => LinearMap.trace ℂ _ (isingWord χ w * Y))
    (sum_weyl_mul_mul_weyl hχ (isingWord χ (invWord w)))
  simp only [Finset.mul_sum, map_sum] at h1
  -- the square modulus as a sum over the fixed points
  have hmain : LinearMap.trace ℂ _ (isingWord χ w) *
      (starRingEnd ℂ) (LinearMap.trace ℂ _ (isingWord χ w)) =
      (2 : ℂ) ^ w.length * ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        if wordTransv w x = x then γ x else 0 := by
    have e : LinearMap.trace ℂ _ (isingWord χ w *
        (((2 : ℕ) : ℂ) ^ n * LinearMap.trace ℂ _ (isingWord χ (invWord w))) • 1) =
        (2 : ℂ) ^ n * LinearMap.trace ℂ _ (isingWord χ (invWord w)) *
          LinearMap.trace ℂ _ (isingWord χ w) := by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, Nat.cast_ofNat]
    have h3 : ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2,
        (if wordTransv w (a, b) = (a, b) then γ (a, b) * ((2 : ℂ) ^ w.length * (2 : ℂ) ^ n)
          else 0) =
        (2 : ℂ) ^ n * LinearMap.trace ℂ _ (isingWord χ (invWord w)) *
          LinearMap.trace ℂ _ (isingWord χ w) := by
      rw [← e, ← h1]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact (hterm (a, b)).symm
    rw [← Fintype.sum_prod_type', trace_isingWord_invWord] at h3
    have h4 : ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (if wordTransv w x = x then γ x * ((2 : ℂ) ^ w.length * (2 : ℂ) ^ n) else 0) =
        (∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2), if wordTransv w x = x then γ x else 0) *
          ((2 : ℂ) ^ w.length * (2 : ℂ) ^ n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [h4] at h3
    have hpn : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    apply mul_left_cancel₀ hpn
    linear_combination -h3
  rw [Complex.mul_conj] at hmain
  by_cases hall : ∀ x, wordTransv w x = x → γ x = 1
  · -- all multipliers are `1`: the sum is the number of fixed points
    right
    have hsum : ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (if wordTransv w x = x then γ x else 0) =
        ((2 ^ n * Burau.numFixed 2 (Braid.BraidGroup.mk n (FreeGroup.mk w)) : ℕ) : ℂ) := by
      rw [← card_fixed_wordTransv, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [hall x hx, Nat.cast_one]
      · rw [Nat.cast_zero]
    rw [hsum] at hmain
    exact_mod_cast hmain
  · -- a multiplier is not `1`: the sum vanishes
    left
    push Not at hall
    obtain ⟨y, hy, hγy⟩ := hall
    have hshift : ∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (if wordTransv w (x + y) = x + y then γ (x + y) else 0) =
          γ y * (if wordTransv w x = x then γ x else 0) := by
      intro x
      have hiff : wordTransv w (x + y) = x + y ↔ wordTransv w x = x := by
        rw [wordTransv_add, hy, add_left_inj]
      by_cases hx : wordTransv w x = x
      · rw [if_pos (hiff.mpr hx), if_pos hx]
        have hx' := hγ x
        have hy' := hγ y
        have hxy' := hγ (x + y)
        rw [hx] at hx'
        rw [hy] at hy'
        rw [hiff.mpr hx] at hxy'
        rw [mul_eq_of_isingWord_mul_weyl w hx' hy' hxy', mul_comm]
      · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx, mul_zero]
    have hS : ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (if wordTransv w x = x then γ x else 0) = 0 := by
      have h5 : ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          (if wordTransv w x = x then γ x else 0) =
          γ y * ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
            (if wordTransv w x = x then γ x else 0) := by
        rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight y)]
        exact Finset.sum_congr rfl fun x _ => hshift x
      have h6 : (1 - γ y) * ∑ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          (if wordTransv w x = x then γ x else 0) = 0 := by
        linear_combination h5
      rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd (sub_eq_zero.mp h7).symm hγy
      · exact h7
    rw [hS, mul_zero] at hmain
    exact_mod_cast hmain

end BraidRep
