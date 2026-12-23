/-
The Ising operators on the functions on `(ℤ/2)ⁿ`: the braid group at a sixteenth root of unity.
-/
import Canon.Lemmas.BMW.TowerTrace
import Canon.Lemmas.BraidRep.GaussMarkov
import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.BraidRep.GaussTower
import Canon.Lemmas.BraidRep.IsingTrace

/-!
# The Ising operators on the functions on `(ℤ/2)ⁿ`

For the character `χ` of `ℤ/2` with `χ 1 = -1`, the operators `u i = BraidRep.shiftClock χ i 1` of
the generators are involutions, neighbours anticommute and the others commute.  For a number `c`
with `c ^ 2 = -1` the operators `1 + c u i` satisfy the braid relations, `1 - c u i` is twice the
inverse of `1 + c u i`, and with the sums of powers `1 + u i` they satisfy the relations of the
Birman–Murakami–Wenzl algebra in which the Kauffman bracket at a sixteenth root of unity lives.

## Main definition

* `BraidRep.isingOp χ c i`: the operator `1 + c u i`; the operator `BraidRep.isingWord χ w` of a
  braid word is the product of the operators `isingOp χ (-i) j` of its generators and
  `isingOp χ i j` of their inverses (`BraidRep.wordProd_smul_isingOp`).
-/

namespace BraidRep

open Finset

/-! ### Two anticommuting involutions -/

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- For anticommuting involutions `s` and `t` and `c ^ 2 = -1`, the product of `1 + c s`,
`1 + c t` and `1 + c s` is `2 c (s + t)`. -/
theorem one_add_smul_mul_mul {s t : A} (hs : s * s = 1) (hts : t * s = -(s * t)) {c : ℂ}
    (hc : c * c = -1) :
    (1 + c • s) * (1 + c • t) * (1 + c • s) = (2 * c) • s + (2 * c) • t := by
  have hsts : s * t * s = -t := by rw [mul_assoc, hts, mul_neg, ← mul_assoc, hs, one_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hs, hsts, hts,
    smul_neg]
  match_scalars <;> first | ring1 | linear_combination hc | linear_combination (-c) * hc

/-- The braid relation for `1 + c s` and `1 + c t`, for anticommuting involutions `s` and `t`
and `c ^ 2 = -1`. -/
theorem one_add_smul_braid {s t : A} (hs : s * s = 1) (ht : t * t = 1) (hts : t * s = -(s * t))
    {c : ℂ} (hc : c * c = -1) :
    (1 + c • s) * (1 + c • t) * (1 + c • s) = (1 + c • t) * (1 + c • s) * (1 + c • t) := by
  have hst : s * t = -(t * s) := by rw [hts, neg_neg]
  rw [one_add_smul_mul_mul hs hts hc, one_add_smul_mul_mul ht hst hc, add_comm]

/-- For anticommuting involutions `s` and `t` and `c ^ 2 = -1`, the product of `1 + c s`,
`1 + c t` and `1 + s`. -/
theorem one_add_smul_mul_one_add_smul_mul_one_add {s t : A} (hs : s * s = 1)
    (hts : t * s = -(s * t)) {c : ℂ} (hc : c * c = -1) :
    (1 + c • s) * (1 + c • t) * (1 + s) = (1 + c) • ((1 + t) * (1 + s)) := by
  have hsts : s * t * s = -t := by rw [mul_assoc, hts, mul_neg, ← mul_assoc, hs, one_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hs, hsts, hts,
    smul_neg, smul_add]
  match_scalars <;> first | ring1 | linear_combination hc | linear_combination (-1 : ℂ) * hc

/-- For anticommuting involutions `s` and `t` and `c ^ 2 = -1`, the product of `1 + s`,
`1 + c t` and `1 + c s`. -/
theorem one_add_mul_one_add_smul_mul_one_add_smul {s t : A} (hs : s * s = 1)
    (hts : t * s = -(s * t)) {c : ℂ} (hc : c * c = -1) :
    (1 + s) * (1 + c • t) * (1 + c • s) = (1 + c) • ((1 + s) * (1 + t)) := by
  have hsts : s * t * s = -t := by rw [mul_assoc, hts, mul_neg, ← mul_assoc, hs, one_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hs, hsts, hts,
    smul_neg, smul_add]
  match_scalars <;> first | ring1 | linear_combination hc | linear_combination (-1 : ℂ) * hc

/-- For anticommuting involutions `s` and `t`, the element `1 + c t` between two copies of
`1 + s`. -/
theorem one_add_mul_one_add_smul_mul_one_add {s t : A} (hs : s * s = 1)
    (hts : t * s = -(s * t)) (c : ℂ) :
    (1 + s) * (1 + c • t) * (1 + s) = (2 : ℂ) • (1 + s) := by
  have hsts : s * t * s = -t := by rw [mul_assoc, hts, mul_neg, ← mul_assoc, hs, one_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hs, hsts, hts,
    smul_neg, smul_add]
  module

end Abstract

variable {n : ℕ}

/-! ### The operators of the generators for `p = 2` -/

/-- For `p = 2` and the character with `χ 1 = -1`, the operators of neighbouring generators
anticommute. -/
theorem shiftClock_one_anticomm {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    shiftClock χ j 1 * shiftClock χ i 1 = -(shiftClock χ i 1 * shiftClock χ j 1) := by
  obtain ⟨ε, hε, h⟩ := exists_shiftClock_mul_eq_smul χ i j hij
  have h1 : (1 : ZMod 2) * (ε * 1) = 1 := by
    rcases hε with rfl | rfl <;> decide
  rw [h 1 1, h1, hχ]
  module

/-- For `p = 2` the sum of the powers of the operator of a generator is `1 + u i`. -/
theorem sumPow_two (χ : AddChar (ZMod 2) ℂ) (i : Fin (n - 1)) :
    sumPow χ i = 1 + shiftClock χ i 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [sumPow, hu, Finset.sum_insert (by decide), Finset.sum_singleton, shiftClock_zero]

/-! ### The Ising operators -/

/-- The Ising operator `1 + c u i` of the generator `i`, where `u i` is the operator
`BraidRep.shiftClock χ i 1` on the functions on `(ℤ/2)ⁿ`. -/
noncomputable def isingOp (χ : AddChar (ZMod 2) ℂ) (c : ℂ) (i : Fin (n - 1)) :
    Module.End ℂ ((Fin n → ZMod 2) → ℂ) :=
  1 + c • shiftClock χ i 1

/-- The Ising operators with coefficients `c` and `-c` are inverse up to the factor
`1 - c ^ 2`. -/
theorem isingOp_mul_isingOp_neg (χ : AddChar (ZMod 2) ℂ) (c : ℂ) (i : Fin (n - 1)) :
    isingOp χ c i * isingOp χ (-c) i = (1 - c * c) • 1 := by
  simp only [isingOp, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    shiftClock_one_mul_self]
  module

/-- Ising operators of generators far apart commute. -/
theorem isingOp_comm (χ : AddChar (ZMod 2) ℂ) (c c' : ℂ) (i j : Fin (n - 1))
    (hij : i.val + 2 ≤ j.val) :
    isingOp χ c i * isingOp χ c' j = isingOp χ c' j * isingOp χ c i := by
  simp only [isingOp, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    shiftClock_comm χ i j hij 1 1]
  module

/-- The braid relation for the Ising operators of neighbouring generators. -/
theorem isingOp_braid {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) {c : ℂ} (hc : c * c = -1)
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    isingOp χ c i * isingOp χ c j * isingOp χ c i =
      isingOp χ c j * isingOp χ c i * isingOp χ c j :=
  one_add_smul_braid (shiftClock_one_mul_self χ i) (shiftClock_one_mul_self χ j)
    (shiftClock_one_anticomm hχ i j (Or.inl hij)) hc

/-- An Ising operator times the sum of powers of its generator. -/
theorem isingOp_mul_sumPow (χ : AddChar (ZMod 2) ℂ) (c : ℂ) (i : Fin (n - 1)) :
    isingOp χ c i * sumPow χ i = (1 + c) • sumPow χ i := by
  rw [isingOp, add_mul, one_mul, smul_mul_assoc, shiftClock_mul_sumPow, add_smul, one_smul]

/-- The sum of powers of a generator times its Ising operator. -/
theorem sumPow_mul_isingOp (χ : AddChar (ZMod 2) ℂ) (c : ℂ) (i : Fin (n - 1)) :
    sumPow χ i * isingOp χ c i = (1 + c) • sumPow χ i := by
  rw [isingOp, mul_add, mul_one, mul_smul_comm, sumPow_mul_shiftClock, add_smul, one_smul]

/-- Two Ising operators of neighbours times a sum of powers. -/
theorem isingOp_mul_isingOp_mul_sumPow {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) {c : ℂ}
    (hc : c * c = -1) (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    isingOp χ c i * isingOp χ c j * sumPow χ i = (1 + c) • (sumPow χ j * sumPow χ i) := by
  rw [sumPow_two, sumPow_two]
  exact one_add_smul_mul_one_add_smul_mul_one_add (shiftClock_one_mul_self χ i)
    (shiftClock_one_anticomm hχ i j hij) hc

/-- A sum of powers times two Ising operators of neighbours. -/
theorem sumPow_mul_isingOp_mul_isingOp {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) {c : ℂ}
    (hc : c * c = -1) (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    sumPow χ i * isingOp χ c j * isingOp χ c i = (1 + c) • (sumPow χ i * sumPow χ j) := by
  rw [sumPow_two, sumPow_two]
  exact one_add_mul_one_add_smul_mul_one_add_smul (shiftClock_one_mul_self χ i)
    (shiftClock_one_anticomm hχ i j hij) hc

/-- An Ising operator between two sums of powers of a neighbour. -/
theorem sumPow_mul_isingOp_mul_sumPow {χ : AddChar (ZMod 2) ℂ} (hχ : χ 1 = -1) (c : ℂ)
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    sumPow χ i * isingOp χ c j * sumPow χ i = (2 : ℂ) • sumPow χ i := by
  rw [sumPow_two]
  exact one_add_mul_one_add_smul_mul_one_add (shiftClock_one_mul_self χ i)
    (shiftClock_one_anticomm hχ i j hij) c

/-! ### The tower -/

/-- Adding a site to an Ising operator. -/
theorem addSite_isingOp (χ : AddChar (ZMod 2) ℂ) (c : ℂ) (i : Fin (n - 1)) :
    addSite (isingOp χ c i) =
      isingOp χ c (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
  rw [isingOp, isingOp, map_add, map_one, map_smul, addSite_shiftClock]

/-- The trace of an operator on the first `n + 1` sites times an Ising operator of the last
generator: only the identity contributes. -/
theorem trace_addSite_mul_isingOp_last (χ : AddChar (ZMod 2) ℂ) (hχ : χ.IsPrimitive) (c : ℂ)
    (X : Module.End ℂ ((Fin (n + 1) → ZMod 2) → ℂ)) :
    LinearMap.trace ℂ _ (addSite X * isingOp χ c (Fin.last n : Fin (n + 1 + 1 - 1))) =
      2 * LinearMap.trace ℂ _ X := by
  rw [isingOp, mul_add, mul_one, mul_smul_comm, map_add, map_smul,
    trace_addSite_mul_shiftClock χ hχ X (by decide), smul_zero, add_zero, trace_addSite,
    Nat.cast_ofNat]

/-! ### Words -/

/-- The product of a braid word in the scaled Ising operators with the coefficients `-i` and `i`
is a scalar times the operator of the word. -/
theorem wordProd_smul_isingOp (χ : AddChar (ZMod 2) ℂ) (k k' : ℂ)
    (w : List (Fin (n - 1) × Bool)) :
    BMWAlgebraB.wordProd (fun i => k • isingOp χ (-Complex.I) i)
        (fun i => k' • isingOp χ Complex.I i) w =
      (w.map fun a => bif a.2 then k else k').prod • isingWord χ w := by
  induction w with
  | nil => simp [BMWAlgebraB.wordProd, isingWord]
  | cons a w ih =>
    unfold BMWAlgebraB.wordProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, isingWord]
    rcases a with ⟨i, _ | _⟩ <;> exact smul_mul_smul_comm _ _ _ _

end BraidRep
