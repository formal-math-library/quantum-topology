import Canon.CyclicExpansion.Proofs.Existence.WindingLift
import Canon.CyclicExpansion.Proofs.StateSum

/-!
# Exponential functions of a colour

Functions of a unit `A` and a colour `s` that are integer combinations of the monomials
`A ^ (α + 2 m s)`. They are closed under products and shifts of the colour, and the odd part of one
of them is the bracket `A ^ (2s) - A ^ (-2s)` times another one, which is even in the colour. The
quantum dimension of a colour is that bracket up to sign and normalisation.

## Main definitions

* `Canon.ColourExponential.exponentials`: the combinations.

## Main results

* `Canon.ColourExponential.exists_sub_neg_eq`: the odd part.
* `Canon.ColourExponential.quantumDim_mul`: the quantum dimension in terms of the bracket.
-/

noncomputable section

open Set
open scoped LaurentPolynomial

namespace Canon.ColourExponential

/-- The bracket `A ^ (2s) - A ^ (-2s)`. -/
def bracket (A : ℂˣ) (s : ℤ) : ℂ := ((A ^ (2 * s) : ℂˣ) : ℂ) - ((A ^ (-(2 * s)) : ℂˣ) : ℂ)

theorem stateFactor_eq_inv (A : ℂˣ) (s : ℤ) :
    CyclicExpansion.stateFactor A s = (bracket A s)⁻¹ := by
  rw [CyclicExpansion.stateFactor, Ring.inverse_eq_inv', bracket]

theorem bracket_neg (A : ℂˣ) (s : ℤ) : bracket A (-s) = -bracket A s := by
  simp only [bracket, mul_neg, neg_neg, neg_sub]

/-- The monomial `A ^ (α + 2 m s)`. -/
def exponential (α m : ℤ) : ℂˣ → ℤ → ℂ := fun A s => ((A ^ (α + 2 * m * s) : ℂˣ) : ℂ)

/-- The integer combinations of monomials. -/
def exponentials : Submodule ℤ (ℂˣ → ℤ → ℂ) :=
  Submodule.span ℤ (range fun p : ℤ × ℤ => exponential p.1 p.2)

theorem exponential_mem (α m : ℤ) : exponential α m ∈ exponentials :=
  Submodule.subset_span ⟨(α, m), rfl⟩

theorem exponential_mul (α m α' m' : ℤ) :
    exponential α m * exponential α' m' = exponential (α + α') (m + m') := by
  funext A s
  simp only [Pi.mul_apply, exponential, ← Units.val_mul, ← zpow_add]
  congr 2
  ring

theorem one_mem : (1 : ℂˣ → ℤ → ℂ) ∈ exponentials := by
  rw [show (1 : ℂˣ → ℤ → ℂ) = exponential 0 0 from by
    funext A s
    simp [exponential]]
  exact exponential_mem 0 0

theorem mul_mem {f g : ℂˣ → ℤ → ℂ} (hf : f ∈ exponentials) (hg : g ∈ exponentials) :
    f * g ∈ exponentials := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q, rfl⟩ := hg
      beta_reduce
      rw [exponential_mul]
      exact exponential_mem _ _
    | zero => simp
    | add g g' _ _ h h' => simpa only [mul_add] using add_mem h h'
    | smul c g _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h
  | zero => simp
  | add f f' _ _ h h' => simpa only [add_mul] using add_mem h h'
  | smul c f _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h

theorem prod_mem {ι : Type*} (s : Finset ι) {f : ι → ℂˣ → ℤ → ℂ}
    (h : ∀ i ∈ s, f i ∈ exponentials) : ∏ i ∈ s, f i ∈ exponentials := by
  induction s using Finset.cons_induction with
  | empty => simpa using one_mem
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact mul_mem (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem shift_mem {f : ℂˣ → ℤ → ℂ} (hf : f ∈ exponentials) (d : ℤ) :
    (fun A s => f A (s + d)) ∈ exponentials := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    convert exponential_mem (p.1 + 2 * p.2 * d) p.2 using 1
    funext A s
    simp only [exponential]
    congr 2
    ring
  | zero => exact exponentials.zero_mem
  | add f f' _ _ h h' => exact add_mem h h'
  | smul c f _ h => exact Submodule.smul_mem _ c h

/-- A combination has period `2 r` at a root of order `4 r`. -/
theorem apply_add_period {f : ℂˣ → ℤ → ℂ} (hf : f ∈ exponentials) {A : ℂˣ} {r : ℕ}
    (hA : A ^ (4 * r) = 1) (s : ℤ) : f A (s + 2 * r) = f A s := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    simp only [exponential]
    rw [show p.1 + 2 * p.2 * (s + 2 * (r : ℤ)) = p.1 + 2 * p.2 * s + ((4 * r : ℕ) : ℤ) * p.2 by
      push_cast; ring, zpow_add, zpow_mul, zpow_natCast, hA, one_zpow, mul_one]
  | zero => rfl
  | add f f' _ _ h h' => simp only [Pi.add_apply, h, h']
  | smul c f _ h => simp only [Pi.smul_apply, h]

/-- The bracket of a multiple is the bracket times an even combination. -/
theorem exists_exponential_sub_neg (α m : ℤ) : ∃ q ∈ exponentials, (∀ A s, q A (-s) = q A s) ∧
    ∀ A s, exponential α m A s - exponential α m A (-s) = bracket A s * q A s := by
  suffices key : ∀ k : ℕ, ∀ α : ℤ, ∃ q ∈ exponentials, (∀ A s, q A (-s) = q A s) ∧
      ∀ A s, exponential α k A s - exponential α k A (-s) = bracket A s * q A s by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact key k α
    · obtain ⟨q, hq, he, hs⟩ := key k α
      refine ⟨-q, neg_mem hq, fun A s => by simp [he], fun A s => ?_⟩
      have h : ∀ t, exponential α (-(k : ℤ)) A t = exponential α k A (-t) := fun t => by
        simp only [exponential]
        congr 2
        ring
      rw [h, h, neg_neg]
      simp only [Pi.neg_apply]
      linear_combination -(hs A s)
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    exact fun α => ⟨0, exponentials.zero_mem, fun A s => rfl, fun A s => by simp [exponential]⟩
  | one =>
    refine fun α => ⟨exponential α 0, exponential_mem α 0, fun A s => by simp [exponential],
      fun A s => ?_⟩
    simp only [exponential, bracket, sub_mul, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf
  | more k ih _ =>
    intro α
    obtain ⟨q, hq, he, hs⟩ := ih α
    refine ⟨q + exponential α (k + 1 : ℕ) + exponential α (-(k + 1 : ℕ) : ℤ),
      add_mem (add_mem hq (exponential_mem _ _)) (exponential_mem _ _), fun A s => ?_,
      fun A s => ?_⟩
    · simp only [Pi.add_apply, he, exponential]
      rw [add_assoc, add_assoc, add_comm (((A ^ (α + 2 * ((k + 1 : ℕ) : ℤ) * -s)) : ℂˣ) : ℂ)]
      congr 3 <;> ring_nf
    · simp only [Pi.add_apply]
      rw [mul_add, mul_add, ← hs A s]
      simp only [exponential, bracket, sub_mul, ← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf

/-- The odd part of a combination is the bracket times an even combination. -/
theorem exists_sub_neg_eq {g : ℂˣ → ℤ → ℂ} (hg : g ∈ exponentials) :
    ∃ q ∈ exponentials, (∀ A s, q A (-s) = q A s) ∧
      ∀ A s, g A s - g A (-s) = bracket A s * q A s := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p, rfl⟩ := hg
    exact exists_exponential_sub_neg p.1 p.2
  | zero => exact ⟨0, exponentials.zero_mem, fun A s => rfl, fun A s => by simp⟩
  | add g g' _ _ h h' =>
    obtain ⟨q, hq, he, hs⟩ := h
    obtain ⟨q', hq', he', hs'⟩ := h'
    exact ⟨q + q', add_mem hq hq', fun A s => by simp [he, he'], fun A s => by
      simp only [Pi.add_apply]
      linear_combination hs A s + hs' A s⟩
  | smul c g _ h =>
    obtain ⟨q, hq, he, hs⟩ := h
    exact ⟨c • q, Submodule.smul_mem _ c hq, fun A s => by simp [he], fun A s => by
      simp only [Pi.smul_apply, zsmul_eq_mul]
      linear_combination (c : ℂ) * hs A s⟩

section Level

variable {A : ℂˣ} {r : ℕ}

/-- `A ^ (2r) = -1` at a root of order `4r`. -/
theorem zpow_two_mul_eq (hr : r ≠ 0) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    A ^ (2 * (r : ℤ)) = -1 := by
  have h : IsPrimitiveRoot ((A : ℂ) ^ (2 * r)) 2 := hA.pow (by omega) (by ring)
  ext
  rw [show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val, h.eq_neg_one_of_two_right, Units.val_neg, Units.val_one]

/-- `A ^ (4r) = 1` at a root of order `4r`. -/
theorem pow_four_mul_eq (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) : A ^ (4 * r) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]

theorem bracket_two_mul_sub (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (s : ℤ) :
    bracket A (2 * r - s) = -bracket A s := by
  have h : ∀ k : ℤ, A ^ (2 * (2 * (r : ℤ) * k)) = 1 := fun k => by
    rw [show 2 * (2 * (r : ℤ) * k) = ((4 * r : ℕ) : ℤ) * k by push_cast; ring, zpow_mul,
      zpow_natCast, pow_four_mul_eq hA, one_zpow]
  simp only [bracket, neg_sub]
  rw [show 2 * (2 * (r : ℤ) - s) = 2 * (2 * (r : ℤ) * 1) + -(2 * s) by ring, zpow_add, h, one_mul,
    show -(2 * (2 * (r : ℤ) * 1) + -(2 * s)) = 2 * (2 * (r : ℤ) * -1) + 2 * s by ring, zpow_add,
    h, one_mul]

/-- The bracket vanishes only at the multiples of the level. -/
theorem bracket_ne_zero (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {s : ℤ} (h : ¬(r : ℤ) ∣ s) :
    bracket A s ≠ 0 := fun h0 => by
  refine h ?_
  have h4 : A ^ (4 * s) = 1 := by
    have e := Units.ext (sub_eq_zero.1 h0)
    rw [show 4 * s = 2 * s + 2 * s by ring, zpow_add]
    nth_rw 2 [e]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have hd : ((4 * r : ℕ) : ℤ) ∣ 4 * s :=
    ((IsPrimitiveRoot.coe_units_iff.1 hA).zpow_eq_one_iff_dvd _).1 h4
  push_cast at hd
  exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 hd

/-- The quantum dimension is the bracket over the bracket of the trivial colour, up to sign. -/
theorem quantumDim_mul (A : ℂˣ) (s : ℤ) :
    quantumDim A s * bracket A 1 = ((-1 : ℂˣ) ^ (s - 1) : ℂˣ) * bracket A s := by
  suffices key : ∀ n : ℤ, (Polynomial.Chebyshev.S ℂ n).eval
      (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) * bracket A 1 =
      ((-1 : ℂˣ) ^ n : ℂˣ) * bracket A (n + 1) by
    have := key (s - 1)
    rwa [sub_add_cancel] at this
  have hx : -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) =
      -(((A ^ (2 : ℤ) : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) := by
    simp [zpow_neg]
  have hrec : ∀ n : ℤ, (((A ^ (2 : ℤ) : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * bracket A n =
      bracket A (n + 1) + bracket A (n - 1) := fun n => by
    simp only [bracket, add_mul, mul_sub, ← Units.val_mul, ← zpow_add]
    ring_nf
  have hneg : ∀ n : ℤ, (((-1 : ℂˣ) ^ (n + 1) : ℂˣ) : ℂ) = -(((-1 : ℂˣ) ^ n : ℂˣ) : ℂ) :=
    fun n => by rw [zpow_add_one, mul_neg_one, Units.val_neg]
  intro n
  rw [hx]
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have := hrec 1
    norm_num [bracket] at this ⊢
    linear_combination -this
  | add_two n ih1 ih0 =>
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, sub_mul, mul_assoc, ih1, ih0,
      show (n : ℤ) + 2 = (n : ℤ) + 1 + 1 by ring]
    simp only [hneg]
    have := hrec (n + 1 + 1)
    rw [add_sub_cancel_right] at this
    linear_combination (((-1 : ℂˣ) ^ (n : ℤ) : ℂˣ) : ℂ) * this
  | neg_add_one n ih0 ih1 =>
    have e : Polynomial.Chebyshev.S ℂ (-(n : ℤ) - 1) =
        Polynomial.X * Polynomial.Chebyshev.S ℂ (-n) - Polynomial.Chebyshev.S ℂ (-n + 1) :=
      Polynomial.Chebyshev.S_sub_one ℂ (-n)
    rw [e, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc, ih0,
      ih1, hneg]
    have h := hneg (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    have := hrec (-n + 1)
    rw [add_sub_cancel_right] at this
    rw [show (-(n : ℤ) - 1 + 1) = -(n : ℤ) by ring, h]
    linear_combination (((-1 : ℂˣ) ^ (-(n : ℤ) - 1) : ℂˣ) : ℂ) * this

theorem bracket_one_ne_zero (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    bracket A 1 ≠ 0 :=
  bracket_ne_zero hA fun h => by
    have := Int.le_of_dvd one_pos h
    omega

theorem quantumDim_eq (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (s : ℤ) :
    quantumDim A s = ((-1 : ℂˣ) ^ (s - 1) : ℂˣ) * bracket A s / bracket A 1 :=
  eq_div_of_mul_eq (bracket_one_ne_zero hr hA) (quantumDim_mul A s)

theorem quantumDim_ne_zero (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {s : ℤ}
    (h : ¬(r : ℤ) ∣ s) : quantumDim A s ≠ 0 := by
  rw [quantumDim_eq hr hA]
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) (bracket_ne_zero hA h))
    (bracket_one_ne_zero hr hA)

end Level

end Canon.ColourExponential

end
