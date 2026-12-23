import Canon.Bridge.Proofs.WRT.StarSurgery.ChainSign
import Canon.Bridge.Proofs.WRT.StarSurgery.GaussKernel
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour

/-!
# The sum over the colours of a chain at a level of `SU(2)`

At the level `k`, with `r = k + 2` and `S j = exp (πi j / r) - exp (-πi j / r)`, the sum over the
colours of a chain with first column `(P, Q)` and corner `R` in its matrix is
`(-√(2r)) ^ ℓ sgn P / √|P| exp (πi σ / 4) exp (πi (R / P - ∑ c) / (2 r))` times the Gauss
kernel of `(|P|, sgn P Q)`, over `S 1 ^ (ℓ + 1)`; `σ` is the sign of the chain, `WRT.chainSign`.

## Main results

* `WRT.suChainValue_two_mul`: the sum over the colours of a chain.
-/

noncomputable section

open Finset Canon Matrix
open Canon.CartanDatum

namespace WRT

variable {r : ℕ}

/-- The kernel of `(1, 0)`. -/
theorem levelKernel_one_zero (r : ℕ) (n : ℤ) :
    levelKernel 1 0 r n = expPiI ((n : ℚ) / r) - expPiI (-(n : ℚ) / r) := by
  simp [levelKernel]

/-- The twisted product of two kernels in the step along a chain is even. -/
theorem twist_mul_levelKernel_neg {p : ℕ} (hp : 0 < p) (hr : 0 < r) (q c n j : ℤ) :
    expPiI ((c : ℚ) * ((-j : ℤ) : ℚ) ^ 2 / (2 * r)) * levelKernel 1 0 r (n * -j) *
        levelKernel p q r (-j) =
      expPiI ((c : ℚ) * (j : ℚ) ^ 2 / (2 * r)) * levelKernel 1 0 r (n * j) *
        levelKernel p q r j := by
  rw [mul_neg, levelKernel_neg 0 one_pos hr, levelKernel_neg q hp hr]
  push_cast
  rw [neg_sq]
  ring

/-- The twisted product of two kernels in the step along a chain has the period `2 r`. -/
theorem twist_mul_levelKernel_periodic {p : ℕ} (hp : 0 < p) (hr : 0 < r) (q c n j : ℤ) :
    expPiI ((c : ℚ) * ((j + 2 * r : ℤ) : ℚ) ^ 2 / (2 * r)) *
          levelKernel 1 0 r (n * (j + 2 * r)) *
        levelKernel p q r (j + 2 * r) =
      expPiI ((c : ℚ) * (j : ℚ) ^ 2 / (2 * r)) * levelKernel 1 0 r (n * j) *
        levelKernel p q r j := by
  rw [levelKernel_add_two_mul q hp hr]
  congr 1
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  simp only [levelKernel_one_zero]
  refine congrArg₂ (· * ·) (expPiI_eq_of_sub (c * j + c * r) ?_)
    (congrArg₂ (· - ·) (expPiI_eq_of_sub n ?_) (expPiI_eq_of_sub (-n) ?_))
  all_goals push_cast; field_simp
  all_goals ring

/-- An even function of period `2 r` with zeros at `0` and `r` sums over a period to twice its sum
over `0 < j < r`. -/
theorem sum_range_two_mul_eq_of_even {f : ℤ → ℂ} (hper : ∀ j, f (j + 2 * r) = f j)
    (heven : ∀ j, f (-j) = f j) (h0 : f 0 = 0) (hr0 : f r = 0) :
    ∑ j ∈ range (2 * r), f j = 2 * ∑ i ∈ range (r - 1), f ((i : ℤ) + 1) := by
  rcases r with _ | s
  · simp
  rw [two_mul (s + 1), sum_range_add, sum_range_succ', Nat.cast_zero, h0, add_zero,
    ← sum_range_reflect (fun x : ℕ => f ((s + 1 + x : ℕ) : ℤ)), sum_range_succ,
    Nat.add_sub_cancel]
  simp only [Nat.sub_self, add_zero, hr0]
  push_cast
  rw [two_mul]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
  rw [← heven ((i : ℤ) + 1), ← hper (-((i : ℤ) + 1))]
  congr 1
  have := mem_range.1 hi
  omega

variable {k : ℕ}

/-- The integer vector of a weight of `SU(2)`. -/
theorem levelVector_two (a : Fin 1 → ℕ) : levelVector a = ![(a 0 : ℤ) + 1, 0] := by
  funext i
  fin_cases i <;> simp [levelVector, TypeA.sect]

/-- The form of `SU(2)`. -/
theorem tracelessForm_two (u v : Fin 2 → ℤ) :
    tracelessForm u v = ((u 0 - u 1 : ℤ) : ℚ) * ((v 0 - v 1 : ℤ) : ℚ) / 2 := by
  simp [tracelessForm, Fin.sum_univ_two]
  ring

/-- The alternating pairing of `SU(2)` is minus the kernel of `(1, 0)`. -/
theorem levelPairing_two (r : ℕ) (u v : Fin 2 → ℤ) :
    levelPairing r u v = -levelKernel 1 0 r ((u 0 - u 1) * (v 0 - v 1)) := by
  rw [levelPairing, show (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    sum_pair (by decide), levelKernel_one_zero]
  simp [tracelessForm_two]
  ring_nf

/-- The kernel of `(1, 0)` at one does not vanish. -/
theorem levelKernel_one_ne_zero (k : ℕ) : levelKernel 1 0 (k + 2) 1 ≠ 0 := by
  have h := levelPairing_staircase_self_ne_zero (m := 1) (k := k)
  simpa [levelPairing_two, staircaseWeight] using h

/-- The quantum dimensions of `SU(2)` at the level. -/
theorem suQuantumDimension_two_mul (a : Fin 1 → ℕ) :
    suQuantumDimension 2 k a * levelKernel 1 0 (k + 2) 1 = levelKernel 1 0 (k + 2) (a 0 + 1) := by
  rw [show suQuantumDimension 2 k a = _ from suQuantumDimension_eq (m := 1) (k := k) a]
  have := levelKernel_one_ne_zero k
  simp [levelPairing_two, levelVector_two, staircaseWeight, this]

/-- The values of the Hopf link of `SU(2)` at the level. -/
theorem suHopfValue_two_mul (a b : Fin 1 → ℕ) :
    suHopfValue 2 k a b * levelKernel 1 0 (k + 2) 1 =
      levelKernel 1 0 (k + 2) ((b 0 + 1) * (a 0 + 1)) := by
  rw [show suHopfValue 2 k a b = _ from suHopfValue_eq (m := 1) (k := k) a b]
  have := levelKernel_one_ne_zero k
  rw [show (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 by decide]
  simp [levelPairing_two, levelVector_two, staircaseWeight]
  rw [show -1 + -(b 0 : ℤ) = -((b 0 : ℤ) + 1) by ring, mul_neg,
    levelKernel_neg 0 one_pos (show 0 < k + 2 by omega), neg_div_neg_eq, div_mul_cancel₀ _ this,
    mul_comm]

/-- The twists of `SU(2)` at the level. -/
theorem suTwistValue_two_zpow (a : Fin 1 → ℕ) (c : ℤ) :
    suTwistValue 2 k a ^ c =
      expPiI ((c : ℚ) * (((a 0 : ℤ) + 1 : ℤ) : ℚ) ^ 2 / (2 * (k + 2 : ℕ))) *
        expPiI (-(c : ℚ) / (2 * (k + 2 : ℕ))) := by
  rw [show suTwistValue 2 k a = _ from suTwistValue_eq (m := 1) (k := k) a,
    ← AddChar.map_zsmul_eq_zpow, ← AddChar.map_add_eq_mul]
  congr 1
  simp [tracelessForm_two, levelVector_two, staircaseWeight]
  field_simp
  ring

/-- The factor of a chain. -/
def chainFactor (r : ℕ) (cs : List ℤ) : ℂ :=
  (-(Real.sqrt (2 * r) : ℂ)) ^ cs.length *
    ((chainMatrix cs 0 0).sign / (Real.sqrt (chainMatrix cs 0 0).natAbs : ℂ)) *
    Complex.exp (Real.pi * Complex.I / 4 * chainSign cs) *
    expPiI (((chainMatrix cs 0 1 : ℚ) / chainMatrix cs 0 0 - (cs.sum : ℤ)) / (2 * r))

/-- The factor of a longer chain. -/
theorem chainFactor_cons (r : ℕ) (c : ℤ) (cs : List ℤ) (hP : chainMatrix cs 0 0 ≠ 0)
    (hP' : chainMatrix (c :: cs) 0 0 ≠ 0) :
    expPiI (-(c : ℚ) / (2 * r)) * chainFactor r cs *
      (-((chainMatrix (c :: cs) 0 0 * chainMatrix cs 0 0).sign : ℂ) *
        (Real.sqrt (2 * r) * Real.sqrt (chainMatrix cs 0 0).natAbs /
          Real.sqrt (chainMatrix (c :: cs) 0 0).natAbs : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 *
          (chainMatrix (c :: cs) 0 0 * chainMatrix cs 0 0).sign) *
        expPiI (-1 / (2 * r * (chainMatrix cs 0 0 * chainMatrix (c :: cs) 0 0 : ℚ)))) =
      chainFactor r (c :: cs) := by
  obtain ⟨h₁, -, h₃, -⟩ := chainMatrix_cons c cs
  have hdet := det_chainMatrix_eq_one cs
  rw [det_fin_two] at hdet
  have hsqrt : ∀ P : ℤ, P ≠ 0 → (Real.sqrt P.natAbs : ℂ) ≠ 0 := fun P hP =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Int.natAbs_pos.2 hP))).ne'
  have he : expPiI (-(c : ℚ) / (2 * r)) *
      expPiI (((chainMatrix cs 0 1 : ℚ) / chainMatrix cs 0 0 - (cs.sum : ℤ)) / (2 * r)) *
        expPiI (-1 / (2 * r * (chainMatrix cs 0 0 * chainMatrix (c :: cs) 0 0 : ℚ))) =
      expPiI (((chainMatrix (c :: cs) 0 1 : ℚ) / chainMatrix (c :: cs) 0 0 -
        ((c :: cs).sum : ℤ)) / (2 * r)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    have hd : (chainMatrix cs 0 0 : ℚ) * chainMatrix cs 1 1 -
        chainMatrix cs 0 1 * chainMatrix cs 1 0 = 1 := by exact_mod_cast hdet
    have hq : (chainMatrix cs 0 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP
    have hq' : ((c : ℚ) * chainMatrix cs 0 0 - chainMatrix cs 1 0) ≠ 0 := by
      exact_mod_cast h₁ ▸ hP'
    rw [h₁, h₃, List.sum_cons]
    push_cast
    have key : ((c : ℚ) * chainMatrix cs 0 1 - chainMatrix cs 1 1) /
        (c * chainMatrix cs 0 0 - chainMatrix cs 1 0) =
          (chainMatrix cs 0 1 : ℚ) / chainMatrix cs 0 0 -
            1 / ((chainMatrix cs 0 0 : ℚ) * (c * chainMatrix cs 0 0 - chainMatrix cs 1 0)) := by
      field_simp
      linear_combination -hd
    rw [key]
    generalize (c : ℚ) * chainMatrix cs 0 0 - chainMatrix cs 1 0 = D
    ring
  have hs : ((chainMatrix (c :: cs) 0 0 * chainMatrix cs 0 0).sign : ℂ) *
      (chainMatrix cs 0 0).sign = ((chainMatrix (c :: cs) 0 0).sign : ℂ) := by
    rw [← Int.cast_mul, Int.sign_mul, mul_assoc, ← Int.sign_mul,
      Int.sign_eq_one_of_pos (mul_self_pos.2 hP), mul_one]
  simp only [chainFactor, List.length_cons, pow_succ, ← he]
  rw [chainSign, Int.cast_add, mul_add, Complex.exp_add, ← hs]
  have := hsqrt _ hP
  have := hsqrt _ hP'
  field_simp

/-- One step along a chain, on the colours of the level. -/
theorem sum_range_twist_mul_levelKernel {p : ℕ} (hp : 0 < p) (q c : ℤ) (hP : c * p - q ≠ 0)
    (n : ℤ) :
    ∑ i ∈ range (k + 1),
      expPiI ((c : ℚ) * (((i : ℤ) + 1 : ℤ) : ℚ) ^ 2 / (2 * (k + 2 : ℕ))) *
        levelKernel 1 0 (k + 2) (n * ((i : ℤ) + 1)) * levelKernel p q (k + 2) ((i : ℤ) + 1) =
      -((c * p - q).sign : ℂ) *
        (Real.sqrt (2 * (k + 2 : ℕ)) * Real.sqrt p / Real.sqrt (c * p - q).natAbs : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * (c * p - q).sign) *
        expPiI (-1 / (2 * p * (k + 2 : ℕ) * ((c * p - q : ℤ) : ℚ))) *
        levelKernel (c * p - q).natAbs ((c * p - q).sign * p) (k + 2) n := by
  set r := k + 2 with hr
  have hr0 : 0 < r := by omega
  have hzero : ∀ j : ℤ, levelKernel p q r (-j) = levelKernel p q r j →
      levelKernel p q r j = 0 := fun j h => by
    rw [levelKernel_neg q hp hr0] at h
    linear_combination (-1 / 2 : ℂ) * h
  have h := sum_range_two_mul_eq_of_even
    (f := fun j => expPiI ((c : ℚ) * (j : ℚ) ^ 2 / (2 * r)) * levelKernel 1 0 r (n * j) *
      levelKernel p q r j)
    (twist_mul_levelKernel_periodic hp hr0 q c n) (twist_mul_levelKernel_neg hp hr0 q c n)
    (by rw [hzero 0 (by simp), mul_zero])
    (by rw [hzero r (by
      rw [← levelKernel_add_two_mul q hp hr0 (-(r : ℤ))]; congr 1; ring), mul_zero])
  rw [show r - 1 = k + 1 by omega] at h
  have hstep := sum_twist_mul_levelKernel q hp hr0 c hP n
  have hl : ∑ j ∈ range (2 * r), expPiI ((c : ℚ) * ((j : ℤ) : ℚ) ^ 2 / (2 * r)) *
      levelKernel 1 0 r (n * j) * levelKernel p q r j = _ :=
    Eq.trans (sum_congr rfl fun j _ => by rw [levelKernel_one_zero]; push_cast; rfl) hstep
  rw [hl, Nat.cast_mul, ← mul_assoc (2 : ℝ) (p : ℝ), mul_right_comm (2 : ℝ) (p : ℝ),
    Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_mul (by positivity)] at h
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) (h.symm.trans ?_)
  push_cast
  ring

/-- **The sum over the colours of a chain.** -/
theorem suChainValue_two_mul (cs : List ℤ) (ht : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0)
    (b : Fin 1 → ℕ) :
    suChainValue 2 k cs b * levelKernel 1 0 (k + 2) 1 ^ (cs.length + 1) =
      chainFactor (k + 2) cs * levelKernel (chainMatrix cs 0 0).natAbs
        ((chainMatrix cs 0 0).sign * chainMatrix cs 1 0) (k + 2) ((b 0 : ℤ) + 1) := by
  induction cs generalizing b with
  | nil => simp [suChainValue, suQuantumDimension_two_mul, chainFactor, chainSign, chainMatrix]
  | cons c cs ih =>
    have ht' : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0 := fun t h =>
      ht t (h.trans (List.suffix_cons c cs))
    obtain ⟨h₁, h₂, -, -⟩ := chainMatrix_cons c cs
    have hP := ht' cs List.suffix_rfl
    have hP' := ht (c :: cs) List.suffix_rfl
    set r := k + 2 with hr
    set P := chainMatrix cs 0 0 with hPdef
    set Q := chainMatrix cs 1 0
    have hs : c * (P.natAbs : ℤ) - P.sign * Q = P.sign * (c * P - Q) := by
      rw [mul_sub, mul_left_comm, Int.sign_mul_self_eq_natAbs]
    have hne : c * (P.natAbs : ℤ) - P.sign * Q ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (by simp [Int.sign_eq_zero_iff_zero, hP]) (h₁ ▸ hP')
    have hsum := sum_range_twist_mul_levelKernel (k := k) (Int.natAbs_pos.2 hP) (P.sign * Q) c hne
      ((b 0 : ℤ) + 1)
    have e1 : (c * (P.natAbs : ℤ) - P.sign * Q).natAbs = (c * P - Q).natAbs := by
      rw [hs, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hP, one_mul]
    have e2 : (c * (P.natAbs : ℤ) - P.sign * Q).sign = ((c * P - Q) * P).sign := by
      rw [hs, Int.sign_mul, Int.sign_sign, Int.sign_mul, mul_comm]
    have e3 : (c * (P.natAbs : ℤ) - P.sign * Q).sign * P.natAbs = (c * P - Q).sign * P := by
      rw [e2, Int.sign_mul, mul_assoc, ← Int.sign_mul_self_eq_natAbs, ← mul_assoc P.sign,
        ← Int.sign_mul, Int.sign_eq_one_of_pos (mul_self_pos.2 hP), one_mul]
    have e4 : (P.natAbs : ℚ) * ((c * (P.natAbs : ℤ) - P.sign * Q : ℤ) : ℚ) =
        (P : ℚ) * ((c * P - Q : ℤ) : ℚ) := by
      rw [hs, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_mul, mul_left_comm,
        ← mul_assoc,
        Int.sign_mul_natAbs]
    have e5 : 2 * (P.natAbs : ℚ) * (r : ℚ) * ((c * (P.natAbs : ℤ) - P.sign * Q : ℤ) : ℚ) =
        2 * (r : ℚ) * ((P : ℚ) * ((c * P - Q : ℤ) : ℚ)) := by
      rw [← e4]
      ring
    rw [← hr, e3, e1, e2, e5, ← h₁] at hsum
    rw [suChainValue, sum_mul, sum_levelWeights_two, h₂,
      ← chainFactor_cons r c cs hP hP', ← hPdef, mul_assoc, ← hsum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [List.length_cons, pow_succ, suTwistValue_two_zpow]
    calc _ = expPiI ((c : ℚ) * (((i : ℤ) + 1 : ℤ) : ℚ) ^ 2 / (2 * (r : ℕ))) *
          expPiI (-(c : ℚ) / (2 * (r : ℕ))) *
          (suHopfValue 2 k (fun _ => i) b * levelKernel 1 0 r 1) *
          (suChainValue 2 k cs (fun _ => i) * levelKernel 1 0 r 1 ^ (cs.length + 1)) := by
          simp only [hr]
          ring
      _ = _ := by
          rw [suHopfValue_two_mul, ih ht']
          ring

end WRT

end
