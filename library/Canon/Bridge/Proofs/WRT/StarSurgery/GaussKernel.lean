import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LatticeReciprocity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.WeilKernel

/-!
# The Gauss kernels of a chain at a level of `SU(2)`

For `0 < p` the kernel of the pair `(p, q)` at `r` is the function of `n` that sums, over the
residues `x` modulo `p` with `u = n + 2 r x`, the numbers
`exp (-πi q u² / (2 p r)) (exp (πi u / (p r)) - exp (-πi u / (p r)))`.
The reciprocity of Gauss sums in one variable shows that twisting by `exp (πi c j² / (2 r))` and
transforming by `exp (πi n j / r) - exp (-πi n j / r)` carries the kernel of `(p, q)` to that of
`(|P|, sgn P * p)`, `P = c p - q`, with an explicit factor: it is the step along a chain of
unknots in the surgery formula, with the phases kept.

## Main definitions

* `WRT.levelKernel`: the kernel.

## Main results

* `WRT.sum_expPiI_gauss`: reciprocity in one variable.
* `WRT.sum_twist_mul_levelKernel`: one step of a chain.
-/

noncomputable section

open Finset Canon Matrix

namespace WRT

/-- The kernel of the pair `(p, q)` at the level `r`, a function of the integer `n`. -/
def levelKernel (p : ℕ) (q : ℤ) (r : ℕ) (n : ℤ) : ℂ :=
  ∑ x ∈ range p, expPiI (-((q : ℚ) * ((n + 2 * r * x : ℤ) : ℚ) ^ 2) / (2 * p * r)) *
    (expPiI (((n + 2 * r * x : ℤ) : ℚ) / (p * r)) -
      expPiI (-((n + 2 * r * x : ℤ) : ℚ) / (p * r)))

/-! ### Sums of periodic functions -/

section Periodic

variable {M : Type*} [AddCommGroup M] {p : ℕ} {f : ℤ → M}

/-- The sum of a periodic function over a period does not change under a shift by one. -/
theorem sum_range_succ_eq_of_periodic (hf : ∀ n, f (n + p) = f n) :
    ∑ x ∈ range p, f ((x : ℤ) + 1) = ∑ x ∈ range p, f x := by
  have h₁ := sum_range_succ' (fun x : ℕ => f x) p
  have h₂ := sum_range_succ (fun x : ℕ => f x) p
  rw [h₂] at h₁
  have h₀ : f p = f ((0 : ℕ) : ℤ) := by simpa using hf 0
  rw [h₀] at h₁
  simpa using (add_right_cancel h₁).symm

/-- The sum of a periodic function over a period is that of its reflection. -/
theorem sum_range_neg_eq_of_periodic (hf : ∀ n, f (n + p) = f n) :
    ∑ x ∈ range p, f (-(x : ℤ)) = ∑ x ∈ range p, f x := by
  rw [← sum_range_succ_eq_of_periodic hf,
    ← sum_range_reflect (fun x : ℕ => f ((x : ℤ) + 1)) p]
  refine sum_congr rfl fun x hx => ?_
  rw [← hf (-(x : ℤ))]
  congr 1
  have := mem_range.1 hx
  omega

/-- A sum over a product period is a double sum. -/
theorem sum_range_mul_split (g : ℤ → M) (p N : ℕ) :
    ∑ u ∈ range (p * N), g u = ∑ j ∈ range N, ∑ x ∈ range p, g ((j : ℤ) + N * x) := by
  rw [sum_comm]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf

end Periodic

/-! ### Reciprocity in one variable -/

/-- The pairing of the Gram matrix of the roots of rank one. -/
theorem dualPairing_rootGram_one (y z : Fin 1 → ℤ) :
    dualPairing (rootGram 1) y z = (y 0 : ℚ) * z 0 / 2 := by
  have hdet : (rootGram 1).det ≠ 0 := by rw [det_rootGram]; norm_num
  have hz : (2 : ℤ) • z = rootGram 1 *ᵥ z := by
    funext i
    simp [rootGram, mulVec, dotProduct, Subsingleton.elim i 0]
  have h := dualPairing_mulVec_right hdet y z
  rw [← hz, dualPairing_smul_right] at h
  simp [dotProduct] at h
  linarith

/-- **Reciprocity of Gauss sums in one variable.** -/
theorem sum_expPiI_gauss {P : ℤ} (hP : P ≠ 0) {N : ℕ} (hN : 0 < N) (b : ℤ) :
    ∑ u ∈ range (2 * N), expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * b * u) / (2 * N)) =
      (Real.sqrt (2 * N / P.natAbs) : ℂ) * Complex.exp (Real.pi * Complex.I / 4 * P.sign) *
        ∑ x ∈ range P.natAbs,
          expPiI (-(((b + 2 * N * x : ℤ) : ℚ) ^ 2) / (2 * P * N)) := by
  have hdet : (rootGram 1).det ≠ 0 := by rw [det_rootGram]; norm_num
  have hδ : (rootGram 1).det.natAbs = 2 := by rw [det_rootGram]; rfl
  have key := sum_expPiI_reciprocity (isEven_rootGram (m := 1)) hdet hP hN.ne' (fun _ => b)
  rw [hδ, signature_rootGram, Fintype.card_fin] at key
  simp only [dualPairing_rootGram_one] at key
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (2 * N))).symm,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin P.natAbs)).symm] at key
  rw [Finset.sum_range, Finset.sum_range]
  have hs : ((Real.sqrt (2 * N / P.natAbs) : ℝ) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt ((N : ℝ) / P.natAbs) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num), mul_div_assoc]
  rw [hs]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  refine Eq.trans ?_ ((key.trans ?_))
  · push_cast
    refine congrArg _ (sum_congr rfl fun u _ => congrArg _ ?_)
    simp
    ring
  · push_cast
    simp only [pow_one, mul_assoc]
    congr 1
    congr 1
    congr 1
    simp only [mul_one, ← mul_assoc]
    refine congrArg _ (sum_congr rfl fun x _ => congrArg _ ?_)
    simp [rootGram, mulVec, dotProduct]
    field_simp

/-! ### The step along a chain -/

variable {p r : ℕ} (q : ℤ)

/-- The terms of the kernel repeat with the period `2 r p` in the variable. -/
theorem levelKernel_term_periodic (hp : 0 < p) (hr : 0 < r) (u : ℤ) :
    expPiI (-((q : ℚ) * ((u + 2 * (r * p : ℕ) : ℤ) : ℚ) ^ 2) / (2 * p * r)) *
        (expPiI (((u + 2 * (r * p : ℕ) : ℤ) : ℚ) / (p * r)) -
          expPiI (-((u + 2 * (r * p : ℕ) : ℤ) : ℚ) / (p * r))) =
      expPiI (-((q : ℚ) * (u : ℚ) ^ 2) / (2 * p * r)) *
        (expPiI ((u : ℚ) / (p * r)) - expPiI (-(u : ℚ) / (p * r))) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  refine congrArg₂ (· * ·) (expPiI_eq_of_sub (-(q * u) - q * r * p) ?_)
    (congrArg₂ (· - ·) (expPiI_eq_of_sub 1 ?_) (expPiI_eq_of_sub (-1) ?_))
  all_goals push_cast; field_simp
  all_goals ring

/-- The summand of the kernel, as a function of the variable. -/
theorem levelKernel_term_reflect (n : ℤ) (x : ℤ) (u : ℚ)
    (h : ((-n + 2 * r * x : ℤ) : ℚ) = -u) :
    expPiI (-((q : ℚ) * ((-n + 2 * r * x : ℤ) : ℚ) ^ 2) / (2 * p * r)) *
        (expPiI (((-n + 2 * r * x : ℤ) : ℚ) / (p * r)) -
          expPiI (-((-n + 2 * r * x : ℤ) : ℚ) / (p * r))) =
      -(expPiI (-((q : ℚ) * u ^ 2) / (2 * p * r)) *
        (expPiI (u / (p * r)) - expPiI (-u / (p * r)))) := by
  rw [h, neg_sq, neg_neg]
  ring

/-- The kernel is an odd function. -/
theorem levelKernel_neg (hp : 0 < p) (hr : 0 < r) (n : ℤ) :
    levelKernel p q r (-n) = -levelKernel p q r n := by
  rw [levelKernel, levelKernel, ← sum_neg_distrib,
    ← sum_range_neg_eq_of_periodic (p := p)
      (f := fun x : ℤ =>
        expPiI (-((q : ℚ) * ((-n + 2 * r * x : ℤ) : ℚ) ^ 2) / (2 * p * r)) *
        (expPiI (((-n + 2 * r * x : ℤ) : ℚ) / (p * r)) -
          expPiI (-((-n + 2 * r * x : ℤ) : ℚ) / (p * r)))) fun x => by
      have := levelKernel_term_periodic q hp hr (-n + 2 * r * x)
      convert this using 5 <;> push_cast <;> ring]
  refine sum_congr rfl fun x _ => ?_
  exact levelKernel_term_reflect q n _ _ (by push_cast; ring)

/-- The kernel has the period `2 r`. -/
theorem levelKernel_add_two_mul (hp : 0 < p) (hr : 0 < r) (n : ℤ) :
    levelKernel p q r (n + 2 * r) = levelKernel p q r n := by
  have h := sum_range_succ_eq_of_periodic (p := p)
    (f := fun x : ℤ => expPiI (-((q : ℚ) * ((n + 2 * r * x : ℤ) : ℚ) ^ 2) / (2 * p * r)) *
      (expPiI (((n + 2 * r * x : ℤ) : ℚ) / (p * r)) -
        expPiI (-((n + 2 * r * x : ℤ) : ℚ) / (p * r)))) fun x => by
    have := levelKernel_term_periodic q hp hr (n + 2 * r * x)
    convert this using 5 <;> push_cast <;> ring
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  rw [show n + 2 * (r : ℤ) + 2 * r * (x : ℤ) = n + 2 * r * ((x : ℤ) + 1) by ring]

/-- **One step of a chain.** With `P = c p - q`, twisting by `exp (πi c j² / (2 r))` and
transforming over a period carries the kernel of `(p, q)` to a multiple of the kernel of
`(|P|, sgn P * p)`. -/
theorem sum_twist_mul_levelKernel (hp : 0 < p) (hr : 0 < r) (c : ℤ) (hP : c * p - q ≠ 0)
    (n : ℤ) :
    ∑ j ∈ range (2 * r), expPiI ((c : ℚ) * (j : ℚ) ^ 2 / (2 * r)) *
        (expPiI ((n : ℚ) * j / r) - expPiI (-((n : ℚ) * j) / r)) * levelKernel p q r j =
      -2 * ((c * p - q).sign : ℂ) * (Real.sqrt (2 * (p * r : ℕ) / (c * p - q).natAbs) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * (c * p - q).sign) *
        expPiI (-1 / (2 * p * r * ((c * p - q : ℤ) : ℚ))) *
        levelKernel (c * p - q).natAbs ((c * p - q).sign * p) r n := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  set P := c * (p : ℤ) - q with hPdef
  have hP' : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP
  -- the exponential sums with a linear term
  set G : ℤ → ℂ := fun b => ∑ x ∈ range P.natAbs,
    expPiI (-(((b + 2 * (p * r : ℕ) * x : ℤ) : ℚ) ^ 2) / (2 * P * (p * r : ℕ))) with hG
  set K : ℂ := (Real.sqrt (2 * (p * r : ℕ) / P.natAbs) : ℂ) *
    Complex.exp (Real.pi * Complex.I / 4 * P.sign) with hK
  have hgauss : ∀ b : ℤ, ∑ u ∈ range (p * (2 * r)),
      expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * b * u) / (2 * (p * r : ℕ))) =
        K * G b := fun b => by
    rw [show p * (2 * r) = 2 * (p * r) by ring]
    exact sum_expPiI_gauss hP (Nat.mul_pos hp hr) b
  have hGneg : ∀ b : ℤ, G (-b) = G b := fun b => by
    simp only [hG]
    rw [← sum_range_neg_eq_of_periodic (p := P.natAbs) (f := fun x : ℤ =>
      expPiI (-(((b + 2 * (p * r : ℕ) * x : ℤ) : ℚ) ^ 2) / (2 * P * (p * r : ℕ)))) 
        fun x => ?_]
    · refine sum_congr rfl fun x _ => congrArg _ ?_
      push_cast
      ring
    · obtain hs | hs := le_or_gt 0 P
      · have e : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg hs
        refine expPiI_eq_of_sub (-(b + 2 * (p * r : ℕ) * x) - (p * r : ℕ) * P) ?_
        rw [e]; push_cast; field_simp; ring
      · have e : (P.natAbs : ℤ) = -P := by omega
        refine expPiI_eq_of_sub (b + 2 * (p * r : ℕ) * x - (p * r : ℕ) * P) ?_
        rw [e]; push_cast; field_simp; ring
  -- the sum over the long period
  set T : ℤ → ℂ := fun u => expPiI ((c : ℚ) * (u : ℚ) ^ 2 / (2 * r)) *
      (expPiI ((n : ℚ) * u / r) - expPiI (-((n : ℚ) * u) / r)) *
      (expPiI (-((q : ℚ) * (u : ℚ) ^ 2) / (2 * p * r)) *
        (expPiI ((u : ℚ) / (p * r)) - expPiI (-(u : ℚ) / (p * r)))) with hT
  have hlong : ∑ j ∈ range (2 * r), expPiI ((c : ℚ) * (j : ℚ) ^ 2 / (2 * r)) *
        (expPiI ((n : ℚ) * j / r) - expPiI (-((n : ℚ) * j) / r)) * levelKernel p q r j =
      ∑ u ∈ range (p * (2 * r)), T u := by
    rw [sum_range_mul_split T p (2 * r)]
    refine sum_congr rfl fun j _ => ?_
    rw [levelKernel, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hT]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (expPiI_eq_of_sub
      (-(c * j * x) - c * r * x * x) ?_)
      (congrArg₂ (· - ·) (expPiI_eq_of_sub (-(n * x)) ?_) (expPiI_eq_of_sub (n * x) ?_))) ?_
    · push_cast; field_simp; ring
    · push_cast; field_simp; ring
    · push_cast; field_simp; ring
    · push_cast; rfl
  have hexp : ∀ u : ℕ, T u =
      expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * ((n * p + 1 : ℤ) : ℚ) * u) /
        (2 * (p * r : ℕ))) +
      expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * ((-(n * p + 1) : ℤ) : ℚ) * u) /
        (2 * (p * r : ℕ))) -
      (expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * ((n * p - 1 : ℤ) : ℚ) * u) /
        (2 * (p * r : ℕ))) +
      expPiI (((P : ℚ) * (u : ℚ) ^ 2 + 2 * ((-(n * p - 1) : ℤ) : ℚ) * u) /
        (2 * (p * r : ℕ)))) := by
    intro u
    simp only [hT, mul_sub, sub_mul, ← AddChar.map_add_eq_mul]
    rw [show ∀ a b c d : ℂ, a - b - (c - d) = a + d - (c + b) from fun a b c d => by ring]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
    all_goals
      congr 1
      simp only [hPdef]
      push_cast
      field_simp
      ring
  rw [hlong, sum_congr rfl fun u _ => hexp u, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    hgauss, hgauss, hgauss, hgauss, hGneg, hGneg]
  calc K * G (n * p + 1) + K * G (n * p + 1) - (K * G (n * p - 1) + K * G (n * p - 1))
      = 2 * K * (G (n * p + 1) - G (n * p - 1)) := by ring
    _ = _ := ?_
  simp only [hG, ← sum_sub_distrib, mul_sum, hK, levelKernel]
  refine sum_congr rfl fun x _ => ?_
  set e₀ := expPiI (-1 / (2 * p * r * (P : ℚ)))
  set u := ((n + 2 * r * x : ℤ) : ℚ) with hu
  set A := expPiI (-((p : ℚ) * u ^ 2) / (2 * P * r)) with hA
  have h1 : expPiI (-(((n * p + 1 + 2 * (p * r : ℕ) * x : ℤ) : ℚ) ^ 2) /
      (2 * P * (p * r : ℕ))) =
      e₀ * A * expPiI (-u / (P * r)) := by
    simp only [e₀, hA, ← AddChar.map_add_eq_mul, hu]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : expPiI (-(((n * p - 1 + 2 * (p * r : ℕ) * x : ℤ) : ℚ) ^ 2) /
      (2 * P * (p * r : ℕ))) =
      e₀ * A * expPiI (u / (P * r)) := by
    simp only [e₀, hA, ← AddChar.map_add_eq_mul, hu]
    congr 1
    push_cast
    field_simp
    ring
  rw [h1, h2]
  obtain hs | hs := lt_or_gt_of_ne hP
  · have e : ((P.natAbs : ℕ) : ℚ) = -(P : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_neg hs]; push_cast; ring
    rw [Int.sign_eq_neg_one_of_neg hs, e]
    simp only [hA]
    rw [show -(((-1 * (p : ℤ) : ℤ) : ℚ) * u ^ 2) / (2 * -(P : ℚ) * r) =
        -((p : ℚ) * u ^ 2) / (2 * P * r) by push_cast; field_simp,
      show u / (-(P : ℚ) * r) = -u / (P * r) by field_simp,
      show -u / (-(P : ℚ) * r) = u / (P * r) by field_simp]
    push_cast
    ring
  · have e : ((P.natAbs : ℕ) : ℚ) = (P : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_pos hs]
    rw [Int.sign_eq_one_of_pos hs, e]
    simp only [hA]
    push_cast
    rw [one_mul]
    ring

end WRT

end
