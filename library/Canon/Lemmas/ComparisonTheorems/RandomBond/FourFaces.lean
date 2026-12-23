import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation

/-!
# The random-bond Ising model on the torus with four faces

On the `2 × 2` torus the sum of the correlations of all pairs of spins is a sum over `2 ^ 8` choices
of the bonds and `2 ^ 4` configurations of the spins. If the factor `exp (2 * β)` of a bond is a
natural number, the sum is rational, and the kernel can compute it.

## Main result

* `ComparisonTheorems.RandomBond.FourFaces.sum_correlation_eq`: the sum as a rational number.
-/

namespace ComparisonTheorems.RandomBond.FourFaces

open ToricCode FurtherNotions.ToricCode

/-- A number modulo two as a natural number. -/
def bit (a : ZMod 2) : ℕ := (show Fin 2 from a).val

/-- Whether a bond is violated: `1` if the bond and its two spins have the product `-1`. -/
def violated (a b c : ZMod 2) : ℕ := (bit a + bit b + bit c) % 2

/-- The number of violated bonds. -/
def violations (c : ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) (x : ZMod 2 × ZMod 2 → ZMod 2) : ℕ :=
  violated (c (0, 0, 0)) (x (0, 0)) (x (0, 1)) + violated (c (0, 0, 1)) (x (0, 0)) (x (1, 0)) +
  (violated (c (0, 1, 0)) (x (0, 1)) (x (0, 0)) + violated (c (0, 1, 1)) (x (0, 1)) (x (1, 1))) +
  (violated (c (1, 0, 0)) (x (1, 0)) (x (1, 1)) + violated (c (1, 0, 1)) (x (1, 0)) (x (0, 0)) +
  (violated (c (1, 1, 0)) (x (1, 1)) (x (1, 0)) + violated (c (1, 1, 1)) (x (1, 1)) (x (0, 1))))

/-- The number of spins that are down. -/
def down (x : ZMod 2 × ZMod 2 → ZMod 2) : ℕ :=
  bit (x (0, 0)) + bit (x (0, 1)) + (bit (x (1, 0)) + bit (x (1, 1)))

/-- The number of negative bonds. -/
def negatives (c : ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) : ℕ :=
  bit (c (0, 0, 0)) + bit (c (0, 0, 1)) + (bit (c (0, 1, 0)) + bit (c (0, 1, 1))) +
  (bit (c (1, 0, 0)) + bit (c (1, 0, 1)) + (bit (c (1, 1, 0)) + bit (c (1, 1, 1))))

/-- The probability of the bonds, if a bond is negative with probability `1 / (B + 1)`. -/
theorem bernoulliWeight_eq (B : ℕ) (c : ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) :
    bernoulliWeight (1 / (B + 1)) c = (((B ^ (8 - negatives c) : ℕ) / (B + 1) ^ 8 : ℚ) : ℝ) := by
  have hB : (B : ℝ) + 1 ≠ 0 := by positivity
  have h : ∀ a : ZMod 2, (if a = 0 then 1 - 1 / ((B : ℝ) + 1) else 1 / (B + 1)) =
      (B : ℝ) ^ (1 - bit a) / (B + 1) := fun a => by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · rw [if_pos rfl, show bit 0 = 0 from rfl]
      field_simp
      ring
    · rw [if_neg one_ne_zero, show bit 1 = 1 from rfl]
      simp
  have h8 : ∑ e, (1 - bit (c e)) = 8 - negatives c := by
    have h1 : ∀ e, (1 - bit (c e)) + bit (c e) = 1 := fun e =>
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (show Fin 2 from c e).isLt)
    have h2 : ∑ e, bit (c e) = negatives c := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rfl
    have h3 : ∑ e, ((1 - bit (c e)) + bit (c e)) = 8 := by simp [h1]
    rw [Finset.sum_add_distrib, h2] at h3
    omega
  rw [bernoulliWeight, Finset.prod_congr rfl fun e _ => h (c e), Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, h8, Finset.prod_const]
  simp

/-- The energy counts the violated bonds. -/
theorem sum_bonds_eq (c : ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) (x : ZMod 2 × ZMod 2 → ZMod 2) :
    ∑ e, (((bondSigns 2 c e * spinEquiv x (edgeFaces 2 e).1 * spinEquiv x (edgeFaces 2 e).2 : ℤˣ) :
      ℤ) : ℝ) = 8 - 2 * (violations c x : ℝ) := by
  have h : ∀ a u v : ZMod 2,
      (((sgn a * sgn u * sgn v : ℤˣ) : ℤ)) = 1 - 2 * (violated a u v : ℤ) := by
    decide
  have h' : ∀ e, (((bondSigns 2 c e * spinEquiv x (edgeFaces 2 e).1 *
      spinEquiv x (edgeFaces 2 e).2 : ℤˣ) : ℤ) : ℝ) =
        1 - 2 * (violated (c e) (x (edgeFaces 2 e).1) (x (edgeFaces 2 e).2) : ℝ) := fun e => by
    have := congrArg (fun n : ℤ => (n : ℝ)) (h (c e) (x (edgeFaces 2 e).1) (x (edgeFaces 2 e).2))
    push_cast at this
    exact_mod_cast this
  simp only [h', Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [show ∑ e, violated (c e) (x (edgeFaces 2 e).1) (x (edgeFaces 2 e).2) = violations c x from ?_]
  · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rfl

/-- The Boltzmann factor of a configuration, up to a constant. -/
theorem exp_eq {β : ℝ} {B : ℕ} (hβ : Real.exp (2 * β) = B)
    (c : ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) (x : ZMod 2 × ZMod 2 → ZMod 2) :
    Real.exp (β * ∑ e, (((bondSigns 2 c e * spinEquiv x (edgeFaces 2 e).1 *
      spinEquiv x (edgeFaces 2 e).2 : ℤˣ) : ℤ) : ℝ)) =
        Real.exp (-8 * β) * ((B ^ (8 - violations c x) : ℕ) : ℝ) := by
  have hle : violations c x ≤ 8 := by
    have h' : ∀ e u v, violated (c e) (x u) (x v) ≤ 1 := fun e u v =>
      Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
    unfold violations
    linarith [h' (0, 0, 0) (0, 0) (0, 1), h' (0, 0, 1) (0, 0) (1, 0), h' (0, 1, 0) (0, 1) (0, 0),
      h' (0, 1, 1) (0, 1) (1, 1), h' (1, 0, 0) (1, 0) (1, 1), h' (1, 0, 1) (1, 0) (0, 0),
      h' (1, 1, 0) (1, 1) (1, 0), h' (1, 1, 1) (1, 1) (0, 1)]
  rw [sum_bonds_eq, Nat.cast_pow, ← hβ, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hle]
  congr 1
  push_cast
  ring

/-- The square of the sum of the four spins. -/
theorem sum_spin_sq (x : ZMod 2 × ZMod 2 → ZMod 2) : (∑ i, ((spinEquiv x i : ℤ) : ℝ)) ^ 2 =
    (((2 * (down x - 2) + 2 * (2 - down x)) ^ 2 : ℕ) : ℝ) := by
  have h : ∀ a b c d : ZMod 2, ((sgn a : ℤ) + (sgn b : ℤ) + ((sgn c : ℤ) + (sgn d : ℤ))) ^ 2 =
      ((2 * (bit a + bit b + (bit c + bit d) - 2) +
        2 * (2 - (bit a + bit b + (bit c + bit d)))) ^ 2 : ℕ) := by
    decide
  have h2 : ∀ f : ZMod 2 → ℤ, ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two
  have h' : ∑ i, (spinEquiv x i : ℤ) = (sgn (x (0, 0)) : ℤ) + (sgn (x (0, 1)) : ℤ) +
      ((sgn (x (1, 0)) : ℤ) + (sgn (x (1, 1)) : ℤ)) := by
    rw [Fintype.sum_prod_type, h2, h2, h2]
    rfl
  rw [← Int.cast_sum, h', ← Int.cast_pow, h]
  rfl

/-- **The correlations of the four spins.** For a coupling whose factor `exp (2 * β)` is a natural
number, the sum over all pairs of spins of their correlations, averaged over the bonds with rational
weights `w`, is rational. The map `t` may change the bonds. -/
theorem sum_correlation_eq {β : ℝ} {B : ℕ} (hβ : Real.exp (2 * β) = B)
    (w : (ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) → ℚ)
    (t : (ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) → ZMod 2 × ZMod 2 × Fin 2 → ZMod 2) :
    ∑ i, ∑ j, ∑ c, (w c : ℝ) * ((∑ σ : ZMod 2 × ZMod 2 → ℤˣ, (((σ i * σ j : ℤˣ) : ℤ) : ℝ) *
        Real.exp (β * ∑ e, (((bondSigns 2 (t c) e * σ (edgeFaces 2 e).1 *
          σ (edgeFaces 2 e).2 : ℤˣ) : ℤ) : ℝ))) / randomBondPartition 2 β (bondSigns 2 (t c))) =
      ((∑ c, w c * ((∑ x : ZMod 2 × ZMod 2 → ZMod 2,
        (2 * (down x - 2) + 2 * (2 - down x)) ^ 2 * B ^ (8 - violations (t c) x) : ℕ) /
          (∑ x : ZMod 2 × ZMod 2 → ZMod 2, B ^ (8 - violations (t c) x) : ℕ)) : ℚ) : ℝ) := by
  have hE : Real.exp (-8 * β) ≠ 0 := (Real.exp_pos _).ne'
  have hrow : ∀ c, ∑ i, ∑ j, (∑ σ : ZMod 2 × ZMod 2 → ℤˣ, (((σ i * σ j : ℤˣ) : ℤ) : ℝ) *
        Real.exp (β * ∑ e, (((bondSigns 2 c e * σ (edgeFaces 2 e).1 * σ (edgeFaces 2 e).2 : ℤˣ) :
          ℤ) : ℝ))) / randomBondPartition 2 β (bondSigns 2 c) =
      ((∑ x : ZMod 2 × ZMod 2 → ZMod 2,
        (2 * (down x - 2) + 2 * (2 - down x)) ^ 2 * B ^ (8 - violations c x) : ℕ) : ℝ) /
          ((∑ x : ZMod 2 × ZMod 2 → ZMod 2, B ^ (8 - violations c x) : ℕ) : ℝ) := fun c => by
    have hnum : ∑ i, ∑ j, ∑ σ : ZMod 2 × ZMod 2 → ℤˣ, (((σ i * σ j : ℤˣ) : ℤ) : ℝ) *
        Real.exp (β * ∑ e, (((bondSigns 2 c e * σ (edgeFaces 2 e).1 * σ (edgeFaces 2 e).2 : ℤˣ) :
          ℤ) : ℝ)) = Real.exp (-8 * β) * ((∑ x : ZMod 2 × ZMod 2 → ZMod 2,
        (2 * (down x - 2) + 2 * (2 - down x)) ^ 2 * B ^ (8 - violations c x) : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, ← spinEquiv.sum_comp,
        Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [exp_eq hβ, ← Finset.sum_mul]
      simp only [Units.val_mul, Int.cast_mul]
      rw [← Finset.sum_mul_sum, ← sq, sum_spin_sq, Nat.cast_mul]
      ring
    have hden : randomBondPartition 2 β (bondSigns 2 c) = Real.exp (-8 * β) *
        ((∑ x : ZMod 2 × ZMod 2 → ZMod 2, B ^ (8 - violations c x) : ℕ) : ℝ) := by
      rw [randomBondPartition, ← spinEquiv.sum_comp, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => exp_eq hβ c x
    simp only [← Finset.sum_div]
    rw [hnum, hden, mul_div_mul_left _ _ hE]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.mul_sum, hrow]
  push_cast
  rfl

end ComparisonTheorems.RandomBond.FourFaces
