/-
The Gauss kernel of a chain of unknots at a level of `U(1)`, with shifts of the colours.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.GaussKernel

/-!
# The kernel of a chain in one variable

For a level `l`, a pair `(p, q)` with `p ≠ 0` and a parity `ε` the kernel is the function of `x`
that sums over the residues `n` modulo `p` the numbers
`exp (πi ε n) exp (-πi (q (x - l n)² + 2 (x - l n) y) / (l p))`.
Twisting by `exp (πi a c² / l)` and transforming by `exp (-2 πi x c / l)` over `c ∈ ℤ + d/2` modulo
`l` carries it to the kernel of `(a p - q, p)` of parity `d`. The colours of `U(N)` are antisymmetric
tuples of such `c`, so a chain acts on them through the determinant of this kernel.

## Main definitions

* `ChernSimons.chainWave`, `ChernSimons.chainKernel`

## Main results

* `ChernSimons.sum_expPiI_linear`: reciprocity for the level as the modulus.
* `ChernSimons.sum_twist_mul_chainKernel`: one step of a chain.
-/

noncomputable section

open Finset Canon

namespace ChernSimons

/-! ### Reciprocity -/

/-- **Reciprocity of quadratic Gauss sums with a linear term**, for a modulus of any sign. -/
theorem sum_expPiI_linear {A M : ℤ} (hA : A ≠ 0) (hM : M ≠ 0) {b : ℤ} (hpar : Even (A * M + b)) :
    ∑ u ∈ range M.natAbs, expPiI (((A : ℚ) * (u : ℚ) ^ 2 + b * u) / M) =
      (Real.sqrt ((M.natAbs : ℝ) / A.natAbs) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * (A * M).sign) *
        ∑ x ∈ range A.natAbs, expPiI (-(((b + 2 * M * x : ℤ) : ℚ) ^ 2) / (4 * A * M)) := by
  -- make the modulus positive
  wlog hpos : 0 < M generalizing A M b
  · have h := this (A := -A) (M := -M) (b := -b) (neg_ne_zero.2 hA) (neg_ne_zero.2 hM)
      (by rw [neg_mul_neg]; obtain ⟨k, hk⟩ := hpar; exact ⟨k - b, by linarith⟩) (by omega)
    simp only [Int.natAbs_neg, neg_mul_neg] at h
    refine Eq.trans (sum_congr rfl fun u _ => congrArg _ ?_)
      (h.trans (congrArg _ (sum_congr rfl fun x _ => congrArg _ ?_)))
    · push_cast
      rw [← neg_div_neg_eq]
      congr 1
      ring
    · push_cast
      congr 1 <;> ring
  lift M to ℕ using hpos.le
  have hM0 : 0 < M := by exact_mod_cast hpos
  have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM0.ne'
  have hA' : (A : ℚ) ≠ 0 := Int.cast_ne_zero.2 hA
  have key := WRT.sum_expPiI_gauss (P := 2 * A) (mul_ne_zero two_ne_zero hA) hM0 b
  -- two periods of the left side
  have hl : ∀ u : ℤ, expPiI (((A : ℚ) * ((u + M : ℤ) : ℚ) ^ 2 + b * ((u + M : ℤ) : ℚ)) / M) =
      expPiI (((A : ℚ) * (u : ℚ) ^ 2 + b * u) / M) := fun u => by
    obtain ⟨k, hk⟩ := hpar
    refine expPiI_eq_of_sub (A * u + k) ?_
    have e : ((A * M + b : ℤ) : ℚ) = (k : ℚ) + k := by rw [hk]; push_cast; ring
    push_cast at e ⊢
    field_simp
    linear_combination ((M : ℚ)) * e
  -- two periods of the right side
  have hr : ∀ x : ℤ, expPiI (-(((b + 2 * (M : ℤ) * (x + A.natAbs) : ℤ) : ℚ) ^ 2) / (4 * A * M)) =
      expPiI (-(((b + 2 * (M : ℤ) * x : ℤ) : ℚ) ^ 2) / (4 * A * M)) := fun x => by
    obtain ⟨k, hk⟩ := hpar
    have e : ((A * M + b : ℤ) : ℚ) = (k : ℚ) + k := by rw [hk]; push_cast; ring
    push_cast at e
    obtain hs | hs := le_or_gt 0 A
    · rw [Int.natAbs_of_nonneg hs]
      refine expPiI_eq_of_sub (-(M * x) - k) ?_
      push_cast
      field_simp
      linear_combination (-4 * (A : ℚ) * M) * e
    · rw [show (A.natAbs : ℤ) = -A by omega]
      refine expPiI_eq_of_sub ((M : ℤ) * x + k - M * A) ?_
      push_cast
      field_simp
      linear_combination (4 * (A : ℚ) * M) * e
  have e₁ : ∑ u ∈ range (2 * M), expPiI ((((2 * A : ℤ) : ℚ) * (u : ℚ) ^ 2 + 2 * b * u) / (2 * M)) =
      2 * ∑ u ∈ range M, expPiI (((A : ℚ) * (u : ℚ) ^ 2 + b * u) / M) := by
    rw [show range (2 * M) = range (M + M) by rw [two_mul], sum_range_add,
      two_mul (∑ u ∈ range M, _)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun u _ => congrArg _ ?_)
      (sum_congr rfl fun u _ => Eq.trans (congrArg _ ?_) (hl u))
    all_goals (push_cast; field_simp; try ring)
  have e₂ : ∑ x ∈ range (2 * A).natAbs,
        expPiI (-(((b + 2 * M * x : ℤ) : ℚ) ^ 2) / (2 * ((2 * A : ℤ) : ℚ) * M)) =
      2 * ∑ x ∈ range A.natAbs, expPiI (-(((b + 2 * (M : ℤ) * x : ℤ) : ℚ) ^ 2) / (4 * A * M)) := by
    rw [show (2 * A).natAbs = A.natAbs + A.natAbs by omega, sum_range_add,
      two_mul (∑ x ∈ range A.natAbs, _)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => congrArg _ ?_)
      (sum_congr rfl fun x _ => Eq.trans (congrArg _ ?_) (hr x))
    all_goals push_cast; ring
  rw [e₁, e₂] at key
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) (key.trans ?_)
  have hsign : (2 * A).sign = (A * (M : ℤ)).sign := by
    rw [Int.sign_mul, Int.sign_mul, Int.sign_eq_one_of_pos two_pos,
      Int.sign_eq_one_of_pos (show (0 : ℤ) < M by exact_mod_cast hM0), one_mul, mul_one]
  rw [hsign, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [Int.reduceAbs, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ two_ne_zero]
  push_cast
  ring

/-! ### The kernel -/

/-- The exponential `exp (-πi (q c² + 2 c y) / (l p))`. -/
def chainWave (l : ℕ) (p q : ℤ) (y c : ℚ) : ℂ :=
  expPiI (-((q : ℚ) * c ^ 2 + 2 * c * y) / (l * p))

/-- The kernel of the pair `(p, q)` of parity `ε` at the level `l`, a function of `x`. -/
def chainKernel (l : ℕ) (p q ε : ℤ) (y x : ℚ) : ℂ :=
  ∑ n ∈ range p.natAbs, expPiI ((ε * n : ℤ) : ℚ) * chainWave l p q y (x - l * n)

/-- The kernel of the empty chain is one exponential. -/
theorem chainKernel_one_zero (l : ℕ) (ε : ℤ) (y x : ℚ) :
    chainKernel l 1 0 ε y x = expPiI (-(2 * x * y) / l) := by
  simp [chainKernel, chainWave]

variable {l : ℕ} {p q ε dx dy : ℤ}

/-- **One step of a chain.** Twisting by `exp (πi a c² / l)` and transforming by
`exp (-2 πi x c / l)` over `c ∈ d/2 + ℤ` modulo `l` carries the kernel of `(p, q)` of parity `ε` to
a multiple of that of `(a p - q, p)` of parity `d`, for `x ∈ dx/2 + ℤ`, `y ∈ dy/2 + ℤ`, when the
parities make the twisted kernel periodic. -/
theorem sum_twist_mul_chainKernel (hl : 0 < l) (hp : p ≠ 0) (a d : ℤ) (hA : a * p - q ≠ 0)
    (hε : Even (ε + a * d + a * l + dx)) (hI : Even (p * ε + q * d + l * p * q + dy))
    {x y : ℚ} (hx : x * 2 = dx) (hy : y * 2 = dy) :
    ∑ u ∈ range l,
        expPiI (((a : ℚ) * ((u : ℚ) + d / 2) ^ 2 - 2 * x * ((u : ℚ) + d / 2)) / l) *
          chainKernel l p q ε y ((u : ℚ) + d / 2) =
      (Real.sqrt (((l : ℝ) * p.natAbs) / (a * p - q).natAbs) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * ((a * p - q) * p).sign) *
        expPiI (-(y ^ 2) / (l * p * ((a * p - q : ℤ) : ℚ))) *
        chainKernel l (a * p - q) p d y x := by
  set A := a * p - q with hAdef
  have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
  have hA' : (A : ℚ) ≠ 0 := Int.cast_ne_zero.2 hA
  have hlp : (l : ℤ) * p ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.2 hl.ne') hp
  set b : ℤ := A * d - p * dx - dy with hbdef
  have hpar : Even (A * (l * p) + b) := by
    obtain ⟨i, hi⟩ := hε
    obtain ⟨j, hj⟩ := hI
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self p
    refine ⟨a * l * k - q * l * p - q * d - p * dx - dy - p * ε + p * i + j, ?_⟩
    rw [hbdef, hAdef]
    linear_combination p * hi + hj + (a * l) * hk
  have hbq : (b : ℚ) = A * d - 2 * (p * x + y) := by
    rw [hbdef]; push_cast; linear_combination (p : ℚ) * hx + hy
  set C₀ : ℚ := ((A : ℚ) * d ^ 2 / 4 - d * (p * x + y)) / (l * p) with hC₀
  set F : ℤ → ℂ := fun v => expPiI (((A : ℚ) * (v : ℚ) ^ 2 + b * v) / ((l : ℚ) * p)) with hF
  -- the twisted terms of the kernel lie in one long period
  have hterm : ∀ u n : ℤ,
      expPiI (((a : ℚ) * ((u : ℚ) + d / 2) ^ 2 - 2 * x * ((u : ℚ) + d / 2)) / l) *
          (expPiI ((ε * n : ℤ) : ℚ) * chainWave l p q y ((u : ℚ) + d / 2 - l * n)) =
        expPiI C₀ * F (u - l * n) := fun u n => by
    obtain ⟨i, hi⟩ := hε
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self (n - 1)
    have hi' : (ε : ℚ) + a * d + a * l + dx = i + i := by exact_mod_cast hi
    have hj' : ((n : ℚ) - 1) * (n - 1 + 1) = j + j := by exact_mod_cast hj
    simp only [chainWave, hF, ← AddChar.map_add_eq_mul]
    refine expPiI_eq_of_sub (n * i - n * dx + a * n * (u - l * n) + a * l * j) ?_
    rw [hC₀, hbq, hAdef]
    push_cast
    field_simp
    linear_combination (16 * (n : ℚ) * l * p) * hi' + (16 * (a : ℚ) * l * l * p) * hj' -
      (16 * (n : ℚ) * l * p) * hx
  have hper : ∀ v : ℤ, F (v + ((l : ℤ) * p).natAbs) = F v := fun v => by
    obtain ⟨k, hk⟩ := hpar
    have hk' : (A : ℚ) * (l * p) + b = k + k := by exact_mod_cast hk
    simp only [hF]
    obtain hs | hs := le_or_gt 0 ((l : ℤ) * p)
    · rw [Int.natAbs_of_nonneg hs]
      refine expPiI_eq_of_sub (A * v + k) ?_
      push_cast
      field_simp
      linear_combination ((l : ℚ) * p) * hk'
    · rw [show ((((l : ℤ) * p).natAbs : ℕ) : ℤ) = -((l : ℤ) * p) by omega]
      refine expPiI_eq_of_sub (-(A * v) - k + A * (l * p)) ?_
      push_cast
      field_simp
      linear_combination -((l : ℚ) * p) * hk'
  have habs : ((l : ℤ) * p).natAbs = p.natAbs * l := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have hmerge : ∑ u ∈ range l, ∑ n ∈ range p.natAbs, F ((u : ℤ) - l * n) =
      ∑ v ∈ range ((l : ℤ) * p).natAbs, F v := by
    rw [habs, WRT.sum_range_mul_split F p.natAbs l, sum_comm]
    conv_rhs => rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun n _ => sum_congr rfl fun u _ => ?_)
      (WRT.sum_range_neg_eq_of_periodic (p := p.natAbs)
        (f := fun n : ℤ => ∑ u ∈ range l, F ((u : ℤ) + l * n)) fun n => sum_congr rfl fun u _ => ?_)
    · congr 1; ring
    · rw [← hper ((u : ℤ) + l * n), habs]
      congr 1; push_cast; ring
  calc _ = expPiI C₀ * ∑ u ∈ range l, ∑ n ∈ range p.natAbs, F ((u : ℤ) - l * n) := by
        simp only [chainKernel, mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun n _ => by
          simpa using hterm u n
    _ = expPiI C₀ * ((Real.sqrt ((((l : ℤ) * p).natAbs : ℝ) / A.natAbs) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * (A * (l * p)).sign) *
        ∑ n ∈ range A.natAbs,
          expPiI (-(((b + 2 * (l * p) * n : ℤ) : ℚ) ^ 2) / (4 * A * ((l * p : ℤ) : ℚ)))) := by
        rw [hmerge, ← sum_expPiI_linear hA hlp hpar]
        simp [hF]
    _ = _ := by
        have hsgn : (A * ((l : ℤ) * p)).sign = (A * p).sign := by
          rw [Int.sign_mul, Int.sign_mul, Int.sign_mul,
            Int.sign_eq_one_of_pos (show (0 : ℤ) < l by exact_mod_cast hl), one_mul]
        have hnat : ((((l : ℤ) * p).natAbs : ℕ) : ℝ) = (l : ℝ) * p.natAbs := by
          rw [habs]; push_cast; ring
        rw [hsgn, hnat, chainKernel, ← mul_assoc, ← mul_assoc, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [show ∀ C S E W : ℂ, C * S * E * W = S * E * (C * W) from fun C S E W => by ring,
          mul_assoc (_ * _) (expPiI (-(y ^ 2) / _))]
        congr 1
        simp only [chainWave, ← AddChar.map_add_eq_mul]
        refine expPiI_eq_of_sub (-(d * n)) ?_
        rw [hC₀]
        push_cast
        rw [hbq]
        field_simp
        ring

/-- The pair of the kernel of a longer chain keeps the parity condition. -/
theorem even_chainKernel_step (a d : ℤ) (hε : Even (ε + a * d + a * l + dx))
    (hI : Even (p * ε + q * d + l * p * q + dy)) :
    Even ((a * p - q) * d + p * dx + l * (a * p - q) * p + dy) := by
  obtain ⟨i, hi⟩ := hε
  obtain ⟨j, hj⟩ := hI
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self p
  refine ⟨a * l * k - q * d - l * p * q - p * ε + p * i + j, ?_⟩
  linear_combination p * hi + hj + (a * l) * hk

end ChernSimons

end
