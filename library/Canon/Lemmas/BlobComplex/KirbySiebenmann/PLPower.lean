/-
Piecewise-linear powers of the complex plane.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs
import Mathlib.Analysis.Complex.Basic

/-!
# Piecewise-linear powers

The square with the corners `1`, `i`, `-1`, `-i` is the unit circle of a norm of the plane and is
parametrised by `ℝ/4ℤ`.  The piecewise-linear power multiplies this angle by `k`, as `z ↦ zᵏ` does
with the round one, and keeps the norm.

## Main definitions

* `PLTopology.squareNorm`: the norm.
* `PLTopology.squarePoint`: the parametrisation of the square.
* `PLTopology.plPow k`: the piecewise-linear power.

## Main results

* `PLTopology.plPow_mul_squarePoint`: the power in polar coordinates.
* `PLTopology.isPLOn_plPow`: the power is piecewise linear.
* `PLTopology.exists_isGermIso_plPow`: away from `0` it is a local piecewise-linear isomorphism.
* `PLTopology.exists_linearEquiv_plPow`: it is linear where its value is not on an axis.
-/

open Set Filter Topology Complex

namespace PLTopology

/-- The norm of the plane whose unit circle is the square with the corners `1`, `i`, `-1`, `-i`. -/
def squareNorm (z : ℂ) : ℝ := |z.re| + |z.im|

/-- The parametrisation of the square by `ℝ/4ℤ`, which takes the integer `n` to the corner `iⁿ` and
is affine between integers. -/
noncomputable def squarePoint (s : ℝ) : ℂ := I ^ ⌊s⌋ * ⟨1 - Int.fract s, Int.fract s⟩

/-- The angle of a complex number on the square, between `-2` and `2`. -/
noncomputable def squareArg (z : ℂ) : ℝ :=
  if 0 ≤ z.im then 1 - z.re / squareNorm z else z.re / squareNorm z - 1

/-- The piecewise-linear `k`-th power. -/
noncomputable def plPow (k : ℕ) (z : ℂ) : ℂ := squareNorm z * squarePoint (k * squareArg z)

/-! ### The square -/

theorem squarePoint_add_intCast (s : ℝ) (n : ℤ) : squarePoint (s + n) = I ^ n * squarePoint s := by
  rw [squarePoint, squarePoint, Int.floor_add_intCast, Int.fract_add_intCast, add_comm,
    zpow_add₀ I_ne_zero, mul_assoc]

theorem I_zpow_four_mul (n : ℤ) : I ^ (4 * n) = 1 := by
  rw [zpow_mul, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, I_pow_four, one_zpow]

/-- The parametrisation has the period four. -/
theorem squarePoint_add_four_mul (s : ℝ) (n : ℤ) : squarePoint (s + 4 * n) = squarePoint s := by
  have h := squarePoint_add_intCast s (4 * n)
  rw [I_zpow_four_mul, one_mul] at h
  exact_mod_cast h

/-- The parametrisation near `0`. -/
theorem squarePoint_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : squarePoint s = ⟨1 - |s|, s⟩ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rcases h2.eq_or_lt with rfl | h2
  · simp [squarePoint, Complex.ext_iff]
  rcases le_or_gt 0 s with h0 | h0
  · have h : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h2⟩
    rw [squarePoint, h, Int.fract, h, abs_of_nonneg h0]
    simp
  · have h : ⌊s⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [squarePoint, h, Int.fract, h, abs_of_neg h0]
    simp [Complex.ext_iff, add_comm]

/-- The parametrisation of the upper half of the square. -/
theorem squarePoint_of_mem_Icc {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    squarePoint s = ⟨1 - s, 1 - |s - 1|⟩ := by
  have h := squarePoint_add_intCast (s - 1) 1
  rw [squarePoint_of_abs_le_one (s := s - 1) (abs_le.2 ⟨by linarith, by linarith⟩)] at h
  simpa [Complex.ext_iff] using h

/-- The parametrisation of the lower half of the square. -/
theorem squarePoint_of_mem_Icc_neg {s : ℝ} (h0 : -2 ≤ s) (h2 : s ≤ 0) :
    squarePoint s = ⟨1 + s, |s + 1| - 1⟩ := by
  have h := squarePoint_add_intCast (s + 1) (-1)
  rw [squarePoint_of_abs_le_one (s := s + 1) (abs_le.2 ⟨by linarith, by linarith⟩)] at h
  simpa [Complex.ext_iff, add_comm] using h

theorem squareNorm_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : squareNorm (r * z) = r * squareNorm z := by
  simp [squareNorm, abs_mul, abs_of_nonneg hr, mul_add]

theorem squareNorm_nonneg (z : ℂ) : 0 ≤ squareNorm z := by
  rw [squareNorm]; positivity

theorem squareNorm_eq_zero {z : ℂ} : squareNorm z = 0 ↔ z = 0 := by
  rw [squareNorm, add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero,
    Complex.ext_iff, zero_re, zero_im]

theorem squareNorm_I_zpow_mul (n : ℤ) (z : ℂ) : squareNorm (I ^ n * z) = squareNorm z := by
  have h : ∀ w : ℂ, squareNorm (I * w) = squareNorm w := fun w => by
    simp [squareNorm, add_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_add₀ I_ne_zero, zpow_one, mul_assoc, h, ih]
  | pred n ih =>
    rw [← h, ← mul_assoc, ← zpow_one_add₀ I_ne_zero, add_sub_cancel, ih]

/-- The parametrisation takes its values in the square. -/
theorem squareNorm_squarePoint (s : ℝ) : squareNorm (squarePoint s) = 1 := by
  rw [squarePoint, squareNorm_I_zpow_mul, squareNorm, abs_of_nonneg (Int.fract_nonneg s),
    abs_of_nonneg (sub_nonneg.2 (Int.fract_lt_one s).le), sub_add_cancel]

/-- The angle of a point of the square is determined up to multiples of four. -/
theorem exists_squareArg_mul_squarePoint {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∃ n : ℤ, s = squareArg (r * squarePoint s) + 4 * n := by
  obtain ⟨n, t, rfl, h1, h2⟩ : ∃ (n : ℤ) (t : ℝ), s = t + 4 * n ∧ -2 < t ∧ t ≤ 2 :=
    ⟨⌈(s - 2) / 4⌉, s - 4 * ⌈(s - 2) / 4⌉, by ring,
      by linarith [Int.ceil_lt_add_one ((s - 2) / 4)], by linarith [Int.le_ceil ((s - 2) / 4)]⟩
  refine ⟨n, ?_⟩
  rw [squarePoint_add_four_mul, add_left_inj, squareArg, squareNorm_smul hr.le,
    squareNorm_squarePoint, mul_one, re_ofReal_mul, im_ofReal_mul, mul_div_cancel_left₀ _ hr.ne']
  rcases le_or_gt 0 t with h0 | h0
  · rw [squarePoint_of_mem_Icc h0 h2, if_pos (mul_nonneg hr.le ?_)]
    · simp
    · exact sub_nonneg.2 (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [squarePoint_of_mem_Icc_neg h1.le h0.le, if_neg (not_le.2 (mul_neg_of_pos_of_neg hr ?_))]
    · simp
    · exact sub_neg.2 (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **The piecewise-linear power multiplies the angle.** -/
theorem plPow_mul_squarePoint (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    plPow k (r * squarePoint s) = r * squarePoint (k * s) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [plPow, squareNorm]
  obtain ⟨n, hn⟩ := exists_squareArg_mul_squarePoint hr s
  have h : (k : ℝ) * s = k * squareArg (r * squarePoint s) + 4 * (k * n : ℤ) := by
    push_cast
    linear_combination (k : ℝ) * hn
  rw [h, squarePoint_add_four_mul, plPow, squareNorm_smul hr.le, squareNorm_squarePoint, mul_one]

theorem squareNorm_plPow (k : ℕ) (z : ℂ) : squareNorm (plPow k z) = squareNorm z := by
  rw [plPow, squareNorm_smul (squareNorm_nonneg z), squareNorm_squarePoint, mul_one]

theorem plPow_zero_right (k : ℕ) : plPow k 0 = 0 := by simp [plPow, squareNorm]

/-- The piecewise-linear power is homogeneous of degree one. -/
theorem plPow_smul (k : ℕ) {r : ℝ} (hr : 0 < r) (z : ℂ) : plPow k (r • z) = r • plPow k z := by
  rw [real_smul, real_smul, plPow, plPow, squareNorm_smul hr.le, ofReal_mul, mul_assoc]
  congr 3
  rw [squareArg, squareArg, squareNorm_smul hr.le, re_ofReal_mul, im_ofReal_mul,
    mul_div_mul_left _ _ hr.ne']
  simp only [mul_nonneg_iff_of_pos_left hr]

/-! ### Polar coordinates -/

/-- Polar coordinates: the point of norm `r` and angle `σ / r`. -/
noncomputable def squarePolar (p : ℝ × ℝ) : ℂ := p.1 * squarePoint (p.2 / p.1)

/-- The linear map that takes the norm and the norm times the angle to the point of the quadrant
between the corners `iᵐ` and `iᵐ⁺¹`. -/
noncomputable def squareSector (m : ℤ) : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun p := I ^ m * ⟨p.1 - (p.2 - m * p.1), p.2 - m * p.1⟩
  map_add' p q := by
    rw [← mul_add]
    congr 1
    simp only [Complex.ext_iff, Prod.fst_add, Prod.snd_add, add_re, add_im]
    constructor <;> ring
  map_smul' c p := by
    rw [RingHom.id_apply, Complex.real_smul, mul_left_comm]
    congr 1
    simp only [Complex.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, re_ofReal_mul,
      im_ofReal_mul]
    constructor <;> ring

/-- Polar coordinates are linear on each quadrant. -/
theorem squarePolar_eq_squareSector {m : ℤ} {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (h1 : m * p.1 ≤ p.2)
    (h2 : p.2 ≤ (m + 1) * p.1) : squarePolar p = squareSector m p := by
  change p.1 * squarePoint (p.2 / p.1) = I ^ m * ⟨p.1 - (p.2 - m * p.1), p.2 - m * p.1⟩
  rcases h0.eq_or_lt with h0 | h0
  · have h3 : p.2 = 0 := le_antisymm (by simpa [← h0] using h2) (by simpa [← h0] using h1)
    simp [← h0, h3, Complex.ext_iff]
  · have h3 : squarePoint (p.2 / p.1) = I ^ m * ⟨1 - (p.2 / p.1 - m), p.2 / p.1 - m⟩ := by
      have h4 : (0 : ℝ) ≤ p.2 / p.1 - m := sub_nonneg.2 ((le_div_iff₀ h0).2 h1)
      have h5 : p.2 / p.1 - m ≤ 1 := by
        rw [sub_le_iff_le_add, add_comm, div_le_iff₀ h0]
        exact h2
      have h6 := squarePoint_add_intCast (p.2 / p.1 - m) m
      rwa [squarePoint_of_abs_le_one (s := p.2 / p.1 - m) (abs_le.2 ⟨by linarith, h5⟩),
        abs_of_nonneg h4, sub_add_cancel] at h6
    rw [h3, mul_left_comm]
    congr 1
    simp only [Complex.ext_iff, re_ofReal_mul, im_ofReal_mul]
    constructor <;> field_simp

theorem isPLOn_squarePolar_sector (m : ℤ) :
    IsPLOn squarePolar {p | 0 ≤ p.1 ∧ m * p.1 ≤ p.2 ∧ p.2 ≤ (m + 1) * p.1} :=
  (isPLOn_of_isLinearMap (squareSector m).isLinear _).congr fun _ h =>
    squarePolar_eq_squareSector h.1 h.2.1 h.2.2

/-- Polar coordinates are piecewise linear over a bounded set of angles. -/
theorem isPLOn_squarePolar (M : ℕ) : IsPLOn squarePolar {p | 0 ≤ p.1 ∧ |p.2| ≤ M * p.1} := by
  induction M with
  | zero =>
    refine (isPLOn_squarePolar_sector 0).mono fun p ⟨h0, h1⟩ => ?_
    have h2 : p.2 = 0 := by simpa using h1
    exact ⟨h0, by simp [h2], by simpa [h2] using h0⟩
  | succ M ih =>
    have hc : ∀ m : ℤ, IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ m * p.1 ≤ p.2 ∧ p.2 ≤ (m + 1) * p.1} :=
      fun m => (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le (by fun_prop) continuous_snd).inter
          (isClosed_le continuous_snd (by fun_prop)))
    have hM : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ |p.2| ≤ M * p.1} :=
      (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_snd.abs (continuous_const.mul continuous_fst))
    refine (((ih.union hM (hc M) (isPLOn_squarePolar_sector M)).union (hM.union (hc M))
      (hc (-M - 1)) (isPLOn_squarePolar_sector (-M - 1)))).mono fun p ⟨h0, h1⟩ => ?_
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    push_cast at h2 h3
    rcases le_or_gt |p.2| (M * p.1) with h4 | h4
    · exact .inl (.inl ⟨h0, h4⟩)
    rcases lt_abs.1 h4 with h4 | h4
    · exact .inl (.inr ⟨h0, by simpa using h4.le, by simpa using h3⟩)
    · exact .inr ⟨h0, by push_cast; linarith, by push_cast; linarith⟩

/-! ### The half planes -/

/-- On the half plane around the corner `iⁿ` the angle is the continuous function
`n + im (i⁻ⁿ z) / ‖z‖`. -/
theorem eq_squarePolar {n : ℤ} {z : ℂ} (hz : 0 ≤ (I ^ (-n) * z).re) :
    z = squareNorm z * squarePoint (n + (I ^ (-n) * z).im / squareNorm z) := by
  have h0 := squareNorm_I_zpow_mul (-n) z
  generalize hw : I ^ (-n) * z = w at hz h0 ⊢
  obtain rfl : z = I ^ n * w := by rw [← hw, ← mul_assoc, ← zpow_add₀ I_ne_zero]; simp
  rw [← h0, add_comm, squarePoint_add_intCast, mul_left_comm]
  congr 1
  rcases (squareNorm_nonneg w).eq_or_lt with h | h
  · rw [squareNorm_eq_zero.1 h.symm]
    simp [squareNorm]
  have h1 : |w.im / squareNorm w| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h, squareNorm]
    exact le_add_of_nonneg_left (abs_nonneg _)
  rw [squarePoint_of_abs_le_one h1, Complex.ext_iff, re_ofReal_mul, im_ofReal_mul, abs_div,
    abs_of_pos h, mul_one_sub, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne', squareNorm,
    abs_of_nonneg hz, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

/-! ### Piecewise linearity -/

theorem isPLOn_squareNorm (s : Set ℂ) : IsPLOn squareNorm s := by
  have h : ∀ f : ℂ → ℝ, IsLinearMap ℝ f → IsPLOn (fun z => |f z|) s := fun f hf =>
    ((isPLOn_of_isLinearMap hf s).max ((isPLOn_const 0 s).sub (isPLOn_of_isLinearMap hf s))).congr
      fun z _ => by simp [abs_eq_max_neg]
  exact (h re reLm.isLinear).add (h im imLm.isLinear)

/-- The map that multiplies the angle on the half plane around the corner `iⁿ` by `c`. -/
noncomputable def squareScale (c : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  squareNorm z * squarePoint (c * (n + (I ^ (-n) * z).im / squareNorm z))

theorem isPLOn_squareScale (c : ℝ) (n : ℤ) (s : Set ℂ) : IsPLOn (squareScale c n) s := by
  have h1 : IsLinearMap ℝ fun z : ℂ => (I ^ (-n) * z).im :=
    ⟨fun z w => by rw [mul_add, add_im], fun a z => by
      rw [real_smul, mul_left_comm, im_ofReal_mul, smul_eq_mul]⟩
  have h2 : IsLinearMap ℝ fun p : ℝ × ℝ => (p.1, c * (n * p.1 + p.2)) :=
    ⟨fun p q => by ext <;> simp; ring, fun a p => by ext <;> simp; ring⟩
  have h3 := (isPLOn_of_isLinearMap h2 univ).comp
    ((isPLOn_squareNorm s).prodMk (isPLOn_of_isLinearMap h1 s)) fun _ _ => mem_univ _
  refine ((isPLOn_squarePolar ⌈|c| * (|n| + 1)⌉₊).comp h3 fun z _ => ?_).congr fun z _ => ?_
  · refine ⟨squareNorm_nonneg z, ?_⟩
    have h4 : |(I ^ (-n) * z).im| ≤ squareNorm z := by
      rw [← squareNorm_I_zpow_mul (-n) z]
      exact le_add_of_nonneg_left (abs_nonneg _)
    calc |c * (n * squareNorm z + (I ^ (-n) * z).im)|
        ≤ |c| * (|n| * squareNorm z + squareNorm z) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ h4))
            (abs_nonneg c)
          rw [abs_mul, abs_of_nonneg (squareNorm_nonneg z), Int.cast_abs]
      _ = |c| * (|n| + 1) * squareNorm z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (squareNorm_nonneg z)
  · rcases eq_or_ne (squareNorm z) 0 with h | h
    · simp [squareScale, squarePolar, h]
    · rw [squareScale, Function.comp_apply, Function.comp_apply, squarePolar]
      congr 2
      field_simp

/-- The power on a half plane. -/
theorem plPow_eq_squareScale (k : ℕ) {n : ℤ} {z : ℂ} (hz : 0 ≤ (I ^ (-n) * z).re) :
    plPow k z = squareScale k n z := by
  conv_lhs => rw [eq_squarePolar hz]
  rw [plPow_mul_squarePoint k (squareNorm_nonneg z), squareScale]

/-- **The piecewise-linear power is piecewise linear.** -/
theorem isPLOn_plPow (k : ℕ) (s : Set ℂ) : IsPLOn (plPow k) s := by
  have hc : ∀ n : ℤ, IsClosed {z : ℂ | 0 ≤ (I ^ (-n) * z).re} := fun n =>
    isClosed_le continuous_const (continuous_re.comp (continuous_const.mul continuous_id))
  have h : ∀ n : ℤ, IsPLOn (plPow k) {z : ℂ | 0 ≤ (I ^ (-n) * z).re} := fun n =>
    (isPLOn_squareScale k n _).congr fun z hz => plPow_eq_squareScale k hz
  refine ((h 0).union (hc 0) (hc 2) (h 2)).mono fun z _ => ?_
  rcases le_total 0 z.re with h | h
  · exact .inl (by simpa using h)
  · exact .inr (by simpa using h)

/-! ### Local inverses -/

/-- A multiple of a point of the square whose angle is at most one away from `n`. -/
theorem I_zpow_neg_mul_squarePoint (r : ℝ) {s : ℝ} {n : ℤ} (hs : |s - n| ≤ 1) :
    I ^ (-n) * (r * squarePoint s) = r * ⟨1 - |s - n|, s - n⟩ := by
  rw [mul_left_comm, ← squarePoint_add_intCast, Int.cast_neg, ← sub_eq_add_neg,
    squarePoint_of_abs_le_one hs]

theorem squareScale_mul_squarePoint (c : ℝ) {r s : ℝ} {n : ℤ} (hr : 0 ≤ r) (hs : |s - n| ≤ 1) :
    squareScale c n (r * squarePoint s) = r * squarePoint (c * s) := by
  rw [squareScale, I_zpow_neg_mul_squarePoint r hs, squareNorm_smul hr, squareNorm_squarePoint,
    mul_one, im_ofReal_mul]
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · rw [mul_div_cancel_left₀ _ hr.ne', add_sub_cancel]

/-- **Away from `0` the piecewise-linear power is a local piecewise-linear isomorphism.** -/
theorem exists_isGermIso_plPow {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ∃ g, IsGermIso (plPow k) g univ z univ (plPow k z) := by
  have hre : ∀ n : ℤ, Continuous fun w : ℂ => (I ^ (-n) * w).re := fun n =>
    continuous_re.comp (continuous_const.mul continuous_id)
  have him : ∀ n : ℤ, Continuous fun w : ℂ => (I ^ (-n) * w).im := fun n =>
    continuous_im.comp (continuous_const.mul continuous_id)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hN : 0 < squareNorm z := (squareNorm_nonneg z).lt_of_ne' (squareNorm_eq_zero.not.2 hz)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 0 < (I ^ (-m) * z).re := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h (-1)
    simp at h0 h1 h2 h3
    exact hz (Complex.ext (le_antisymm h0 h2) (le_antisymm h1 h3))
  set A : ℂ → ℝ := fun y => m + (I ^ (-m) * y).im / squareNorm y
  have hA : ContinuousAt A z := continuousAt_const.add
    ((him m).continuousAt.div ((isPLOn_squareNorm univ).1.continuousAt univ_mem) hN.ne')
  have hpow : ∀ y, 0 ≤ (I ^ (-m) * y).re → plPow k y = squareNorm y * squarePoint (k * A y) :=
    fun y hy => plPow_eq_squareScale k hy
  set n : ℤ := round (k * A z)
  have hn : |k * A z - n| < 1 := (abs_sub_round _).trans_lt (by norm_num)
  have hn' : ∀ᶠ y in 𝓝 z, |k * A y - n| < 1 :=
    ((continuousAt_const.mul hA).sub continuousAt_const).abs.eventually_lt_const hn
  refine ⟨squareScale (k : ℝ)⁻¹ n, .of_affine (mem_univ z) rfl ⟨univ, univ_mem, isPLOn_plPow k _⟩
    ⟨univ, univ_mem, isPLOn_squareScale _ n _⟩ ?_ ?_⟩
  · filter_upwards [(hre m).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hm), hn'] with
      y hy hy' _
    refine ⟨mem_univ _, ?_⟩
    rw [hpow y (le_of_lt hy), squareScale_mul_squarePoint _ (squareNorm_nonneg y) hy'.le,
      inv_mul_cancel_left₀ hk']
    exact (eq_squarePolar (le_of_lt hy)).symm
  · have h : 0 < (I ^ (-n) * plPow k z).re := by
      rw [hpow z hm.le, I_zpow_neg_mul_squarePoint _ hn.le, re_ofReal_mul]
      exact mul_pos hN (sub_pos.2 hn)
    filter_upwards [(hre n).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds h)] with w hw _
    refine ⟨mem_univ _, ?_⟩
    rw [squareScale, plPow_mul_squarePoint k (squareNorm_nonneg w), mul_inv_cancel_left₀ hk']
    exact (eq_squarePolar (le_of_lt hw)).symm

/-- Every point is the image of one with a part of its angle. -/
theorem surjective_plPow {k : ℕ} (hk : k ≠ 0) : Function.Surjective (plPow k) := fun w => by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 0 ≤ (I ^ (-n) * w).re := by
    rcases le_total 0 w.re with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
  refine ⟨squareScale (k : ℝ)⁻¹ n w, ?_⟩
  rw [squareScale, plPow_mul_squarePoint k (squareNorm_nonneg w),
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hk)]
  exact (eq_squarePolar hn).symm

/-- The value is on an axis if the angle is an integer. -/
theorem re_eq_zero_or_im_eq_zero_squarePoint (r : ℝ) (n : ℤ) :
    (r * squarePoint n).re = 0 ∨ (r * squarePoint n).im = 0 := by
  have h : ∀ n : ℤ, (I ^ n).re = 0 ∨ (I ^ n).im = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one₀ I_ne_zero]
      simpa using ih.symm
    | pred n ih =>
      rw [zpow_sub_one₀ I_ne_zero]
      simpa using ih.symm
  have h1 : squarePoint n = I ^ n := by
    rw [squarePoint, Int.floor_intCast, Int.fract_intCast, sub_zero]
    exact mul_one _
  rw [h1, re_ofReal_mul, im_ofReal_mul]
  exact (h n).imp (by simp +contextual) (by simp +contextual)

/-- **Where its value is not on an axis the piecewise-linear power is linear.** -/
theorem exists_linearEquiv_plPow {k : ℕ} (hk : k ≠ 0) {x : ℂ} (hre : (plPow k x).re ≠ 0)
    (him : (plPow k x).im ≠ 0) : ∃ L : ℂ ≃ₗ[ℝ] ℂ, ∀ᶠ y in 𝓝 x, plPow k y = L y := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [plPow_zero_right] at hre
  have hmul : ∀ n : ℤ, Continuous fun w : ℂ => I ^ (-n) * w := fun n => by fun_prop
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, 0 < (I ^ (-m) * x).re ∧ 0 ≤ (I ^ (-m) * x).im := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h (-1)
    simp at h0 h1 h2 h3
    rcases lt_trichotomy x.re 0 with hr | hr | hr
    · have := h2 hr
      have := h1 (by linarith)
      linarith
    · rcases lt_trichotomy x.im 0 with hi | hi | hi
      · linarith [h3 hi]
      · exact hx (Complex.ext hr hi)
      · linarith [h1 hi]
    · have := h0 hr
      linarith [h3 this]
  have hN : 0 < squareNorm x := (squareNorm_nonneg x).lt_of_ne' (squareNorm_eq_zero.not.2 hx)
  set t : ℂ → ℝ := fun y => k * (m + (I ^ (-m) * y).im / squareNorm y)
  have ht : ContinuousAt t x := continuousAt_const.mul (continuousAt_const.add
    ((continuous_im.comp (hmul m)).continuousAt.div
      ((isPLOn_squareNorm univ).1.continuousAt univ_mem) hN.ne'))
  have hpow : ∀ y, 0 ≤ (I ^ (-m) * y).re → plPow k y = squareNorm y * squarePoint (t y) :=
    fun y hy => plPow_eq_squareScale k hy
  have hint : ∀ n : ℤ, t x ≠ n := fun n hn => by
    have h := re_eq_zero_or_im_eq_zero_squarePoint (squareNorm x) n
    rw [← hn, ← hpow x hm.le] at h
    exact h.elim hre him
  have him' : 0 < (I ^ (-m) * x).im := hm'.lt_of_ne' fun h => hint (k * m) <| by
    change k * (m + (I ^ (-m) * x).im / squareNorm x) = _
    rw [h]
    simp
  set j : ℤ := ⌊t x⌋
  have hj : j < t x := (Int.floor_le _).lt_of_ne' (hint j)
  have hj' : t x < j + 1 := Int.lt_floor_add_one _
  let M : ℂ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => ((I ^ (-m) * y).re + (I ^ (-m) * y).im,
        k * (m * ((I ^ (-m) * y).re + (I ^ (-m) * y).im) + (I ^ (-m) * y).im))
      map_add' := fun y z => by
        simp only [mul_add, add_re, add_im, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      map_smul' := fun c y => by
        simp only [real_smul, mul_left_comm _ (c : ℂ), re_ofReal_mul, im_ofReal_mul,
          RingHom.id_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
        constructor <;> ring }
  have hlin : ∀ᶠ y in 𝓝 x, plPow k y = (squareSector j ∘ₗ M) y := by
    filter_upwards [(continuous_re.comp (hmul m)).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds hm), (continuous_im.comp (hmul m)).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds him'), ht.eventually_mem (Ioo_mem_nhds hj hj')] with y h1 h2 h3
    have h1 : 0 < (I ^ (-m) * y).re := h1
    have h2 : 0 < (I ^ (-m) * y).im := h2
    have h4 : squareNorm y = (I ^ (-m) * y).re + (I ^ (-m) * y).im := by
      rw [← squareNorm_I_zpow_mul (-m), squareNorm, abs_of_pos h1, abs_of_pos h2]
    have h5 : 0 < squareNorm y := h4 ▸ add_pos h1 h2
    have h6 : M y = (squareNorm y, squareNorm y * t y) := by
      refine Prod.ext h4.symm ?_
      change k * (m * ((I ^ (-m) * y).re + (I ^ (-m) * y).im) + (I ^ (-m) * y).im) =
        squareNorm y * (k * (m + (I ^ (-m) * y).im / squareNorm y))
      rw [← h4]
      field_simp
    rw [LinearMap.comp_apply, h6, ← squarePolar_eq_squareSector h5.le
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3.1.le h5.le)
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3.2.le h5.le), hpow y h1.le]
    rw [squarePolar, mul_div_cancel_left₀ _ h5.ne']
  have hinj : Function.Injective (squareSector j ∘ₗ M) := by
    obtain ⟨g, hg⟩ := exists_isGermIso_plPow hk hx
    have hl := hg.left_inv
    rw [nhdsWithin_univ] at hl
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
      have : Continuous fun r : ℝ => x + r • v := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := ((h1.eventually (hlin.and hl)).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), _).exists
    have h2 := hr2.2
    rw [hr1, map_add, map_smul, hv, smul_zero, add_zero, ← hlin.self_of_nhds,
      hl.self_of_nhds.2] at h2
    exact (smul_eq_zero.1 (left_eq_add.1 h2)).resolve_left (ne_of_gt hr0)
  exact ⟨.ofInjectiveEndo _ hinj, hlin⟩

end PLTopology
