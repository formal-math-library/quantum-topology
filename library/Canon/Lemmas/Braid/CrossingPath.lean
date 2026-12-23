/-
The model path of monic polynomials of a product of conjugates of generators.
-/
import Canon.Lemmas.Analysis.MonicRoots.Basic
import Canon.Lemmas.Braid.Geometric
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Topology.Algebra.Monoid

/-!
# The path of polynomials through simple double roots

A root `u` stands for the point of the half-plane with height `Re u` and radius `Im u`, up to a
constant; the slot `a` is the root `-I a`. For gap words `T 0, …, T k` and generators
`i 0, …, i (k - 1)` the real path of monic polynomials `Braid.CrossingPath.coeffPath` follows the
word `T j` over `[2j, 2j + 1]`, and has at `2j + 3/2` one double root, between the slots `i j` and
`i j + 1`, near which the coefficients are affine in the parameter.

## Main results

* `Braid.CrossingPath.coeffPath_eq_word`, `Braid.CrossingPath.coeffPath_eq_event`: the path on
  its pieces.
* `Braid.CrossingPath.coeffs_pairConf`: a configuration with one pair has affine coefficients in
  the square of the offset of the pair.
* `Braid.CrossingPath.norm_offset_sq_le`, `Braid.CrossingPath.offset_im_ge`: the size of the
  offset of the pair away from the double root.
-/

open Polynomial Finset
open scoped ComplexConjugate ComplexOrder

namespace Complex

/-- The square of the complex square root. -/
theorem sqrt_mul_self (z : ℂ) : z.sqrt * z.sqrt = z := by
  rw [← sq, sqrt]
  exact cpow_ofNat_inv_pow z 2

/-- The norm of the complex square root, squared. -/
theorem norm_sqrt_sq (z : ℂ) : ‖z.sqrt‖ ^ 2 = ‖z‖ := by
  rw [sq, ← norm_mul, sqrt_mul_self]

/-- Twice the product of the real and the imaginary part of the square root is the imaginary
part. -/
theorem two_mul_re_mul_im_sqrt (z : ℂ) : 2 * z.sqrt.re * z.sqrt.im = z.im := by
  conv_rhs => rw [← sqrt_mul_self z, mul_im]
  ring

/-- The real part of the principal square root is nonnegative. -/
theorem sqrt_re_nonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [sqrt, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- The square of the real part of the square root. -/
theorem sqrt_re_sq (z : ℂ) : z.sqrt.re ^ 2 = (‖z‖ + z.re) / 2 := by
  rw [sqrt, cpow_inv_two_re, Real.sq_sqrt]
  linarith [neg_le_of_abs_le (abs_re_le_norm z)]

/-- The square of the imaginary part of the square root. -/
theorem sqrt_im_sq (z : ℂ) : z.sqrt.im ^ 2 = (‖z‖ - z.re) / 2 := by
  have h : z.sqrt.re ^ 2 + z.sqrt.im ^ 2 = ‖z‖ := by
    rw [← norm_sqrt_sq, Complex.sq_norm, normSq_apply]
    ring
  linarith [sqrt_re_sq z]

end Complex

namespace Braid.CrossingPath

open Complex (I sqrt)

variable {n k : ℕ}

/-- The root that stands for the point `p` of a braid picture. -/
noncomputable def toRoot (p : ℂ) : ℂ := -I * conj p

/-- The root of the slot `a`. -/
noncomputable def slotRoot (a : Fin n) : ℂ := -I * (a : ℕ)

/-- The lower coefficients of the monic polynomial with the roots `ρ`. -/
noncomputable def coeffs (ρ : Fin n → ℂ) (l : Fin n) : ℂ := (∏ a, (X - C (ρ a))).coeff l

/-- The configuration in which the pair of slots `i`, `i + 1` is moved to the roots at `±v` from
the middle between them. -/
noncomputable def pairConf (i : Fin n) (v : ℂ) (a : Fin (n + 1)) : ℂ :=
  if a = i.castSucc then -I * ((i : ℕ) + 1 / 2) + v
  else if a = i.succ then -I * ((i : ℕ) + 1 / 2) - v else slotRoot a

/-- The weight of the linear rule near a double root. -/
noncomputable def ramp (τ : ℝ) : ℝ := max 0 (min 1 (2 - 8 * |τ|))

/-- The number whose square root gives the offset of the pair at the time `τ` from the double
root. -/
noncomputable def radicand (τ : ℝ) : ℂ :=
  ((1 - ramp τ) / 4 : ℝ) - I * ((ramp τ * τ : ℝ) : ℂ)

/-- The offset of the pair at the time `τ` from the double root. -/
noncomputable def offset (τ : ℝ) : ℂ := I * sqrt (radicand τ)

/-- The configuration of the word `T` over the unit interval starting at `t₀`. -/
noncomputable def wordConf (T : List (Fin (n - 1) × Bool)) (t₀ t : ℝ) (a : Fin n) : ℂ :=
  toRoot (strand T a ((t - t₀) * (T.length + 1)))

/-- The model path of coefficients. -/
noncomputable def coeffPath (i : Fin k → Fin n) (T : ℕ → List (Fin (n + 1 - 1) × Bool)) (t : ℝ)
    (l : Fin (n + 1)) : ℂ :=
  coeffs slotRoot l + ∑ j ∈ range (k + 1), (coeffs (wordConf (T j) (2 * j) t) l - coeffs slotRoot l)
    + ∑ j : Fin k, (coeffs (pairConf (i j) (offset (t - (2 * (j : ℕ) + 3 / 2)))) l -
      coeffs slotRoot l)

/-! ### Coefficients and roots -/

/-- The coefficients of the roots `ρ` have the roots `ρ`. -/
theorem isRoots_coeffs (ρ : Fin n → ℂ) : MonicRoots.IsRoots (coeffs ρ) ρ := by
  intro u
  have hdeg : (∏ a, (X - C (ρ a))).natDegree = n := by
    rw [natDegree_prod _ _ fun a _ => X_sub_C_ne_zero _]
    simp
  have hm : (∏ a, (X - C (ρ a))).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have h := hm.as_sum
  rw [hdeg, Finset.sum_range] at h
  have h' := congrArg (eval u) h
  rw [← MonicRoots.eval_toPolynomial]
  simp only [coeffs]
  rw [← h']
  simp [eval_prod]

/-- A continuous configuration has continuous coefficients. -/
theorem continuous_coeffs {Y : Type*} [TopologicalSpace Y] {ρ : Y → Fin n → ℂ}
    (h : ∀ a, Continuous fun y => ρ y a) (l : Fin n) : Continuous fun y => coeffs (ρ y) l := by
  suffices ∀ (s : Finset (Fin n)) (m : ℕ),
      Continuous fun y => (∏ a ∈ s, (X - C (ρ y a))).coeff m from this univ l
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using fun _ => continuous_const
  | @insert a s ha ih =>
    intro m
    simp only [prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    refine Continuous.sub ?_ ((h a).mul (ih m))
    cases m with
    | zero => simp only [mul_coeff_zero, coeff_X_zero, zero_mul]; exact continuous_const
    | succ m => simpa only [coeff_X_mul] using ih m

/-- The coefficients do not depend on the numbering. -/
theorem coeffs_comp_perm (ρ : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    coeffs (ρ ∘ e) = coeffs ρ := by
  funext l
  simp only [coeffs, Function.comp_apply]
  rw [Equiv.prod_comp e fun a => X - C (ρ a)]

/-- **A configuration with one pair has affine coefficients in the square of the offset.** -/
theorem coeffs_pairConf (i : Fin n) (v : ℂ) (l : Fin (n + 1)) :
    coeffs (pairConf i v) l = coeffs (pairConf i 0) l -
      v * v * (∏ a ∈ (univ.erase i.castSucc).erase i.succ, (X - C (slotRoot a))).coeff l := by
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  set c : ℂ := -I * ((i : ℕ) + 1 / 2)
  set Q := ∏ a ∈ (univ.erase i.castSucc).erase i.succ, (X - C (slotRoot a)) with hQ
  have h : ∀ w : ℂ, ∏ a, (X - C (pairConf i w a)) = (X - C c) ^ 2 * Q - C (w * w) * Q := fun w => by
    rw [← mul_prod_erase univ _ (mem_univ i.castSucc),
      ← mul_prod_erase (univ.erase i.castSucc) _ (mem_erase.2 ⟨hne, mem_univ _⟩)]
    have hrest : ∏ a ∈ (univ.erase i.castSucc).erase i.succ, (X - C (pairConf i w a)) = Q :=
      prod_congr rfl fun a ha => by
        simp only [mem_erase, mem_univ, and_true] at ha
        simp [pairConf, ha.1, ha.2]
    rw [hrest]
    simp only [pairConf, if_true, hne, if_false, map_add, map_sub, map_mul, c]
    ring
  simp only [coeffs, h, coeff_sub, coeff_C_mul]
  simp

/-! ### The offset -/

theorem ramp_mem (τ : ℝ) : ramp τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_eq_one {τ : ℝ} (h : |τ| ≤ 1 / 8) : ramp τ = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_eq_zero {τ : ℝ} (h : 1 / 4 ≤ |τ|) : ramp τ = 0 := by
  rw [ramp, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem radicand_re (τ : ℝ) : (radicand τ).re = (1 - ramp τ) / 4 := by
  simp [radicand]

theorem radicand_im (τ : ℝ) : (radicand τ).im = -(ramp τ * τ) := by
  simp [radicand]

/-- The offset depends continuously on the time. -/
theorem continuous_offset : Continuous offset := by
  have h : Continuous radicand := by
    unfold radicand ramp
    fun_prop
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun τ => ?_)
  refine (Complex.continuousAt_sqrt (Or.inl ?_)).comp h.continuousAt
  rw [radicand_re]
  linarith [(ramp_mem τ).2]

/-- Near the double root the square of the offset is linear. -/
theorem offset_mul_self {τ : ℝ} (h : |τ| ≤ 1 / 8) : offset τ * offset τ = I * τ := by
  rw [offset, mul_mul_mul_comm, Complex.I_mul_I, Complex.sqrt_mul_self, radicand, ramp_eq_one h]
  simp

/-- Far from the double root the pair is in its slots. -/
theorem pairConf_offset_of_le (i : Fin n) {τ : ℝ} (h : 1 / 4 ≤ |τ|) :
    pairConf i (offset τ) = slotRoot := by
  have hoff : offset τ = I / 2 := by
    have h0 : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) := Complex.zero_le_real.2 (by norm_num)
    rw [offset, radicand, ramp_eq_zero h]
    simp only [sub_zero, zero_mul, Complex.ofReal_zero, mul_zero]
    rw [Complex.sqrt_of_nonneg h0, Complex.ofReal_re, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  funext a
  rw [pairConf, hoff]
  split_ifs with h1 h2
  · subst h1
    simp only [slotRoot, Fin.val_castSucc]
    ring
  · subst h2
    simp only [slotRoot, Fin.val_succ]
    push_cast
    ring
  · rfl

/-- The offset is at most one half. -/
theorem norm_offset_sq_le (τ : ℝ) : ‖offset τ‖ ^ 2 ≤ 1 / 4 := by
  rw [offset, norm_mul, Complex.norm_I, one_mul, Complex.norm_sqrt_sq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨h0, h1⟩ := ramp_mem τ
  rw [radicand_re, radicand_im, abs_neg, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (show 0 ≤ (1 - ramp τ) / 4 by linarith)]
  rcases le_or_gt (1 / 4) |τ| with h | h
  · rw [ramp_eq_zero h]
    norm_num
  · nlinarith [mul_le_mul_of_nonneg_left h.le h0]

/-- Away from the double root the offset is well inside the upper half-plane. -/
theorem offset_im_ge {τ : ℝ} (h : 1 / 8 ≤ |τ|) : 1 / 6 ≤ (offset τ).im := by
  rw [offset, Complex.I_mul_im]
  obtain ⟨h0, h1⟩ := ramp_mem τ
  have hn : 1 / 16 ≤ ‖radicand τ‖ := by
    rcases le_total (ramp τ) (1 / 2) with hl | hl
    · have := Complex.re_le_norm (radicand τ)
      rw [radicand_re] at this
      linarith
    · have := Complex.abs_im_le_norm (radicand τ)
      rw [radicand_im, abs_neg, abs_mul, abs_of_nonneg h0] at this
      nlinarith [mul_le_mul hl h (by norm_num) h0]
  have h2 := Complex.sqrt_re_sq (radicand τ)
  rw [radicand_re] at h2
  nlinarith [Complex.sqrt_re_nonneg (radicand τ)]

/-! ### The path on its pieces -/

/-- Outside its interval a word leaves the slots as they are, up to their order. -/
theorem coeffs_wordConf_of_notMem (T : List (Fin (n - 1) × Bool)) {t₀ t : ℝ}
    (h : t ≤ t₀ ∨ t₀ + 1 ≤ t) : coeffs (wordConf T t₀ t) = coeffs slotRoot := by
  have hlen : (0 : ℝ) < T.length + 1 := by positivity
  rcases h with h | h
  · have hw : wordConf T t₀ t = slotRoot := by
      funext a
      rw [wordConf, strand_of_nonpos T a (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlen.le)]
      simp [toRoot, slotRoot]
    rw [hw]
  · have hw : wordConf T t₀ t = slotRoot ∘ strandPerm T := by
      funext a
      rw [wordConf, strand_of_length_le T a (by nlinarith)]
      simp [toRoot, slotRoot]
    rw [hw, coeffs_comp_perm]

/-- The model path is continuous. -/
theorem continuous_coeffPath (i : Fin k → Fin n) (T : ℕ → List (Fin (n + 1 - 1) × Bool))
    (l : Fin (n + 1)) : Continuous fun t => coeffPath i T t l := by
  refine (continuous_const.add (continuous_finsetSum _ fun j _ => Continuous.sub ?_
    continuous_const)).add (continuous_finsetSum _ fun j _ => Continuous.sub ?_ continuous_const)
  · refine continuous_coeffs (fun a => continuous_const.mul (Complex.continuous_conj.comp
      ((contDiff_strand _ a).continuous.comp (by fun_prop)))) l
  · refine continuous_coeffs (fun a => ?_) l
    have hv : Continuous fun t : ℝ => offset (t - (2 * (j : ℕ) + 3 / 2)) :=
      continuous_offset.comp (by fun_prop)
    unfold pairConf
    split_ifs <;> fun_prop

/-- Away from the interval of a pair the pair contributes nothing. -/
theorem coeffs_pairConf_offset_of_le (i : Fin n) {τ : ℝ} (h : 1 / 4 ≤ |τ|) :
    coeffs (pairConf i (offset τ)) = coeffs slotRoot := by
  rw [pairConf_offset_of_le i h]

/-- **On the interval of a word the path follows the word.** -/
theorem coeffPath_eq_word (i : Fin k → Fin n) (T : ℕ → List (Fin (n + 1 - 1) × Bool)) {j : ℕ}
    (hj : j ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (2 * j : ℝ) (2 * j + 1)) :
    coeffPath i T t = coeffs (wordConf (T j) (2 * j) t) := by
  funext l
  rw [coeffPath, sum_eq_single (a := j) ?_ (fun h => absurd (mem_range.2 (by omega)) h),
    sum_eq_zero (s := univ) ?_]
  · ring
  · intro j' _
    refine sub_eq_zero.2 (congrFun (coeffs_pairConf_offset_of_le _ ?_) l)
    rw [le_abs]
    rcases le_or_gt j (j' : ℕ) with h | h
    · have : (j : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
      exact Or.inr (by linarith [ht.2])
    · have : ((j' : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact Or.inl (by linarith [ht.1])
  · intro j' _ hne
    refine sub_eq_zero.2 (congrFun (coeffs_wordConf_of_notMem _ ?_) l)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact Or.inr (by linarith [ht.1])
    · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      exact Or.inl (by linarith [ht.2])

/-- **On the interval of an event the path moves one pair.** -/
theorem coeffPath_eq_event (i : Fin k → Fin n) (T : ℕ → List (Fin (n + 1 - 1) × Bool)) (j : Fin k)
    {t : ℝ} (ht : t ∈ Set.Icc (2 * (j : ℕ) + 1 : ℝ) (2 * (j : ℕ) + 2)) :
    coeffPath i T t = coeffs (pairConf (i j) (offset (t - (2 * (j : ℕ) + 3 / 2)))) := by
  funext l
  rw [coeffPath, sum_eq_zero (s := range (k + 1)) ?_,
    sum_eq_single (a := j) ?_ (fun h => absurd (mem_univ j) h)]
  · ring
  · intro j' _ hne
    refine sub_eq_zero.2 (congrFun (coeffs_pairConf_offset_of_le _ ?_) l)
    rw [le_abs]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact Or.inl (by linarith [ht.1])
    · have : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
      exact Or.inr (by linarith [ht.2])
  · intro j' _
    refine sub_eq_zero.2 (congrFun (coeffs_wordConf_of_notMem _ ?_) l)
    rcases le_or_gt j' (j : ℕ) with h | h
    · have : (j' : ℝ) ≤ (j : ℕ) := Nat.cast_le.2 h
      exact Or.inr (by linarith [ht.1])
    · have : ((j : ℕ) : ℝ) + 1 ≤ j' := by exact_mod_cast h
      exact Or.inl (by linarith [ht.2])

/-- The coefficients of the derivative of the path at a double root. -/
noncomputable def slope (i : Fin n) (l : Fin (n + 1)) : ℂ :=
  -I * (∏ a ∈ (univ.erase i.castSucc).erase i.succ, (X - C (slotRoot a))).coeff l

/-- **Near a double root the path is affine.** -/
theorem coeffPath_eq_affine (i : Fin k → Fin n) (T : ℕ → List (Fin (n + 1 - 1) × Bool)) (j : Fin k)
    {t : ℝ} (ht : |t - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8) (l : Fin (n + 1)) :
    coeffPath i T t l = coeffs (pairConf (i j) 0) l +
      ((t - (2 * (j : ℕ) + 3 / 2) : ℝ) : ℂ) * slope (i j) l := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [coeffPath_eq_event i T j ⟨by linarith, by linarith⟩, coeffs_pairConf, offset_mul_self ht,
    slope]
  ring

/-- The affine rule of the path gives the pair with the offsets `±v`, `v² = I ζ`. -/
theorem coeffs_pairConf_eq_affine (i : Fin n) {v ζ : ℂ} (hv : v * v = I * ζ) (l : Fin (n + 1)) :
    coeffs (pairConf i v) l = coeffs (pairConf i 0) l + ζ * slope i l := by
  rw [coeffs_pairConf, hv, slope]
  ring

end Braid.CrossingPath
