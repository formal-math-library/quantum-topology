import Canon.Analysis.Complex.TopologicalRecursion.PrimeForm
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

open Complex Set Manifold Topology Filter
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

variable {g : ℕ}

/-- `τ = (i)`, the period matrix of the square torus. -/
def tauI : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => I

/-- For `τ = (i)` the characteristic with vectors `a, b` is the point `(a + i b)/2`. -/
theorem thetaCharacteristicPoint_tauI (a b : Fin 1 → ℤ) :
    thetaCharacteristicPoint tauI a b 0 = (a 0 + I * b 0) / 2 := by
  simp only [thetaCharacteristicPoint, tauI, Fin.sum_univ_one, Matrix.of_apply]

/-- `(1 + i)/2` is a characteristic for `τ = i` (`a = b = 1`). -/
theorem isThetaCharacteristic_tauI_half :
    IsThetaCharacteristic tauI (fun _ => (1 + I) / 2) :=
  ⟨fun _ => 1, fun _ => 1, funext fun i => by
    rw [Subsingleton.elim i 0, thetaCharacteristicPoint_tauI]; push_cast; ring⟩

/-- `1/4` is not a characteristic for `τ = i`: characteristics are half periods, not quarter
ones. -/
theorem not_isThetaCharacteristic_tauI_quarter :
    ¬ IsThetaCharacteristic tauI (fun _ => 1 / 4) := by
  rintro ⟨a, b, h⟩
  have h0 := congrFun h 0
  rw [thetaCharacteristicPoint_tauI] at h0
  have h1 : (a 0 : ℂ) + I * b 0 = 1 / 2 := by linear_combination (-2 : ℂ) * h0
  have h2 := congrArg Complex.re h1
  simp only [Fin.isValue, add_re, intCast_re, mul_re, I_re, zero_mul, I_im, intCast_im, mul_zero,
    sub_self, add_zero, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self'] at h2
  have h3 : (2 * a 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * a 0 = 1)
  omega

/-- Degenerate case, genus zero: every `z ∈ ℂ^0` is a characteristic. -/
theorem isThetaCharacteristic_fin_zero (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ) :
    IsThetaCharacteristic τ z :=
  ⟨0, 0, funext fun i => i.elim0⟩

/-- Degenerate case `τ = 0`: the characteristics are the half-integer vectors. -/
theorem isThetaCharacteristic_zero_iff (z : Fin g → ℂ) :
    IsThetaCharacteristic 0 z ↔ ∀ i, ∃ k : ℤ, z i = k / 2 := by
  constructor
  · rintro ⟨a, b, rfl⟩ i
    exact ⟨a i, by simp only [thetaCharacteristicPoint, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]⟩
  · intro h
    choose k hk using h
    exact ⟨k, 0, funext fun i => by simp only [hk, thetaCharacteristicPoint, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]⟩

/-- `(1 + i)/2` is an odd characteristic for `τ = i`: `a·b = 1`. -/
theorem isOddThetaCharacteristic_tauI_half :
    IsOddThetaCharacteristic tauI (fun _ => (1 + I) / 2) :=
  ⟨fun _ => 1, fun _ => 1, funext fun i => by
    rw [Subsingleton.elim i 0, thetaCharacteristicPoint_tauI]; push_cast; ring, ⟨0, by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, mul_one, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_zero, zero_add]⟩⟩

/-- `1/2` is an even characteristic for `τ = i` (`a = 1`, `b = 0` is forced), so not odd. -/
theorem not_isOddThetaCharacteristic_tauI_one_half :
    ¬ IsOddThetaCharacteristic tauI (fun _ => 1 / 2) := by
  rintro ⟨a, b, h, k, hk⟩
  have h0 := congrFun h 0
  rw [thetaCharacteristicPoint_tauI] at h0
  have h1 : (a 0 : ℂ) + I * b 0 = 1 := by linear_combination (-2 : ℂ) * h0
  have hb : b 0 = 0 := by
    have := congrArg Complex.im h1
    simpa only [Fin.isValue, add_im, intCast_im, mul_im, I_re, mul_zero, I_im, intCast_re, one_mul,
      zero_add, one_im, Int.cast_eq_zero] using this
  rw [Fin.sum_univ_one, hb, mul_zero] at hk
  omega

/-- In genus zero there is no odd characteristic (`Σ_∅ a_i b_i = 0`). -/
theorem not_isOddThetaCharacteristic_genus_zero (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ) :
    ¬ IsOddThetaCharacteristic τ z := by
  rintro ⟨a, b, -, k, hk⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hk
  omega

/-- In genus one `θ_{0,0}(v | τ)` is Mathlib's `jacobiTheta₂ v τ`. -/
theorem riemannThetaChar_zero_zero_fin_one (τ : Matrix (Fin 1) (Fin 1) ℂ) (v : Fin 1 → ℂ) :
    riemannThetaChar τ 0 0 v = jacobiTheta₂ (v 0) (τ 0 0) := by
  rw [riemannThetaChar, jacobiTheta₂]
  refine Eq.trans ?_
    ((Equiv.funUnique (Fin 1) ℤ).tsum_eq fun k => jacobiTheta₂_term k (v 0) (τ 0 0))
  refine tsum_congr fun n => ?_
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.sum_univ_one, Pi.zero_apply,
    Int.cast_zero, zero_div, add_zero, jacobiTheta₂_term]
  congr 1
  ring

/-- A characteristic with `b = 0` shifts the argument: `θ_{a,0}(v) = θ(v + a/2)`. -/
theorem riemannThetaChar_charB_zero (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℤ)
    (v : Fin g → ℂ) :
    riemannThetaChar τ a 0 v = riemannThetaChar τ 0 0 (v + fun i => (a i : ℂ) / 2) := by
  simp only [riemannThetaChar, Pi.zero_apply, Pi.add_apply, Int.cast_zero, zero_div, add_zero]

/-- The parity law `θ_z(-v) = e^{-iπ a·b} θ_z(v)` (reindex `n ↦ -n - b`). -/
theorem riemannThetaChar_neg (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ) (v : Fin g → ℂ) :
    riemannThetaChar τ a b (-v) =
      cexp (-(π * I * ((∑ i, a i * b i : ℤ) : ℂ))) * riemannThetaChar τ a b v := by
  unfold riemannThetaChar
  rw [← tsum_mul_left, ← ((Equiv.neg (Fin g → ℤ)).trans (Equiv.subRight b)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, Pi.sub_apply,
    Pi.neg_apply, Int.cast_sub, Int.cast_neg]
  have hq : ∑ i, ∑ j, (-(n i : ℂ) - b i + b i / 2) * τ i j * (-(n j : ℂ) - b j + b j / 2) =
      ∑ i, ∑ j, ((n i : ℂ) + b i / 2) * τ i j * ((n j : ℂ) + b j / 2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hl : ∑ i, (-(n i : ℂ) - b i + b i / 2) * (-v i + a i / 2) =
      ∑ i, ((n i : ℂ) + b i / 2) * (v i + a i / 2) - ((∑ i, n i * a i : ℤ) : ℂ) -
        ((∑ i, a i * b i : ℤ) : ℂ) / 2 := by
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hN : ∀ (N : ℤ) (S L s : ℂ), π * I * S + 2 * π * I * (L - N - s / 2) =
      -(π * I * s) + (π * I * S + 2 * π * I * L) + ((-N : ℤ) : ℂ) * (2 * π * I) := by
    intros; push_cast; ring
  rw [hq, hl, hN, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- At an odd characteristic `θ_z` is an odd function. -/
theorem riemannThetaChar_neg_of_odd (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ)
    (h : Odd (∑ i, a i * b i)) (v : Fin g → ℂ) :
    riemannThetaChar τ a b (-v) = -riemannThetaChar τ a b v := by
  obtain ⟨k, hk⟩ := h
  rw [riemannThetaChar_neg, hk,
    show -(π * I * ((2 * k + 1 : ℤ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) + -(π * I) by
      push_cast; ring,
    Complex.exp_add, exp_int_mul_two_pi_mul_I, Complex.exp_neg, exp_pi_mul_I]
  ring

/-- At an even characteristic `θ_z` is an even function. -/
theorem riemannThetaChar_neg_of_even (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ)
    (h : Even (∑ i, a i * b i)) (v : Fin g → ℂ) :
    riemannThetaChar τ a b (-v) = riemannThetaChar τ a b v := by
  obtain ⟨k, hk⟩ := h
  rw [riemannThetaChar_neg, hk,
    show -(π * I * ((k + k : ℤ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_int_mul_two_pi_mul_I, one_mul]

/-- At an odd characteristic the theta function vanishes at the origin. -/
theorem riemannThetaChar_zero_of_odd (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ)
    (h : Odd (∑ i, a i * b i)) : riemannThetaChar τ a b 0 = 0 := by
  have := riemannThetaChar_neg_of_odd τ a b h 0
  rw [neg_zero] at this
  linear_combination (1 / 2 : ℂ) * this

/-- In genus zero nothing is cut: the fundamental domain is the whole curve. -/
theorem fundamentalDomain_genus_zero {X : Type*} [TopologicalSpace X] (A B : Fin 0 → ℝ → X) :
    fundamentalDomain A B = univ := by
  simp only [fundamentalDomain, iUnion_of_empty, compl_empty]

/-- The cut `A(t) = t` in `ℂ`. -/
def cutA : Fin 1 → ℝ → ℂ := fun _ t => t

/-- The cut `B(t) = t i` in `ℂ`. -/
def cutB : Fin 1 → ℝ → ℂ := fun _ t => t * I

/-- The point `i/2` of the `B`-cut is removed. -/
theorem half_I_not_mem_fundamentalDomain : I / 2 ∉ fundamentalDomain cutA cutB := by
  simp only [fundamentalDomain, mem_compl_iff, not_not, mem_iUnion, mem_union, mem_image]
  exact ⟨0, Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp only [cutB]; push_cast; ring⟩⟩

/-- The point `2 = A(2)` is kept: a cycle is cut only along its trace on `[0, 1]`. -/
theorem two_mem_fundamentalDomain : (2 : ℂ) ∈ fundamentalDomain cutA cutB := by
  intro h
  obtain ⟨i, ⟨t, ht, h⟩ | ⟨t, ht, h⟩⟩ := mem_iUnion.mp h
  · have := congrArg Complex.re h
    simp only [cutA, ofReal_re, re_ofNat] at this
    linarith [ht.2]
  · have := congrArg Complex.re h
    simp only [cutB, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      re_ofNat, OfNat.zero_ne_ofNat] at this

/-- In genus zero `dh_z = 0`. -/
theorem holomorphicFormDh_genus_zero {X : Type*} (τ : Matrix (Fin 0) (Fin 0) ℂ)
    (a b : Fin 0 → ℤ) (du : Fin 0 → X → ℂ) (p : X) : holomorphicFormDh τ a b du p = 0 := by
  simp only [holomorphicFormDh, Finset.univ_eq_empty, Finset.sum_empty]

/-- At an even characteristic `θ_z` is even, so `dh_z` vanishes identically. -/
theorem holomorphicFormDh_eq_zero_of_even {X : Type*} (τ : Matrix (Fin g) (Fin g) ℂ)
    (a b : Fin g → ℤ) (h : Even (∑ i, a i * b i)) (du : Fin g → X → ℂ) (p : X) :
    holomorphicFormDh τ a b du p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfe : (fun t : ℂ => riemannThetaChar τ a b (Pi.single i (-t))) =
      fun t => riemannThetaChar τ a b (Pi.single i t) := funext fun t => by
    rw [Pi.single_neg, riemannThetaChar_neg_of_even τ a b h]
  have hd := deriv_comp_neg (fun t : ℂ => riemannThetaChar τ a b (Pi.single i t)) 0
  simp only [hfe, neg_zero] at hd
  rw [show deriv (fun t : ℂ => riemannThetaChar τ a b (Pi.single i t)) 0 = 0 by
    linear_combination (1 / 2 : ℂ) * hd, mul_zero]

/-- In genus one, `θ_{1,1}(v) = exp(iπτ/4 + iπ(v + 1/2)) θ(v + (1 + τ)/2 | τ)`. -/
theorem riemannThetaChar_one_one_fin_one (τ : Matrix (Fin 1) (Fin 1) ℂ) (v : ℂ) :
    riemannThetaChar τ 1 1 (Pi.single 0 v) = cexp (π * I * τ 0 0 / 4 + π * I * (v + 1 / 2)) *
      jacobiTheta₂ (v + (1 + τ 0 0) / 2) (τ 0 0) := by
  rw [riemannThetaChar, jacobiTheta₂, ← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.funUnique (Fin 1) ℤ).tsum_eq fun k =>
    cexp (π * I * τ 0 0 / 4 + π * I * (v + 1 / 2)) *
      jacobiTheta₂_term k (v + (1 + τ 0 0) / 2) (τ 0 0))
  refine tsum_congr fun n => ?_
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.sum_univ_one, Pi.one_apply,
    Int.cast_one, Pi.single_eq_same, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- Genus one at the odd characteristic `a = b = 1`, against Mathlib's `jacobiTheta₂'`:
`dh_z(p) = du(p) · e^{iπτ/4 + iπ/2} · θ'((1 + τ)/2 | τ)`. -/
theorem holomorphicFormDh_fin_one_one_one {X : Type*} (τ : Matrix (Fin 1) (Fin 1) ℂ)
    (hτ : 0 < (τ 0 0).im) (du : Fin 1 → X → ℂ) (p : X) :
    holomorphicFormDh τ 1 1 du p = du 0 p *
      (cexp (π * I * τ 0 0 / 4 + π * I / 2) * jacobiTheta₂' ((1 + τ 0 0) / 2) (τ 0 0)) := by
  set z₀ := (1 + τ 0 0) / 2
  set E : ℂ → ℂ := fun v => cexp (π * I * τ 0 0 / 4 + π * I * (v + 1 / 2))
  have hE : HasDerivAt E (E 0 * (π * I * 1)) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).add_const (1 / 2 : ℂ)).const_mul (π * I)).const_add
      (π * I * τ 0 0 / 4)).cexp
  have hθ : HasDerivAt (fun v => jacobiTheta₂ (v + z₀) (τ 0 0)) (jacobiTheta₂' z₀ (τ 0 0)) 0 := by
    have h := (hasDerivAt_jacobiTheta₂_fst (0 + z₀) hτ).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).add_const z₀)
    simpa only [zero_add, mul_one, Function.comp_def, id] using h
  have h0 : jacobiTheta₂ z₀ (τ 0 0) = 0 := by
    have h := riemannThetaChar_zero_of_odd τ 1 1 ⟨0, by
      simp only [Fin.sum_univ_one, Pi.one_apply, mul_one, mul_zero, zero_add]⟩
    rw [show (0 : Fin 1 → ℂ) = Pi.single 0 0 from (Pi.single_zero 0).symm,
      riemannThetaChar_one_one_fin_one, zero_add] at h
    simpa only [zero_add] using (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  have hd : HasDerivAt (fun t => E t * jacobiTheta₂ (t + z₀) (τ 0 0))
      (E 0 * (π * I * 1) * jacobiTheta₂ (0 + z₀) (τ 0 0) + E 0 * jacobiTheta₂' z₀ (τ 0 0)) 0 :=
    hE.mul hθ
  rw [holomorphicFormDh, Fin.sum_univ_one,
    show (fun t : ℂ => riemannThetaChar τ 1 1 (Pi.single 0 t)) =
      fun t => E t * jacobiTheta₂ (t + z₀) (τ 0 0) from funext (riemannThetaChar_one_one_fin_one τ),
    hd.deriv]
  simp only [E, zero_add, h0, mul_zero, mul_one, mul_one_div]

/-- At `τ = i` the odd characteristic `a = b = 1` is non-singular: `θ'((1 + i)/2 | i) ≠ 0`. The term
`n = -1` of the series is `2πi`, and the other terms have total norm at most `2π · 2r/(1 - r)²`,
`r = e^{-π} < 1/4`. -/
theorem jacobiTheta₂'_half_I_ne_zero : jacobiTheta₂' ((1 + I) / 2) I ≠ 0 := by
  set r : ℝ := Real.exp (-π)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 / 4 := by
    have h1 := Real.quadratic_le_exp_of_nonneg Real.pi_pos.le
    have h2 : r * Real.exp π = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.two_le_pi, Real.exp_pos π, Real.exp_pos (-π)]
  set f : ℤ → ℂ := fun n => jacobiTheta₂'_term n ((1 + I) / 2) I
  have hS : HasSum f (jacobiTheta₂' ((1 + I) / 2) I) :=
    hasSum_jacobiTheta₂'_term _ (by simp only [I_im, zero_lt_one])
  have hf1 : f (-1) = 2 * π * I := by
    simp only [f, jacobiTheta₂'_term, jacobiTheta₂_term]
    rw [show 2 * π * I * ((-1 : ℤ) : ℂ) * ((1 + I) / 2) + π * I * ((-1 : ℤ) : ℂ) ^ 2 * I =
      -(π * I) by push_cast; ring_nf, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast; ring
  have hbound : ∀ n : ℤ, ‖Function.update f (-1) 0 n‖ ≤ 2 * π * (n.natAbs * r ^ n.natAbs) := by
    intro n
    rcases eq_or_ne n (-1) with rfl | hn
    · rw [Function.update_self, norm_zero]; positivity
    rw [Function.update_of_ne hn]
    simp only [f, jacobiTheta₂'_term, norm_mul, norm_jacobiTheta₂_term, Complex.norm_two, norm_I,
      Complex.norm_of_nonneg Real.pi_pos.le, norm_intCast, mul_one]
    have hk : |(n : ℝ)| ≤ (n : ℝ) ^ 2 + n := by
      have : |n| ≤ n ^ 2 + n := by
        rcases le_or_gt 0 n with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · have : n ≤ -2 := by omega
          rw [abs_of_neg h]; nlinarith
      exact_mod_cast this
    rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs, mul_assoc]
    gcongr
    simp only [I_im, div_ofNat_im, add_im, one_im]
    nlinarith [Real.pi_pos]
  have hr' : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; linarith
  have hpos := hasSum_coe_mul_geometric_of_norm_lt_one hr'
  have hneg : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
    have := (hasSum_nat_add_iff' 1).2 hpos
    simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
      using this
  have hg : HasSum (fun n : ℤ => 2 * π * (n.natAbs * r ^ n.natAbs))
      (2 * π * (r / (1 - r) ^ 2 + r / (1 - r) ^ 2)) := by
    refine HasSum.mul_left _ (HasSum.of_nat_of_neg_add_one ?_ ?_)
    · simpa only [Int.natAbs_natCast] using hpos
    · have : (fun n : ℕ => (((-(n + 1 : ℤ)).natAbs : ℕ) : ℝ) * r ^ (-(n + 1 : ℤ)).natAbs) =
          fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := funext fun n => by
        simp only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast]
      rw [this]; exact hneg
  have hle := (hS.update (-1) 0).norm_le_of_bounded hg hbound
  intro h0
  rw [h0, hf1, zero_sub, add_zero, norm_neg, norm_mul, norm_mul, Complex.norm_two, norm_I,
    Complex.norm_of_nonneg Real.pi_pos.le, mul_one] at hle
  have h1r : (3 / 4 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := by gcongr; linarith
  have : r / (1 - r) ^ 2 < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [Real.pi_pos]

/-- The square lattice `ℤ + ℤ i ⊂ ℂ`. -/
def squareLattice : AddSubgroup ℂ := (Submodule.span ℤ {(1 : ℂ), I}).toAddSubgroup

theorem mem_squareLattice {z : ℂ} : z ∈ squareLattice ↔ ∃ m n : ℤ, (m : ℂ) + n * I = z := by
  simp only [squareLattice, Submodule.mem_toAddSubgroup, Submodule.mem_span_pair, zsmul_eq_mul,
    mul_one]

theorem eq_zero_of_mem_squareLattice {z : ℂ} (hz : z ∈ squareLattice) (h : ‖z‖ < 1) : z = 0 := by
  obtain ⟨m, n, rfl⟩ := mem_squareLattice.1 hz
  have hre := (abs_re_le_norm ((m : ℂ) + n * I)).trans_lt h
  have him := (abs_im_le_norm ((m : ℂ) + n * I)).trans_lt h
  simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hre him
  have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hre)
  have hn : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast him)
  simp only [hm, Int.cast_zero, hn, zero_mul, add_zero]

/-- The square torus `ℂ / (ℤ + ℤ i)`, a compact Riemann surface of genus one. -/
abbrev SquareTorus : Type := ℂ ⧸ squareLattice

namespace SquareTorus

theorem mk_eq_mk_iff {a b : ℂ} : (a : SquareTorus) = b ↔ b - a ∈ squareLattice := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

theorem mk_add_of_mem (z : ℂ) {c : ℂ} (hc : c ∈ squareLattice) :
    ((z + c : ℂ) : SquareTorus) = z :=
  mk_eq_mk_iff.2 (by simpa only [sub_add_cancel_left, neg_mem_iff] using neg_mem hc)

theorem mk_eq_mk_fract (z : ℂ) :
    (z : SquareTorus) = ((Int.fract z.re + Int.fract z.im * I : ℂ) : SquareTorus) := by
  refine mk_eq_mk_iff.2 (mem_squareLattice.2 ⟨-⌊z.re⌋, -⌊z.im⌋, ?_⟩)
  apply Complex.ext <;>
    simp only [Int.cast_neg, neg_mul, add_re, neg_re, intCast_re, mul_re, I_re, mul_zero,
      intCast_im, I_im, mul_one, sub_self, neg_zero, add_zero, sub_re, ofReal_re, ofReal_im,
      Int.fract_sub_self, add_im, neg_im, mul_im, zero_add, sub_im]

theorem injOn_mk_ball (w : ℂ) :
    InjOn (fun z : ℂ => (z : SquareTorus)) (Metric.ball w (1 / 2)) := by
  intro a ha b hb h
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  have : ‖b - a‖ < 1 := by
    calc ‖b - a‖ = ‖(b - w) - (a - w)‖ := by ring_nf
      _ ≤ ‖b - w‖ + ‖a - w‖ := norm_sub_le _ _
      _ < 1 := by linarith
  exact (sub_eq_zero.1 (eq_zero_of_mem_squareLattice (mk_eq_mk_iff.1 h) this)).symm

/-- The chart of the square torus inverting the projection on the disc of radius `1/2` at `w`. -/
def chart (w : ℂ) : OpenPartialHomeomorph SquareTorus ℂ :=
  (OpenPartialHomeomorph.ofContinuousOpen (InjOn.toPartialEquiv _ _ (injOn_mk_ball w))
    QuotientAddGroup.continuous_mk.continuousOn QuotientAddGroup.isOpenMap_coe
    Metric.isOpen_ball).symm

theorem chart_mk {w t : ℂ} (ht : t ∈ Metric.ball w (1 / 2)) : chart w t = t :=
  (chart w).right_inv ht

theorem mk_chart {w : ℂ} {x : SquareTorus} (hx : x ∈ (chart w).source) :
    ((chart w x : ℂ) : SquareTorus) = x :=
  (chart w).left_inv hx

theorem chart_mem_ball {w : ℂ} {x : SquareTorus} (hx : x ∈ (chart w).source) :
    chart w x ∈ Metric.ball w (1 / 2) :=
  (chart w).map_source hx

theorem mk_mem_chart_source (w : ℂ) : (w : SquareTorus) ∈ (chart w).source :=
  ⟨w, Metric.mem_ball_self (by norm_num), rfl⟩

/-- Near each point a chart of the torus composed with the projection is a translation. -/
theorem chart_mk_eventually {w z : ℂ} (hz : (z : SquareTorus) ∈ (chart w).source) :
    ∀ᶠ s : ℂ in 𝓝 z, chart w (s : SquareTorus) = s + (chart w z - z) := by
  have hc : chart w z - z ∈ squareLattice := mk_eq_mk_iff.1 (mk_chart hz).symm
  have h0 : z + (chart w z - z) ∈ Metric.ball w (1 / 2) := by
    simpa only [one_div, add_sub_cancel, Metric.mem_ball] using chart_mem_ball hz
  filter_upwards [(continuous_add_const (chart w z - z)).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds h0)] with s hs
  rw [← mk_add_of_mem s hc]
  exact chart_mk hs

instance : ChartedSpace ℂ SquareTorus where
  atlas := range chart
  chartAt x := chart (Quotient.out x)
  mem_chart_source x := by
    simpa only [QuotientAddGroup.out_eq'] using mk_mem_chart_source (Quotient.out x)
  chart_mem_atlas x := mem_range_self _

instance : IsManifold 𝓘(ℂ) ω SquareTorus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
    inter_univ, Function.id_comp, Function.comp_id]
  intro z hz
  have h : ⇑((chart w).symm ≫ₕ chart w') =ᶠ[𝓝 z]
      fun s => s + (chart w' z - z) := chart_mk_eventually (w := w') (z := z) hz.2
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

theorem extChartAt_symm (x : SquareTorus) :
    ⇑(extChartAt 𝓘(ℂ) x).symm = fun z : ℂ => (z : SquareTorus) := rfl

theorem extChartAt_mk_eventually (x : SquareTorus) {z : ℂ}
    (hz : (z : SquareTorus) ∈ (chartAt ℂ x).source) :
    ∃ c : ℂ, ∀ᶠ s : ℂ in 𝓝 z, extChartAt 𝓘(ℂ) x (s : SquareTorus) = s + c :=
  ⟨_, chart_mk_eventually hz⟩

instance : CompactSpace SquareTorus := by
  refine ⟨?_⟩
  have : (fun z : ℂ => (z : SquareTorus)) '' Metric.closedBall 0 2 = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨_, ?_, (mk_eq_mk_fract z).symm⟩
    rw [mem_closedBall_zero_iff]
    calc ‖((Int.fract z.re : ℝ) : ℂ) + (Int.fract z.im : ℝ) * I‖
        ≤ ‖((Int.fract z.re : ℝ) : ℂ)‖ + ‖((Int.fract z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ ≤ 2 := by
        simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Int.fract_nonneg z.re), abs_of_nonneg (Int.fract_nonneg z.im)]
        linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]
  rw [← this]
  exact (isCompact_closedBall 0 2).image QuotientAddGroup.continuous_mk

instance : ConnectedSpace SquareTorus :=
  QuotientAddGroup.mk_surjective.connectedSpace QuotientAddGroup.continuous_mk

/-- The square lattice is discrete (its only point in the unit ball is `0`). -/
instance : DiscreteTopology squareLattice := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [show ({0} : Set squareLattice) = Subtype.val ⁻¹' Metric.ball 0 1 from
    Set.ext fun z => ⟨fun h => by simp only [Set.mem_singleton_iff.1 h, Set.mem_preimage,
      ZeroMemClass.coe_zero, Metric.mem_ball, dist_self, zero_lt_one], fun h => Subtype.ext
      (eq_zero_of_mem_squareLattice z.2 (mem_ball_zero_iff.1 h))⟩]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

/-- The square torus is Hausdorff: the lattice is discrete, hence closed. -/
instance : T2Space SquareTorus := inferInstance

theorem chartCoeff_one (p : SquareTorus) (z : ℂ) :
    chartCoeff (fun _ : SquareTorus => (1 : ℂ)) p z = 1 := by
  obtain ⟨c, hc⟩ := extChartAt_mk_eventually (z : SquareTorus)
    (mem_chart_source ℂ (z : SquareTorus))
  have hc' : (⇑(extChartAt 𝓘(ℂ) (z : SquareTorus)) ∘ fun s : ℂ => (s : SquareTorus)) =ᶠ[𝓝 z]
      fun s => s + c := hc
  simp only [chartCoeff, extChartAt_symm, one_mul]
  rw [hc'.deriv_eq]
  simp only [differentiableAt_fun_id, differentiableAt_const, deriv_fun_add, deriv_id'',
    deriv_const', add_zero]

theorem integralAlong_one (v : ℂ) :
    integralAlong (fun _ : SquareTorus => (1 : ℂ)) (fun t : ℝ => ((t * v : ℂ) : SquareTorus)) =
      v := by
  have h : ∀ t : ℝ, deriv (⇑(extChartAt 𝓘(ℂ) (((t : ℂ) * v : ℂ) : SquareTorus)) ∘
      fun t : ℝ => (((t : ℂ) * v : ℂ) : SquareTorus)) t = v := fun t => by
    obtain ⟨c, hc⟩ := extChartAt_mk_eventually (((t : ℂ) * v : ℂ) : SquareTorus)
      (mem_chart_source ℂ _)
    have hc' := ((continuous_ofReal.mul continuous_const).tendsto t).eventually hc
    have hd : HasDerivAt (fun s : ℝ => (s : ℂ) * v + c) v t := by
      simpa only [hasDerivAt_add_const_iff, id_eq, ofReal_one, one_mul] using
        (((hasDerivAt_id t).ofReal_comp).mul_const v).add_const c
    exact (hd.congr_of_eventuallyEq hc').deriv
  simp only [integralAlong, one_mul, h]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]

/-- The line `t ↦ t v` in the torus is smooth (`C¹`), read as a map to a real surface. -/
theorem contMDiff_line (v : ℂ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => (((t : ℂ) * v : ℂ) : SquareTorus)) := by
  intro t
  obtain ⟨c, hc⟩ := extChartAt_mk_eventually (((t : ℂ) * v : ℂ) : SquareTorus)
    (mem_chart_source ℂ _)
  have hc' := ((continuous_ofReal.mul continuous_const).tendsto t).eventually hc
  rw [contMDiffAt_iff]
  refine ⟨(QuotientAddGroup.continuous_mk.comp
    (continuous_ofReal.mul continuous_const)).continuousAt, ?_⟩
  have hd : ContDiffAt ℝ 1 (fun s : ℝ => (s : ℂ) * v + c) t :=
    ((ofRealCLM.contDiff.mul contDiff_const).add contDiff_const).contDiffAt
  exact (hd.congr_of_eventuallyEq hc').contDiffWithinAt

/-- On the torus the chart coefficient of a one-form is the form itself (transitions are
translations). -/
theorem chartCoeff_eq (η : SquareTorus → ℂ) (p : SquareTorus) (z : ℂ) :
    chartCoeff η p z = η z := by
  obtain ⟨c, hc⟩ := extChartAt_mk_eventually (z : SquareTorus)
    (mem_chart_source ℂ (z : SquareTorus))
  have hc' : (⇑(extChartAt 𝓘(ℂ) (z : SquareTorus)) ∘ fun s : ℂ => (s : SquareTorus)) =ᶠ[𝓝 z]
      fun s => s + c := hc
  simp only [chartCoeff, extChartAt_symm]
  rw [hc'.deriv_eq, deriv_add_const, deriv_id'', mul_one]

/-- Every holomorphic one-form on the square torus is a constant multiple of `dz` off a discrete
set: Liouville, applied to the normal form of the form pulled back to `ℂ`, which is entire and
periodic. -/
theorem exists_eventuallyEq_const_of_isFirstKind {η : SquareTorus → ℂ} (hη : IsFirstKind η) :
    ∃ c : ℂ, ∀ᶠ x in Filter.codiscrete SquareTorus, η x = c := by
  set F : ℂ → ℂ := fun z => η z
  have hper : ∀ {d : ℂ}, d ∈ squareLattice → F ∘ (· + d) = F :=
    fun hd => funext fun s => congrArg η (mk_add_of_mem s hd)
  have hloc : ∀ z, MeromorphicAt F z ∧ 0 ≤ meromorphicOrderAt F z := fun z => by
    set w := extChartAt 𝓘(ℂ) (z : SquareTorus) (z : SquareTorus)
    have hwz : (w : SquareTorus) = z := extChartAt_to_inv (I := 𝓘(ℂ)) (z : SquareTorus)
    have hw : w - z ∈ squareLattice := by
      simpa only [neg_sub] using neg_mem (mk_eq_mk_iff.1 hwz)
    have h1 := hη.1 (z : SquareTorus)
    have h2 := hη.2 (z : SquareTorus)
    rw [show chartCoeff η (z : SquareTorus) = F from funext (chartCoeff_eq η _)] at h1 h2
    have hzw : z + (w - z) = w := add_sub_cancel z w
    rw [← hper hw]
    refine ⟨meromorphicAt_comp_add_const_iff_meromorphicAt.2 (by rwa [hzw]), ?_⟩
    rwa [meromorphicOrderAt_comp_of_deriv_ne_zero (g := fun s => s + (w - z))
      (analyticAt_id.add analyticAt_const)
      (by simp only [deriv_add_const, deriv_id'', ne_eq, one_ne_zero, not_false_eq_true]), hzw]
  have hM : MeromorphicOn F univ := fun z _ => (hloc z).1
  set G := toMeromorphicNFOn F univ
  have hFG : F =ᶠ[Filter.codiscrete ℂ] G := toMeromorphicNFOn_eqOn_codiscrete hM
  have hG : Differentiable ℂ G := fun z => by
    have hnf := meromorphicNFOn_toMeromorphicNFOn F univ (mem_univ z)
    refine (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt
    rw [meromorphicOrderAt_toMeromorphicNFOn hM (mem_univ z)]
    exact (hloc z).2
  have hev : ∀ z, F =ᶠ[𝓝[≠] z] G := fun z => by
    have h := mem_codiscrete.1 hFG z
    rwa [disjoint_principal_right, compl_compl] at h
  have htend : ∀ z, Tendsto F (𝓝[≠] z) (𝓝 (G z)) := fun z =>
    ((hG z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev z).symm
  have hGper : ∀ {d : ℂ}, d ∈ squareLattice → ∀ z, G (z + d) = G z := fun {d} hd z => by
    have h1 : Tendsto (· + d) (𝓝[≠] z) (𝓝[≠] (z + d)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_add_const d).tendsto z).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun h => hs (add_right_cancel h)
    have h2 := (htend (z + d)).comp h1
    rw [hper hd] at h2
    exact tendsto_nhds_unique h2 (htend z)
  have hGmk : ∀ z : ℂ, G (Quotient.out (z : SquareTorus)) = G z := fun z => by
    simpa only [add_sub_cancel] using
      hGper (mk_eq_mk_iff.1 (QuotientAddGroup.out_eq' (z : SquareTorus)).symm) z
  have hGc : Continuous fun x : SquareTorus => G (Quotient.out x) :=
    (QuotientAddGroup.isQuotientMap_mk squareLattice).continuous_iff.2
      (by simpa only [Function.comp_def, hGmk] using hG.continuous)
  have hb : Bornology.IsBounded (range G) := by
    refine (isCompact_range hGc).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, hGmk z⟩
  obtain ⟨c, hc⟩ := Differentiable.exists_const_forall_eq_of_bounded hG hb
  refine ⟨c, mem_codiscrete.2 fun x => ?_⟩
  rw [disjoint_principal_right, compl_compl]
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hFz : ∀ᶠ s in 𝓝[≠] z, F s = c := by
    filter_upwards [hev z] with s hs
    exact hs.trans (hc s)
  have hx : (z : SquareTorus) ∈ (chart z).source := mk_mem_chart_source z
  have hs : ∀ᶠ y in 𝓝[≠] (z : SquareTorus), y ∈ (chart z).source :=
    nhdsWithin_le_nhds ((chart z).open_source.mem_nhds hx)
  have hte : Tendsto (chart z) (𝓝[≠] (z : SquareTorus)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := ((chart z).continuousAt hx).tendsto
      rw [chart_mk (Metric.mem_ball_self (by norm_num))] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hs, self_mem_nhdsWithin] with y hy hne h
      exact hne (by rw [← mk_chart hy, h]; exact mem_singleton _)
  filter_upwards [hte.eventually hFz, hs] with y hy hys
  rw [← mk_chart hys]
  exact hy

/-- The Abel map of the square torus: the representative in `[0, 1)²`. -/
def abel (x : SquareTorus) : ℂ :=
  Int.fract (Quotient.out x).re + Int.fract (Quotient.out x).im * I

theorem abel_mk (z : ℂ) :
    abel z = Int.fract z.re + Int.fract z.im * I := by
  obtain ⟨m, n, h⟩ := mem_squareLattice.1
    (mk_eq_mk_iff.1 (QuotientAddGroup.out_eq' (z : SquareTorus)).symm)
  have hre := congrArg re h
  have him := congrArg im h
  simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self,
    add_zero, sub_re, add_im, mul_im, zero_add, sub_im] at hre him
  rw [abel, show (Quotient.out (z : SquareTorus)).re = z.re + m by linarith,
    show (Quotient.out (z : SquareTorus)).im = z.im + n by linarith, Int.fract_add_intCast,
    Int.fract_add_intCast]

theorem eventually_floor_eq {x : ℝ} (hx : Int.fract x ≠ 0) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx (by
    rw [← Int.self_sub_floor, ← h, Int.floor_intCast, sub_self])
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- `dh_z` of the square torus at `a = b = 1` for the form `dz`, a constant. -/
def dh : ℂ :=
  ∑ i : Fin 1, deriv (fun t : ℂ => riemannThetaChar tauI 1 1 (Pi.single i t)) 0

/-- `dh_z` of the square torus is nonzero: `a = b = 1` is a non-singular characteristic for
`τ = i`. -/
theorem dh_ne_zero : dh ≠ 0 := by
  have h := holomorphicFormDh_fin_one_one_one (X := Unit) tauI
    (by simp only [tauI, Matrix.of_apply, I_im, zero_lt_one]) (fun _ _ => 1) ()
  simp only [holomorphicFormDh, Fin.sum_univ_one, one_mul] at h
  rw [dh, Fin.sum_univ_one, h]
  exact mul_ne_zero (Complex.exp_ne_zero _) jacobiTheta₂'_half_I_ne_zero

/-- A straight loop in a direction of length `1` is simple. -/
theorem injOn_line {v : ℂ} (hv : ‖v‖ = 1) :
    InjOn (fun t : ℝ => ((t * v : ℂ) : SquareTorus)) (Ico 0 1) := by
  intro s hs t ht h
  have h0 := eq_zero_of_mem_squareLattice (mk_eq_mk_iff.1 h) (by
    rw [← sub_mul, norm_mul, hv, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
  rw [← sub_mul] at h0
  have hv0 : v ≠ 0 := fun h => by simp only [h, norm_zero, zero_ne_one] at hv
  exact (ofReal_injective (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hv0))).symm

/-- The loops `A(t) = t` and `B(t) = t i` meet only at the origin. -/
theorem eq_zero_of_line_eq {s t : ℝ} (h : ((s : ℂ) : SquareTorus) = ((t * I : ℂ) : SquareTorus)) :
    ((s : ℂ) : SquareTorus) = ((0 : ℂ) : SquareTorus) := by
  obtain ⟨m, n, hmn⟩ := mem_squareLattice.1 (mk_eq_mk_iff.1 h)
  have hre := congrArg re hmn
  simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self,
    add_zero, sub_re, ofReal_re, ofReal_im, zero_sub] at hre
  refine mk_eq_mk_iff.2 (mem_squareLattice.2 ⟨m, 0, ?_⟩)
  rw [Int.cast_zero, zero_mul, add_zero, zero_sub, ← ofReal_neg, ← hre, ofReal_intCast]

/-- Prime form data on the square torus: cycles `A(t) = t`, `B(t) = t i`, the form `dz`,
`τ = (i)`, the odd characteristic `a = b = 1`, the Abel map to `[0, 1)²` and a constant square root
of `dh_z`: the genus-one prime form `θ_1(p - q, τ) / (θ_1'(0, τ) √(dp dq))` of the source's §3.2 on
the square torus `ℂ/(ℤ + ℤ i)`, with `θ_z` for `a = b = 1` playing the role of `θ_1`.
See more: eynard-orantin-topological-recursion, §3.2, unnumbered, eq. (3-45). -/
def primeFormData : PrimeFormData SquareTorus 1 where
  compactSpace := inferInstance
  connectedSpace := inferInstance
  t2Space := inferInstance
  cycleA := fun _ t => ((t : ℂ) : SquareTorus)
  cycleB := fun _ t => ((t * I : ℂ) : SquareTorus)
  continuous_cycleA := fun _ => QuotientAddGroup.continuous_mk.comp continuous_ofReal
  continuous_cycleB := fun _ =>
    QuotientAddGroup.continuous_mk.comp (continuous_ofReal.mul continuous_const)
  contMDiffOn_cycleA := fun _ => by
    simpa only [mul_one] using (contMDiff_line 1).contMDiffOn
  contMDiffOn_cycleB := fun _ => (contMDiff_line I).contMDiffOn
  cycleA_zero := fun _ => mk_eq_mk_iff.2 (mem_squareLattice.2 ⟨1, 0, by
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, ofReal_one, ofReal_zero, sub_zero]⟩)
  cycleB_zero := fun _ => mk_eq_mk_iff.2 (mem_squareLattice.2 ⟨0, 1, by
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, ofReal_one, ofReal_zero, zero_mul,
      sub_zero]⟩)
  injOn_cycleA := fun _ => by simpa only [mul_one] using injOn_line norm_one
  injOn_cycleB := fun _ => injOn_line norm_I
  existsUnique_mem_inter := fun _ => by
    refine ⟨((0 : ℂ) : SquareTorus), ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [ofReal_zero]⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [ofReal_zero, zero_mul]⟩⟩, ?_⟩
    rintro _ ⟨⟨s, -, rfl⟩, t, -, h⟩
    exact eq_zero_of_line_eq h.symm
  disjoint_cycles := fun i j hij => absurd (Subsingleton.elim i j) hij
  form := fun _ _ => 1
  isFirstKind_form := fun _ => by
    simp only [IsFirstKind, IsMeromorphicForm, show ∀ p,
      chartCoeff (fun _ : SquareTorus => (1 : ℂ)) p = fun _ => 1 from
        fun p => funext (chartCoeff_one p)]
    exact ⟨fun _ => MeromorphicAt.const 1 _, fun _ => analyticAt_const.meromorphicOrderAt_nonneg⟩
  exists_eventuallyEq_sum_of_isFirstKind := fun η hη => by
    obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_isFirstKind hη
    exact ⟨fun _ => c, by simpa only [Fin.sum_univ_one, mul_one] using hc⟩
  integralAlong_cycleA := fun i j => by
    simpa only [Subsingleton.elim i j, ↓reduceIte, mul_one] using integralAlong_one 1
  periodMatrix := tauI
  integralAlong_cycleB := fun i j => integralAlong_one I
  isSymm_periodMatrix := Matrix.IsSymm.ext fun _ _ => rfl
  posDef_im_periodMatrix := by
    rw [show tauI.map im = 1 by
      ext i j; fin_cases i; fin_cases j
      simp only [tauI, Fin.zero_eta, Fin.isValue, Matrix.map_apply, Matrix.of_apply, I_im,
        Matrix.one_apply_eq]]
    exact Matrix.PosDef.one
  charA := 1
  charB := 1
  odd := ⟨0, by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Pi.one_apply,
    mul_one, Finset.sum_const, Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_zero,
    zero_add]⟩
  nonsingular := ⟨0, by simpa only [dh, Fin.sum_univ_one] using dh_ne_zero⟩
  abel := fun x _ => SquareTorus.abel x
  hasDerivAt_abel := fun i p hp => by
    set z := extChartAt 𝓘(ℂ) p p
    have hz : (z : SquareTorus) = p := extChartAt_to_inv (I := 𝓘(ℂ)) p
    have hre : Int.fract z.re ≠ 0 := fun h => hp (mem_iUnion.2 ⟨0, Or.inr
      ⟨Int.fract z.im, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
        rw [← hz, mk_eq_mk_fract z, h]; simp only [ofReal_zero, zero_add]⟩⟩)
    have him : Int.fract z.im ≠ 0 := fun h => hp (mem_iUnion.2 ⟨0, Or.inl
      ⟨Int.fract z.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
        rw [← hz, mk_eq_mk_fract z, h]; simp only [ofReal_zero, zero_mul, add_zero]⟩⟩)
    have hd : HasDerivAt (fun s : ℂ => s - (⌊z.re⌋ + ⌊z.im⌋ * I)) 1 z :=
      (hasDerivAt_id z).sub_const _
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_re.continuousAt.eventually (eventually_floor_eq hre),
      continuous_im.continuousAt.eventually (eventually_floor_eq him)] with s h1 h2
    simp only [extChartAt_symm, abel_mk, ← Int.self_sub_floor, h1, h2]
    apply Complex.ext <;>
      simp only [ofReal_sub, ofReal_intCast, add_re, sub_re, ofReal_re, intCast_re, mul_re, I_re,
        mul_zero, sub_im, ofReal_im, intCast_im, sub_self, I_im, mul_one, add_zero, add_im, mul_im,
        zero_add]
  sqrtDh := fun _ => dh ^ (2⁻¹ : ℂ)
  sqrtDh_sq := fun p _ => by
    rw [show holomorphicFormDh tauI 1 1 (fun _ _ => (1 : ℂ)) p = dh by
      simp only [holomorphicFormDh, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, one_mul,
        Finset.sum_singleton, dh]]
    exact_mod_cast Complex.cpow_ofNat_inv_pow dh 2
  isHolomorphicHalfForm_sqrtDh := fun _ _ =>
    ⟨fun _ => dh ^ (2⁻¹ : ℂ), analyticAt_const, .of_forall fun _ _ => rfl⟩

/-- The non-singular characteristic of the square torus data gives `dh_z` with no zero at all, so
`E(p, q)` is not the junk value `θ_z/0` anywhere on the fundamental domain. -/
theorem holomorphicFormDh_ne_zero (p : SquareTorus) :
    holomorphicFormDh primeFormData.periodMatrix primeFormData.charA primeFormData.charB
      primeFormData.form p ≠ 0 := by
  simpa only [holomorphicFormDh, primeFormData, one_mul, dh] using dh_ne_zero

/-- A straight `A`-cycle of prime form data on the square torus runs once round the torus:
`A(t) = 2t` is not allowed, although with `dz/2` for `dz` it has the right periods. -/
theorem natAbs_eq_one_of_cycleA (D : PrimeFormData SquareTorus 1) (n : ℤ)
    (h : ∀ t : ℝ, D.cycleA 0 t = ((t * n : ℂ) : SquareTorus)) : n.natAbs = 1 := by
  have hint {t : ℝ} {m : ℤ} (ht : t * n = m) : D.cycleA 0 t = D.cycleA 0 0 := by
    rw [h, h, show (t : ℂ) * n = m by exact_mod_cast congrArg ((↑) : ℝ → ℂ) ht]
    exact mk_eq_mk_iff.2 (mem_squareLattice.2 ⟨-m, 0, by push_cast; ring⟩)
  have key {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {m : ℤ} (hm : t * n = m) : t = 0 :=
    D.injOn_cycleA 0 ht ⟨le_rfl, zero_lt_one⟩ (hint hm)
  by_contra hn
  rcases eq_or_ne n 0 with rfl | h0
  · exact absurd (key (t := 1 / 2) (m := 0) ⟨by norm_num, by norm_num⟩ (by simp)) (by norm_num)
  · have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by
      have : 2 ≤ n.natAbs := by omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
    have hpos : 0 < |(n : ℝ)| := by linarith
    refine absurd (key (t := |(n : ℝ)|⁻¹) (m := n.sign) ⟨by positivity, inv_lt_one_of_one_lt₀
      (by linarith)⟩ ?_) (by positivity)
    rw [inv_mul_eq_div, div_eq_iff hpos.ne', ← Int.cast_abs, ← Int.cast_mul, Int.sign_mul_abs]

/-- On the square torus a holomorphic half-order differential is continuous on its domain: its sign
does not jump. -/
theorem continuousAt_of_isHolomorphicHalfForm {σ : SquareTorus → ℂ} {U : Set SquareTorus}
    (h : IsHolomorphicHalfForm σ U) {p : SquareTorus} (hp : p ∈ U) : ContinuousAt σ p := by
  obtain ⟨s, hs, he⟩ := h p hp
  refine (hs.continuousAt.comp (continuousAt_extChartAt p)).congr ?_
  filter_upwards [he, extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p] with q hq hqs
  have hz : ((extChartAt 𝓘(ℂ) q q : ℂ) : SquareTorus) = q := extChartAt_to_inv (I := 𝓘(ℂ)) q
  obtain ⟨c, hc⟩ := extChartAt_mk_eventually p (z := extChartAt 𝓘(ℂ) q q)
    (by rwa [hz, ← extChartAt_source 𝓘(ℂ)])
  exact (hq ((EventuallyEq.deriv_eq hc).trans (by rw [deriv_add_const, deriv_id'']))).symm

end SquareTorus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- `E(p, p) = 0`. -/
theorem PrimeFormData.primeForm_self (D : PrimeFormData X g) (p : X) : D.primeForm p p = 0 := by
  rw [PrimeFormData.primeForm, sub_self, riemannThetaChar_zero_of_odd _ _ _ D.odd, zero_div]

/-- `E(q, p) = -E(p, q)`. -/
theorem PrimeFormData.primeForm_swap (D : PrimeFormData X g) (p q : X) :
    D.primeForm q p = -D.primeForm p q := by
  rw [PrimeFormData.primeForm, PrimeFormData.primeForm, ← neg_sub (D.abel p),
    riemannThetaChar_neg_of_odd _ _ _ D.odd, mul_comm (D.sqrtDh q), neg_div]

/-- No `A`-cycle runs twice round a loop `γ`. -/
theorem PrimeFormData.cycleA_ne_two_mul (D : PrimeFormData X g) (i : Fin g) (γ : ℝ → X)
    (hγ : γ 0 = γ 1) : D.cycleA i ≠ fun t => γ (2 * t) := fun h => by
  have h0 : (0 : ℝ) = 1 / 2 := D.injOn_cycleA i ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
    (by simp only [h, mul_zero, mul_one_div_cancel (two_ne_zero (α := ℝ)), hγ])
  norm_num at h0

/-- In genus zero there are no prime form data: the theta formula needs an odd characteristic. -/
theorem PrimeFormData.isEmpty_genus_zero : IsEmpty (PrimeFormData X 0) :=
  ⟨fun D => by
    obtain ⟨k, hk⟩ := D.odd
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hk
    omega⟩

/-- Non-vacuity: prime form data exist on a compact curve of genus one, the square torus. -/
theorem PrimeFormData.nonempty_squareTorus : Nonempty (PrimeFormData SquareTorus 1) :=
  ⟨SquareTorus.primeFormData⟩

/-- A holomorphic half-order differential on `ℂ` is continuous in the coordinate `z`. -/
theorem IsHolomorphicHalfForm.continuous {σ : ℂ → ℂ} (h : IsHolomorphicHalfForm σ univ) :
    Continuous σ := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨s, hs, he⟩ := h p (mem_univ p)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    CompTriple.comp_eq, id_eq, deriv_id', forall_const] at hs he
  exact hs.continuousAt.congr (EventuallyEq.symm he)

/-- The square root of `dz` on `ℂ` that is `1` at the origin and `-1` elsewhere is not allowed. -/
theorem not_isHolomorphicHalfForm_update :
    ¬ IsHolomorphicHalfForm (Function.update (fun _ : ℂ => (-1 : ℂ)) 0 1) univ := fun h => by
  have h1 := h.continuous.continuousAt (x := 0)
  rw [continuousAt_update_same] at h1
  exact absurd (tendsto_nhds_unique h1 tendsto_const_nhds) (by norm_num)

/-- On the sphere in the affine coordinate `z`, `E(z, w) = z - w` for both branches of
`√(dz)`. -/
theorem GenusZeroPrimeFormData.primeForm_eq_sub (D : GenusZeroPrimeFormData ℂ)
    (hD : D.coord = id) (z w : ℂ) : D.primeForm z w = z - w := by
  have hs := D.isHolomorphicHalfForm_sqrtDCoord.continuous
  have hsq : ∀ p, D.sqrtDCoord p * D.sqrtDCoord p = 1 := fun p => by
    rw [← sq, D.sqrtDCoord_sq, hD, extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, CompTriple.comp_eq, id_eq, deriv_id']
  have hc := isPreconnected_univ.constant_of_mapsTo (Set.toFinite {(1 : ℂ), -1}).isDiscrete
    hs.continuousOn (fun p _ => mul_self_eq_one_iff.1 (hsq p)) (mem_univ z) (mem_univ w)
  rw [GenusZeroPrimeFormData.primeForm, hD, hc, hsq, div_one, id, id]

/-- The affine coordinate `z` of the sphere with the square root `1` of `dz`: the genus-zero prime
form `E(p, q) = (p - q)/√(dp dq)` of the source's §3.2 on the rational parametrization `ℂ`.
See more: eynard-orantin-topological-recursion, §3.2, unnumbered, eq. (3-42). -/
def GenusZeroPrimeFormData.affine : GenusZeroPrimeFormData ℂ where
  coord := id
  analyticAt_coord := fun p => by rw [extChartAt_model_space_eq_id]; exact analyticAt_id
  injective_coord := Function.injective_id
  sqrtDCoord := fun _ => 1
  sqrtDCoord_sq := fun p => by
    rw [extChartAt_model_space_eq_id]
    simp only [one_pow, PartialEquiv.refl_symm, PartialEquiv.refl_coe, CompTriple.comp_eq, id_eq,
      deriv_id']
  isHolomorphicHalfForm_sqrtDCoord := fun _ _ =>
    ⟨fun _ => 1, analyticAt_const, .of_forall fun _ _ => rfl⟩

/-- In the affine coordinate, `E(z, w) = z - w`. -/
theorem GenusZeroPrimeFormData.affine_primeForm (z w : ℂ) :
    GenusZeroPrimeFormData.affine.primeForm z w = z - w :=
  GenusZeroPrimeFormData.primeForm_eq_sub _ rfl z w

/-- The genus-zero prime form data of the sphere in its affine coordinate `z` with `√(dz) = 1`
(`GenusZeroPrimeFormData.affine`); its
prime form is `E(z, w) = z - w` (`GenusZeroPrimeFormData.affine_primeForm`).
Catalogue: qt-def-prime-form. -/
def genusZeroAffine : GenusZeroPrimeFormData ℂ := GenusZeroPrimeFormData.affine

namespace SquareTorus

/-- Agreement with the source's normalized holomorphic differentials in genus one: on the square
torus, a one-form `η` is holomorphic (its coefficient `chartCoeff η p` in the chart at every `p` is
analytic) with `∮_A η = 1` on the `A`-cycle of `primeFormData` iff `η = dz`. So the normalized
basis `du_1` with `∮_{A} du_1 = 1` exists and is unique, and it is the form of `primeFormData`.
Catalogue: qt-def-holomorphic-differentials-of-the-first-kind-normalized. -/
theorem analyticAt_chartCoeff_and_integralAlong_iff (η : SquareTorus → ℂ) :
    ((∀ p, AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) ∧
      integralAlong η (primeFormData.cycleA 0) = 1) ↔ η = fun _ => 1 := by
  have h1 : integralAlong (fun _ : SquareTorus => (1 : ℂ)) (fun t : ℝ => ((t : ℂ) : SquareTorus))
      = 1 := by
    simpa only [mul_one] using integralAlong_one 1
  constructor
  · rintro ⟨hη, hA⟩
    change integralAlong η (fun t : ℝ => ((t : ℂ) : SquareTorus)) = 1 at hA
    set F : ℂ → ℂ := fun z => η z
    have hper : ∀ {d : ℂ}, d ∈ squareLattice → ∀ s, F (s + d) = F s :=
      fun hd s => congrArg η (mk_add_of_mem s hd)
    have hF : Differentiable ℂ F := fun z => by
      set w := extChartAt 𝓘(ℂ) (z : SquareTorus) (z : SquareTorus)
      have hwz : (w : SquareTorus) = z := extChartAt_to_inv (I := 𝓘(ℂ)) (z : SquareTorus)
      have hw : w - z ∈ squareLattice := by
        simpa only [neg_sub] using neg_mem (mk_eq_mk_iff.1 hwz)
      have ha := hη (z : SquareTorus)
      rw [show chartCoeff η (z : SquareTorus) = F from funext (chartCoeff_eq η _)] at ha
      have hd : DifferentiableAt ℂ F (z + (w - z)) := by
        rw [add_sub_cancel]; exact ha.differentiableAt
      have hc := hd.comp z (differentiableAt_id.add_const (w - z))
      rwa [show F ∘ (fun s => id s + (w - z)) = F from funext fun s => hper hw s] at hc
    have hηc : Continuous η :=
      (QuotientAddGroup.isQuotientMap_mk squareLattice).continuous_iff.2 hF.continuous
    have hb : Bornology.IsBounded (range F) := by
      refine (isCompact_range hηc).isBounded.subset ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := Differentiable.exists_const_forall_eq_of_bounded hF hb
    have hηeq : η = fun _ => c := funext fun x => by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact hc z
    have h2 : integralAlong (fun _ : SquareTorus => c) (fun t : ℝ => ((t : ℂ) : SquareTorus)) =
        c * integralAlong (fun _ : SquareTorus => (1 : ℂ))
          (fun t : ℝ => ((t : ℂ) : SquareTorus)) := by
      simp only [integralAlong, one_mul, intervalIntegral.integral_const_mul]
    rw [hηeq, h2, h1, mul_one] at hA
    rw [hηeq, hA]
  · rintro rfl
    refine ⟨fun p => ?_, h1⟩
    rw [show chartCoeff (fun _ : SquareTorus => (1 : ℂ)) p = fun _ => 1 from
      funext (chartCoeff_one p)]
    exact analyticAt_const

end SquareTorus

end TopologicalRecursion
