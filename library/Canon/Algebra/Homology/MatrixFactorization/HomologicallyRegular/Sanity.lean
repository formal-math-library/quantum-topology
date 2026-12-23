import Canon.Algebra.Homology.MatrixFactorization.HomologicallyRegular
import Canon.Lemmas.MatrixFactorization.DuplexRankOne
import Canon.Lemmas.MatrixFactorization.ZeroDifferential
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.LinearCombination

/-!
# Tests for homologically regular pairs

The empty pair and one pair are worked out for every duplex; the source's examples for the ring
itself follow, with modules, a ring that is not a domain, and a factorization whose potential
is not zero.
-/

namespace Duplex

universe u

namespace HomologicallyRegularSanity

variable {R : Type u} [CommRing R] {w : R} (M : Duplex.{u} R w)

/-! ### The conditions for every duplex -/

/-- The first condition: a homologically `M`-regular pair has `a b = -w`. -/
theorem sum_mul_eq_neg {m : ℕ} (a b : Fin m → R) (h : M.IsHomologicallyRegular a b) :
    ∑ i, a i * b i = -w := by
  obtain ⟨h, -⟩ := h
  exact eq_neg_of_add_eq_zero_right h

/-- The case of the empty pair: it is homologically `M`-regular if and only if `w = 0`,
`H⁰(M) ≠ 0` and `H¹(M) = 0`. -/
theorem isHomologicallyRegular_zero_iff (a b : Fin 0 → R) :
    M.IsHomologicallyRegular a b ↔ w = 0 ∧ ¬ LinearMap.ker M.d₀ ≤ LinearMap.range M.d₁ ∧
      LinearMap.ker M.d₁ ≤ LinearMap.range M.d₀ := by
  have hsum : ∑ i, a i * b i = 0 := Fin.sum_univ_zero _
  constructor
  · rintro ⟨h, h2, h3⟩
    refine ⟨by rw [hsum, add_zero] at h; exact h, ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_zero_iff] at h2
    · rwa [ker_d₁_le_range_d₀_tensorProduct_zero_iff] at h3
  · rintro ⟨h, h2, h3⟩
    have h' : w + ∑ i, a i * b i = 0 := by rw [hsum, add_zero]; exact h
    refine ⟨h', ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_zero_iff]
    · rwa [ker_d₁_le_range_d₀_tensorProduct_zero_iff]

/-- The case of one pair: `M ⊗ {a, b}` is `M⁰ ⊕ M¹ → M⁰ ⊕ M¹ → M⁰ ⊕ M¹` with the maps
`(x, y) ↦ (a x + d y, d x - b y)` and `(x, y) ↦ (b x + d y, d x - a y)`. So `(a, b)` is
homologically `M`-regular if and only if `a b = -w`, some `(x, y)` with `a x + d y = 0` and
`d x = b y` is not of the form `(b x' + d y', d x' - a y')`, and every `(x, y)` with
`b x + d y = 0` and `d x = a y` is of the form `(a x' + d y', d x' - b y')`. -/
theorem isHomologicallyRegular_one_iff (a b : Fin 1 → R) :
    M.IsHomologicallyRegular a b ↔ w + a 0 * b 0 = 0 ∧
      (∃ (x : M.X₀) (y : M.X₁), a 0 • x + M.d₁ y = 0 ∧ M.d₀ x - b 0 • y = 0 ∧
        ∀ (x' : M.X₀) (y' : M.X₁), ¬ (b 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - a 0 • y' = y)) ∧
      ∀ (x : M.X₀) (y : M.X₁), b 0 • x + M.d₁ y = 0 → M.d₀ x - a 0 • y = 0 →
        ∃ (x' : M.X₀) (y' : M.X₁), a 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - b 0 • y' = y := by
  have hsum : a 0 * b 0 = ∑ i, a i * b i := (Fin.sum_univ_one fun i => a i * b i).symm
  have h0 : (∃ (x : M.X₀) (y : M.X₁), a 0 • x + M.d₁ y = 0 ∧ M.d₀ x - b 0 • y = 0 ∧
        ∀ (x' : M.X₀) (y' : M.X₁), ¬ (b 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - a 0 • y' = y)) ↔
      ¬ ∀ (x : M.X₀) (y : M.X₁), a 0 • x + M.d₁ y = 0 → M.d₀ x - b 0 • y = 0 →
        ∃ (x' : M.X₀) (y' : M.X₁), b 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - a 0 • y' = y := by
    push Not
    rfl
  rw [h0]
  constructor
  · rintro ⟨h, h2, h3⟩
    refine ⟨by rw [hsum]; exact h, ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_one_iff] at h2
    · rwa [ker_d₁_le_range_d₀_tensorProduct_one_iff] at h3
  · rintro ⟨h, h2, h3⟩
    have h' : w + ∑ i, a i * b i = 0 := by rw [← hsum]; exact h
    refine ⟨h', ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_one_iff]
    · rwa [ker_d₁_le_range_d₀_tensorProduct_one_iff]

/-! ### Duplexes concentrated in degree `0`, and modules -/

/-- For a duplex `M` with `M¹ = 0`, the empty pair is homologically `M`-regular exactly when
`w = 0` and `M⁰ ≠ 0`. -/
theorem isHomologicallyRegular_zero_iff_of_subsingleton [Subsingleton M.X₁] (a b : Fin 0 → R) :
    M.IsHomologicallyRegular a b ↔ w = 0 ∧ Nontrivial M.X₀ := by
  rw [isHomologicallyRegular_zero_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, -⟩
    by_contra hP
    rw [not_nontrivial_iff_subsingleton] at hP
    exact h fun x _ => ⟨0, Subsingleton.elim _ _⟩
  · intro hP
    refine ⟨fun h => ?_, fun y _ => ⟨0, Subsingleton.elim _ _⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : M.X₀)
    obtain ⟨y, hy⟩ := h (show x ∈ LinearMap.ker M.d₀ from Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hx hy.symm

/-- For a duplex `M` with `M¹ = 0`, one pair `(a, b)` is homologically `M`-regular exactly when
`a b = -w`, some element of `M⁰` killed by `a` is not a multiple of `b`, and every element of
`M⁰` killed by `b` is a multiple of `a`: `H⁰ = ker a / b M⁰ ≠ 0` and `H¹ = ker b / a M⁰ = 0`. -/
theorem isHomologicallyRegular_one_iff_of_subsingleton [Subsingleton M.X₁] (a b : Fin 1 → R) :
    M.IsHomologicallyRegular a b ↔ w + a 0 * b 0 = 0 ∧
      (∃ x : M.X₀, a 0 • x = 0 ∧ ∀ y : M.X₀, b 0 • y ≠ x) ∧
        ∀ x : M.X₀, b 0 • x = 0 → ∃ y : M.X₀, a 0 • y = x := by
  have hsum : a 0 * b 0 = ∑ i, a i * b i := (Fin.sum_univ_one fun i => a i * b i).symm
  have h0 : (∃ x : M.X₀, a 0 • x = 0 ∧ ∀ y : M.X₀, b 0 • y ≠ x) ↔
      ¬ ∀ x : M.X₀, a 0 • x = 0 → ∃ y : M.X₀, b 0 • y = x := by
    push Not
    rfl
  rw [h0]
  constructor
  · rintro ⟨h, h2, h3⟩
    refine ⟨by rw [hsum]; exact h, ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_one_iff_of_subsingleton] at h2
    · rwa [ker_d₁_le_range_d₀_tensorProduct_one_iff_of_subsingleton] at h3
  · rintro ⟨h, h2, h3⟩
    have h' : w + ∑ i, a i * b i = 0 := by rw [← hsum]; exact h
    refine ⟨h', ?_, ?_⟩
    · rwa [ker_d₀_le_range_d₁_tensorProduct_one_iff_of_subsingleton]
    · rwa [ker_d₁_le_range_d₀_tensorProduct_one_iff_of_subsingleton]

/-- The empty pair is homologically `P`-regular exactly when the module `P` is not zero. -/
theorem isHomologicallyRegular_ofModule_zero_iff (P : ModuleCat.{u} R) (a b : Fin 0 → R) :
    (withZeroDifferential P (ModuleCat.of _ PUnit)).IsHomologicallyRegular a b ↔ Nontrivial P := by
  have : Subsingleton (withZeroDifferential P (ModuleCat.of _ PUnit)).X₁ := inferInstanceAs (Subsingleton PUnit)
  have h := isHomologicallyRegular_zero_iff_of_subsingleton (withZeroDifferential P (ModuleCat.of _ PUnit)) a b
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- One pair `(a, b)` is homologically `P`-regular, for a module `P`, exactly when `a b = 0`,
some element of `P` killed by `a` is not a multiple of `b`, and every element of `P` killed by
`b` is a multiple of `a`: `H⁰ = ker a / b P ≠ 0` and `H¹ = ker b / a P = 0`. -/
theorem isHomologicallyRegular_ofModule_one_iff (P : ModuleCat.{u} R) (a b : Fin 1 → R) :
    (withZeroDifferential P (ModuleCat.of _ PUnit)).IsHomologicallyRegular a b ↔ a 0 * b 0 = 0 ∧
      (∃ x : P, a 0 • x = 0 ∧ ∀ y : P, b 0 • y ≠ x) ∧
        ∀ x : P, b 0 • x = 0 → ∃ y : P, a 0 • y = x := by
  have : Subsingleton (withZeroDifferential P (ModuleCat.of _ PUnit)).X₁ := inferInstanceAs (Subsingleton PUnit)
  have h := isHomologicallyRegular_one_iff_of_subsingleton (withZeroDifferential P (ModuleCat.of _ PUnit)) a b
  rw [zero_add] at h
  exact h

/-! ### The ring itself -/

/-- The source's example: one pair `(a, b)` is homologically `R`-regular exactly when
`a b = 0`, `a R` is the annihilator of `b`, and `b R` is a proper subset of the annihilator of
`a`. -/
theorem isHomologicallyRegular_self_one_iff (a b : Fin 1 → R) :
    (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).IsHomologicallyRegular a b ↔ a 0 * b 0 = 0 ∧
      Ideal.span {a 0} = (Ideal.span {b 0}).annihilator ∧
        Ideal.span {b 0} < (Ideal.span {a 0}).annihilator := by
  rw [isHomologicallyRegular_ofModule_one_iff]
  refine and_congr_right fun hab => ?_
  have hab' : b 0 * a 0 = 0 := by rw [mul_comm, hab]
  have hle₁ : Ideal.span {a 0} ≤ (Ideal.span {b 0}).annihilator := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Submodule.mem_annihilator_span_singleton _ _).2 hab
  have hle₂ : Ideal.span {b 0} ≤ (Ideal.span {a 0}).annihilator := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Submodule.mem_annihilator_span_singleton _ _).2 hab'
  constructor
  · rintro ⟨⟨x, hx, hx'⟩, h⟩
    refine ⟨le_antisymm hle₁ fun x hx => ?_, lt_of_le_of_ne hle₂ fun heq => ?_⟩
    · obtain ⟨y, hy⟩ := h x (by
        rw [smul_eq_mul, mul_comm]; exact (Submodule.mem_annihilator_span_singleton _ _).1 hx)
      exact Ideal.mem_span_singleton'.2 ⟨y, by rw [mul_comm]; exact hy⟩
    · have hx₁ : x ∈ (Ideal.span {a 0}).annihilator :=
        (Submodule.mem_annihilator_span_singleton _ _).2 (by
          rw [smul_eq_mul, mul_comm]; exact hx)
      rw [← heq] at hx₁
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx₁
      exact hx' y (by rw [smul_eq_mul, mul_comm]; exact hy)
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, hx'⟩ := SetLike.exists_of_lt h₂
      refine ⟨x, ?_, fun y hy => hx' (Ideal.mem_span_singleton'.2 ⟨y, ?_⟩)⟩
      · rw [smul_eq_mul, mul_comm]
        exact (Submodule.mem_annihilator_span_singleton _ _).1 hx
      · rw [mul_comm]; exact hy
    · have hx₁ : x ∈ (Ideal.span {b 0}).annihilator :=
        (Submodule.mem_annihilator_span_singleton _ _).2 (by
          rw [smul_eq_mul, mul_comm]; exact hx)
      rw [← h₁] at hx₁
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx₁
      exact ⟨y, by rw [smul_eq_mul, mul_comm]; exact hy⟩

/-- Over a domain, one pair `(a, b)` is homologically `R`-regular exactly when `a = 0` and `b`
is neither zero nor invertible. -/
theorem isHomologicallyRegular_self_one_iff_of_isDomain [IsDomain R] (a b : Fin 1 → R) :
    (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).IsHomologicallyRegular a b ↔
      a 0 = 0 ∧ b 0 ≠ 0 ∧ ¬ IsUnit (b 0) := by
  rw [isHomologicallyRegular_ofModule_one_iff]
  constructor
  · rintro ⟨-, ⟨x, hx, hx'⟩, h⟩
    have hx₀ : x ≠ 0 := fun h0 => hx' 0 (by rw [h0]; exact smul_zero _)
    have ha : a 0 = 0 := (mul_eq_zero.1 hx).resolve_right hx₀
    refine ⟨ha, fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨y, hy⟩ := h 1 (by rw [hb]; exact zero_smul R (1 : R))
      rw [ha] at hy
      exact one_ne_zero (α := R) (hy.symm.trans (zero_smul R y))
    · obtain ⟨c, hc⟩ := hb.exists_right_inv
      exact hx' (c * x) (by rw [smul_eq_mul, ← mul_assoc, hc, one_mul])
  · rintro ⟨ha, hb, hb'⟩
    refine ⟨by rw [ha, zero_mul], ⟨1, by rw [ha]; exact zero_smul R (1 : R), fun y hy => ?_⟩,
      fun x hx => ⟨0, ?_⟩⟩
    · exact hb' (IsUnit.of_mul_eq_one y hy)
    · rw [smul_zero]
      exact ((mul_eq_zero.1 hx).resolve_left hb).symm

/-- The pair `(0, 2)` is homologically `ℤ`-regular: `H⁰ = ℤ / 2` and `H¹ = 0`. -/
theorem isHomologicallyRegular_int_zero_two :
    (withZeroDifferential (ModuleCat.of ℤ ℤ) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![0] ![2] :=
  (isHomologicallyRegular_self_one_iff_of_isDomain _ _).2
    ⟨rfl, by decide, by rw [Int.isUnit_iff]; decide⟩

/-- The pair `(2, 0)` is not homologically `ℤ`-regular: the two sequences may not be
exchanged. -/
theorem not_isHomologicallyRegular_int_two_zero :
    ¬ (withZeroDifferential (ModuleCat.of ℤ ℤ) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![2] ![0] := fun h =>
  absurd ((isHomologicallyRegular_self_one_iff_of_isDomain _ _).1 h).1 (by decide)

/-- The pair `(0, 1)` is not homologically `ℤ`-regular: `H⁰ = 0`. -/
theorem not_isHomologicallyRegular_int_zero_one :
    ¬ (withZeroDifferential (ModuleCat.of ℤ ℤ) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![0] ![1] := fun h =>
  ((isHomologicallyRegular_self_one_iff_of_isDomain _ _).1 h).2.2 isUnit_one

/-- The pair `(0, 0)` is not homologically `ℤ`-regular: `H¹ = ℤ`. -/
theorem not_isHomologicallyRegular_int_zero_zero :
    ¬ (withZeroDifferential (ModuleCat.of ℤ ℤ) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![0] ![0] := fun h =>
  ((isHomologicallyRegular_self_one_iff_of_isDomain _ _).1 h).2.1 rfl

/-- The pair `(1, 1)` is not homologically `ℤ`-regular: `a b ≠ 0`. -/
theorem not_isHomologicallyRegular_int_one_one :
    ¬ (withZeroDifferential (ModuleCat.of ℤ ℤ) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![1] ![1] := fun h =>
  absurd ((isHomologicallyRegular_self_one_iff_of_isDomain _ _).1 h).1 (by decide)

/-- The pair `(0, 2)`, which is homologically `ℤ`-regular, is not homologically regular for the
`ℤ`-module `ℤ / 2`: the notion depends on the module. -/
theorem not_isHomologicallyRegular_zmod_zero_two :
    ¬ (withZeroDifferential (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![0] ![2] := fun h => by
  obtain ⟨y, hy⟩ := ((isHomologicallyRegular_ofModule_one_iff _ _ _).1 h).2.2 (1 : ZMod 2)
    (by decide)
  exact absurd ((zero_smul ℤ y).symm.trans hy) (by decide)

/-- Over the ring `ℤ × ℤ`, which is not a domain, the pair `((1, 0), (0, 2))` is homologically
regular although its first entry is not zero. -/
theorem isHomologicallyRegular_prod :
    (withZeroDifferential (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![(1, 0)] ![(0, 2)] := by
  rw [isHomologicallyRegular_ofModule_one_iff]
  refine ⟨by simp, ⟨(0, 1), by simp, ?_⟩, ?_⟩
  · rintro ⟨y₁, y₂⟩ hy
    have h2 : (0 : ℤ) * y₁ = 0 ∧ 2 * y₂ = 1 := by simpa [Prod.ext_iff] using hy
    omega
  · rintro ⟨x₁, x₂⟩ hx
    have h2 : (0 : ℤ) * x₁ = 0 ∧ 2 * x₂ = 0 := by simpa [Prod.ext_iff] using hx
    exact ⟨(x₁, 0), by simp [Prod.ext_iff]; omega⟩

/-! ### A duplex with a potential that is not zero -/

/-- One pair `(a, b)` and the rank-one factorization `{p, q}` of `w = p q`: the pair is
homologically `{p, q}`-regular if and only if `a b = -p q`, some `(x, y)` with `a x + q y = 0`
and `p x = b y` is not of the form `(b x' + q y', p x' - a y')`, and every `(x, y)` with
`b x + q y = 0` and `p x = a y` is of the form `(a x' + q y', p x' - b y')`. -/
theorem isHomologicallyRegular_rankOne_one_iff {w : R} (p q : R) (hw : p * q = w)
    (a b : Fin 1 → R) :
    (rankOne p q hw).IsHomologicallyRegular a b ↔ w + a 0 * b 0 = 0 ∧
      (∃ x y : R, a 0 * x + q * y = 0 ∧ p * x - b 0 * y = 0 ∧
        ∀ x' y' : R, ¬ (b 0 * x' + q * y' = x ∧ p * x' - a 0 * y' = y)) ∧
      ∀ x y : R, b 0 * x + q * y = 0 → p * x - a 0 * y = 0 →
        ∃ x' y' : R, a 0 * x' + q * y' = x ∧ p * x' - b 0 * y' = y :=
  isHomologicallyRegular_one_iff (rankOne p q hw) a b

open Polynomial in
/-- Over `ℤ[X]`, the pair `(X, -2)` is homologically regular for the factorization `{2, X}` of
`w = 2 X`: here `H⁰ = ℤ[X] / (2, X)` and `H¹ = 0`. -/
theorem isHomologicallyRegular_rankOne :
    (rankOne (2 : ℤ[X]) X rfl).IsHomologicallyRegular ![X] ![-2] := by
  rw [isHomologicallyRegular_rankOne_one_iff]
  simp only [Matrix.cons_val_zero]
  refine ⟨by ring, ⟨1, -1, by ring, by ring, fun x y h => ?_⟩, fun x y hxy _ => ?_⟩
  · have h1 := congrArg (fun p : ℤ[X] => p.coeff 0) h.1
    simp only [coeff_add, coeff_X_mul_zero, add_zero, coeff_one_zero, neg_mul, coeff_neg] at h1
    rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul] at h1
    omega
  · have h1 : X * y = 2 * x := by linear_combination hxy
    have h0 : x.coeff 0 = 0 := by
      have := congrArg (fun p : ℤ[X] => p.coeff 0) h1
      simp only [coeff_X_mul_zero] at this
      rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul] at this
      omega
    have hx : x = X * x.divX := by
      conv_lhs => rw [← divX_mul_X_add x, h0, C_0, add_zero, mul_comm]
    have hy : y = 2 * x.divX := by
      apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
      rw [h1]
      conv_lhs => rw [hx]
      ring
    exact ⟨x.divX, 0, by rw [mul_zero, add_zero]; exact hx.symm,
      by rw [mul_zero, sub_zero]; exact hy.symm⟩

/-- Over `ℤ[X]`, the pair `(-2, X)` is not homologically regular for the factorization `{2, X}`:
the two sequences may not be exchanged. Here `H⁰ = 0`. -/
theorem not_isHomologicallyRegular_rankOne_swap :
    ¬ (rankOne (2 : Polynomial ℤ) Polynomial.X rfl).IsHomologicallyRegular ![-2]
      ![Polynomial.X] := by
  rw [isHomologicallyRegular_rankOne_one_iff]
  simp only [Matrix.cons_val_zero]
  rintro ⟨-, ⟨x, y, h1, -, h2⟩, -⟩
  have hxy : Polynomial.X * y = 2 * x := by linear_combination h1
  have h0 : x.coeff 0 = 0 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hxy
    simp only [Polynomial.coeff_X_mul_zero] at this
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul] at this
    omega
  have hx : x = Polynomial.X * x.divX := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add x, h0, Polynomial.C_0, add_zero, mul_comm]
  have hy : y = 2 * x.divX := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
    rw [hxy]
    conv_lhs => rw [hx]
    ring
  exact h2 x.divX 0 ⟨by rw [mul_zero, add_zero]; exact hx.symm,
    by rw [mul_zero, sub_zero]; exact hy.symm⟩

/-! ### Two pairs -/

/-- Two pairs: `((a₀, a₁), (b₀, b₁))` is homologically `R`-regular if and only if the pair
`(a₁, b₁)` is homologically regular for the rank-one factorization `{a₀, b₀}`. -/
theorem isHomologicallyRegular_self_two_iff (a b : Fin 2 → R) :
    (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).IsHomologicallyRegular a b ↔
      (rankOne (a 0) (b 0) rfl).IsHomologicallyRegular ![a 1] ![b 1] := by
  have : Subsingleton (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).X₁ := inferInstanceAs (Subsingleton PUnit)
  have e : (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).X₀ ≃ₗ[R] R := LinearEquiv.refl R R
  have hsum : (0 : R) + ∑ i, a i * b i = 0 ↔ a 0 * b 0 + ∑ i, ![a 1] i * ![b 1] i = 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_one, zero_add]
    rfl
  constructor
  · rintro ⟨h, h2, h3⟩
    rw [ker_d₀_le_range_d₁_tensorProduct_iff_of_subsingleton _ _ _ e] at h2
    rw [ker_d₁_le_range_d₀_tensorProduct_iff_of_subsingleton _ _ _ e] at h3
    exact ⟨hsum.1 h, h2, h3⟩
  · rintro ⟨h, h2, h3⟩
    refine ⟨hsum.2 h, ?_, ?_⟩
    · rw [ker_d₀_le_range_d₁_tensorProduct_iff_of_subsingleton _ _ _ e]
      exact h2
    · rw [ker_d₁_le_range_d₀_tensorProduct_iff_of_subsingleton _ _ _ e]
      exact h3

open Polynomial in
/-- Two pairs over `ℤ[X]`: `((2, X), (X, -2))` is homologically `ℤ[X]`-regular. Here
`a b = 2 X - 2 X = 0`, the sequence `b = (X, -2)` is regular, `H⁰ = ℤ[X] / (X, 2)` and
`H¹ = 0`. -/
theorem isHomologicallyRegular_two :
    (withZeroDifferential (ModuleCat.of ℤ[X] ℤ[X]) (ModuleCat.of _ PUnit)).IsHomologicallyRegular ![2, X] ![X, -2] :=
  (isHomologicallyRegular_self_two_iff _ _).2 isHomologicallyRegular_rankOne

end HomologicallyRegularSanity

end Duplex
