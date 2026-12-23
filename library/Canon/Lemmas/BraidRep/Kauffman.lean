/-
Objects with a Kauffman bracket braiding: infinite braid group images on three strands.
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Canon.Lemmas.BraidRep.HomRep

/-!
# Braid group images for a braiding of Kauffman bracket form

Let `V` be an object of a linear braided monoidal category with an exact pairing with itself
(a cup `η : 𝟙 ⟶ V ⊗ V` and a cap `ε : V ⊗ V ⟶ 𝟙` satisfying the zigzag identities), with loop
value `η ≫ ε = -A² - A⁻²`, whose braiding with itself has the form of the Kauffman bracket,
`c = A + A⁻¹ (ε ≫ η)`. The fundamental object of the Verlinde categories of quantum `sl₂` is of
this kind.

* The two cup vectors of `Hom(V, (V ⊗ V) ⊗ V)` are linearly independent when `V` is not zero
  and the loop value is not `± 1` (`eq_zero_of_smul_cupLeft_add_smul_cupRight`), and the two
  generators of the braid group on three strands act on them by the matrices of the Temperley–
  Lieb representation (`cupLeft_comp_braiding`, `cupRight_comp_braiding`,
  `cupLeft_comp_assoc_braiding_inv`, `cupRight_comp_assoc_braiding_inv`).
* The braid `σ₁ σ₂⁻¹` acts on this plane with determinant `1` and trace `t = 1 - A⁴ - A⁻⁴`, so
  the image of the braid group on `Hom(V, V^{⊗3})` is infinite unless `t = μ + μ⁻¹` for a root of
  unity `μ` (`not_finite_range_homRep_of_quadSeq`, `exists_pow_eq_one_of_quadSeq_eq_zero`).
* Over the complex numbers, for `A⁴` a primitive root of unity of order `ℓ ≥ 5`, `ℓ ≠ 6, 10`, no
  root of unity `μ` has `μ + μ⁻¹ = 1 - A⁴ - A⁻⁴` (`add_inv_add_add_inv_ne_one`): a relation
  between roots of unity with integer coefficients persists when a primitive root of unity is
  replaced by a power of exponent prime to its order (`exists_conj`), and some primitive `ℓ`-th
  root of unity has real part less than `-1/2`. Hence the image is infinite
  (`not_finite_range_homRep`).
-/

namespace BraidRep.Kauffman

open CategoryTheory MonoidalCategory

universe w v u

section RootsOfUnity

open Polynomial

/-- There is a residue prime to `ℓ` in the middle third. -/
theorem exists_coprime_middle {ℓ : ℕ} (h5 : 5 ≤ ℓ) (h6 : ℓ ≠ 6) (h10 : ℓ ≠ 10) :
    ∃ m : ℕ, m.Coprime ℓ ∧ ℓ < 3 * m ∧ 3 * m < 2 * ℓ := by
  obtain ⟨r, hr⟩ : ∃ r, ℓ = 4 * r ∨ ℓ = 4 * r + 1 ∨ ℓ = 4 * r + 2 ∨ ℓ = 4 * r + 3 :=
    ⟨ℓ / 4, by omega⟩
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    refine ⟨2 * t + 3, ?_, by omega, by omega⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨2 * t + 3, -(t + 1), by push_cast; ring⟩
  · refine ⟨2 * r, ?_, by omega, by omega⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨-2, 1, by push_cast; ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 3 := ⟨r - 3, by omega⟩
    refine ⟨2 * t + 5, ?_, by omega, by omega⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨(2 * t + 5) + 2 * ((t + 2) * (t + 3)), -((t + 2) * (t + 3)), by push_cast; ring⟩
  · refine ⟨2 * r + 1, ?_, by omega, by omega⟩
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨-2, 1, by push_cast; ring⟩

/-- The cosine of an angle strictly between `2π/3` and `4π/3` is less than `-1/2`. -/
theorem cos_lt_neg_half {m ℓ : ℕ} (h1 : ℓ < 3 * m) (h2 : 3 * m < 2 * ℓ) :
    Real.cos (2 * Real.pi * (m / ℓ)) < -1 / 2 := by
  have hℓ : (0 : ℝ) < ℓ := by
    have : 0 < ℓ := by omega
    exact_mod_cast this
  have h1' : (ℓ : ℝ) < 3 * m := by exact_mod_cast h1
  have h2' : (3 : ℝ) * m < 2 * ℓ := by exact_mod_cast h2
  have hx : 2 * Real.pi * (m / ℓ) = Real.pi * ((2 * m - ℓ) / ℓ) + Real.pi := by
    field_simp
    ring
  rw [hx, Real.cos_add_pi, ← Real.cos_abs]
  have habs : |Real.pi * ((2 * (m : ℝ) - ℓ) / ℓ)| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hℓ]
    have : |2 * (m : ℝ) - ℓ| / ℓ < 1 / 3 := by
      rw [div_lt_div_iff₀ hℓ (by norm_num)]
      have h3 : |2 * (m : ℝ) - ℓ| < ℓ / 3 := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
    calc Real.pi * (|2 * (m : ℝ) - ℓ| / ℓ) < Real.pi * (1 / 3) :=
          mul_lt_mul_of_pos_left this Real.pi_pos
      _ = Real.pi / 3 := by ring
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) habs
  rw [Real.cos_pi_div_three] at this
  linarith

/-- A relation `μ + μ⁻¹ + ζ + ζ⁻¹ = 1` between a root of unity `μ` and a primitive `ℓ`-th root of
unity `ζ` holds for every other primitive `ℓ`-th root of unity `ζ'` with some root of unity
`μ'` of the same order: both sides are values at a primitive root of unity `ξ` of a polynomial
with integer coefficients, which vanishes at every power of `ξ` of exponent prime to the order
of `ξ`. -/
theorem exists_conj {ℓ m : ℕ} (hℓ : ℓ ≠ 0) (hm : m ≠ 0) {ζ ζ' μ : ℂ} (hζ : IsPrimitiveRoot ζ ℓ)
    (hζ' : IsPrimitiveRoot ζ' ℓ) (hμ : μ ^ m = 1) (h : μ + μ⁻¹ + ζ + ζ⁻¹ = 1) :
    ∃ μ' : ℂ, μ' ^ m = 1 ∧ μ' + μ'⁻¹ + ζ' + ζ'⁻¹ = 1 := by
  have hN0 : m * ℓ ≠ 0 := Nat.mul_ne_zero hm hℓ
  have : NeZero (m * ℓ) := ⟨hN0⟩
  have : NeZero ℓ := ⟨hℓ⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ (m * ℓ) := ⟨_, Complex.isPrimitiveRoot_exp _ hN0⟩
  obtain ⟨a, haN, ha⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ) (by rw [pow_mul, hμ, one_pow])
  obtain ⟨b, hbN, hb⟩ := hξ.eq_pow_of_pow_eq_one (ξ := ζ)
    (by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨i, -, hi, hζi⟩ := (hζ.isPrimitiveRoot_iff).1 hζ'
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (Dvd.intro_left m rfl : ℓ ∣ m * ℓ)
    (ZMod.unitOfCoprime i hi)
  have hjN : (v : ZMod (m * ℓ)).val.Coprime (m * ℓ) := ZMod.val_coe_unit_coprime v
  have hji : (v : ZMod (m * ℓ)).val ≡ i [MOD ℓ] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ)) hv
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this, ZMod.natCast_val]
  generalize (v : ZMod (m * ℓ)).val = j at hjN hji
  let P : ℤ[X] := X ^ a + X ^ (m * ℓ - a) + X ^ b + X ^ (m * ℓ - b) - 1
  have hinv : ∀ (x : ℂ) (c : ℕ), x ^ (m * ℓ) = 1 → c ≤ m * ℓ → x ^ (m * ℓ - c) = (x ^ c)⁻¹ := by
    intro x c hx hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hN0] at hx
      exact zero_ne_one hx
    rw [pow_sub₀ x hx0 hc, hx, one_mul]
  have hP : ∀ x : ℂ, x ^ (m * ℓ) = 1 →
      aeval x P = x ^ a + (x ^ a)⁻¹ + x ^ b + (x ^ b)⁻¹ - 1 := by
    intro x hx
    simp only [P, map_add, map_sub, map_pow, aeval_X, map_one]
    rw [hinv x a hx haN.le, hinv x b hx hbN.le]
  have h0 : aeval ξ P = 0 := by
    rw [hP ξ hξ.pow_eq_one, ha, hb, h, sub_self]
  have hdvd : minpoly ℤ ξ ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (Nat.pos_of_ne_zero hN0)) h0
  have hroot := hξ.pow_isRoot_minpoly hjN
  have h1 : aeval (ξ ^ j) P = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [IsRoot.def, eval_map] at hroot
    have hroot' : aeval (ξ ^ j) (minpoly ℤ ξ) = 0 := hroot
    rw [hQ, map_mul, hroot', zero_mul]
  rw [hP (ξ ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow])] at h1
  refine ⟨μ ^ j, by rw [← pow_mul, mul_comm, pow_mul, hμ, one_pow], ?_⟩
  have e1 : (ξ ^ j) ^ a = μ ^ j := by rw [← ha, ← pow_mul, ← pow_mul, mul_comm]
  have e2 : (ξ ^ j) ^ b = ζ' := by
    rw [← pow_mul, mul_comm, pow_mul, hb, ← hζi]
    exact pow_eq_pow_of_modEq hji hζ.pow_eq_one
  rw [e1, e2] at h1
  linear_combination h1

/-- For a complex number of absolute value one, `z + z⁻¹` is twice the real part. -/
theorem add_inv_eq_two_re {z : ℂ} (hz : ‖z‖ = 1) : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  rw [Complex.inv_eq_conj hz, Complex.add_conj]

theorem re_ge_of_add_inv {m : ℕ} (hm : m ≠ 0) {ζ μ : ℂ} (hζ : ‖ζ‖ = 1) (hμ : μ ^ m = 1)
    (h : μ + μ⁻¹ + ζ + ζ⁻¹ = 1) : -1 / 2 ≤ ζ.re := by
  have hμ1 : ‖μ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hμ hm
  have h1 : ((2 * μ.re : ℝ) : ℂ) + ((2 * ζ.re : ℝ) : ℂ) = 1 := by
    rw [← add_inv_eq_two_re hμ1, ← add_inv_eq_two_re hζ, ← h]
    ring
  have h2 : 2 * μ.re + 2 * ζ.re = 1 := by exact_mod_cast h1
  have h3 : μ.re ≤ 1 := hμ1 ▸ Complex.re_le_norm μ
  linarith

theorem add_inv_add_add_inv_ne_one {ℓ : ℕ} (h5 : 5 ≤ ℓ) (h6 : ℓ ≠ 6) (h10 : ℓ ≠ 10) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} (hm : m ≠ 0) {μ : ℂ} (hμ : μ ^ m = 1) :
    μ + μ⁻¹ + ζ + ζ⁻¹ ≠ 1 := by
  intro h
  have hℓ : ℓ ≠ 0 := by omega
  obtain ⟨m₀, hcop, h1, h2⟩ := exists_coprime_middle h5 h6 h10
  have hζ₀ := Complex.isPrimitiveRoot_exp_of_coprime m₀ ℓ hℓ hcop
  obtain ⟨μ', hμ', h'⟩ := exists_conj hℓ hm hζ hζ₀ hμ h
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (m₀ / ℓ))‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hζ₀.pow_eq_one hℓ
  have hre := re_ge_of_add_inv hm hnorm hμ' h'
  have hcos : (Complex.exp (2 * Real.pi * Complex.I * (m₀ / ℓ))).re =
      Real.cos (2 * Real.pi * (m₀ / ℓ)) := by
    have : (2 * Real.pi * Complex.I * (m₀ / ℓ) : ℂ) =
        ((2 * Real.pi * (m₀ / ℓ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hcos] at hre
  linarith [cos_lt_neg_half h1 h2]

/-- For `t = μ + μ⁻¹` the terms of the sequence `quadSeq t` are `(μ ^ n - μ⁻¹ ^ n) / (μ - μ⁻¹)`. -/
theorem quadSeq_add_inv {k : Type*} [Field k] {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    (μ - μ⁻¹) * quadSeq (μ + μ⁻¹) n = μ ^ n - μ⁻¹ ^ n ∧
      (μ - μ⁻¹) * quadSeq (μ + μ⁻¹) (n + 1) = μ ^ (n + 1) - μ⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp [quadSeq]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [quadSeq]
    have e : (μ - μ⁻¹) * ((μ + μ⁻¹) * quadSeq (μ + μ⁻¹) (n + 1) -
        quadSeq (μ + μ⁻¹) n) = (μ + μ⁻¹) * ((μ - μ⁻¹) *
          quadSeq (μ + μ⁻¹) (n + 1)) - (μ - μ⁻¹) * quadSeq (μ + μ⁻¹) n := by
      ring
    rw [e, ih.1, ih.2]
    have h1 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
    linear_combination (μ ^ n - μ⁻¹ ^ n) * h1

/-- If a term of `quadSeq t` after the first vanishes over the complex numbers then
`t = μ + μ⁻¹` for a root of unity `μ`. -/
theorem exists_pow_eq_one_of_quadSeq_eq_zero {t : ℂ} {n : ℕ} (h : quadSeq t (n + 1) = 0) :
    ∃ (m : ℕ) (μ : ℂ), m ≠ 0 ∧ μ ^ m = 1 ∧ μ + μ⁻¹ = t := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, discrim 1 (-t) 1 = s * s := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-t) 1) (n := 2) (by norm_num)
    exact ⟨s, by rw [← hs, sq]⟩
  obtain ⟨μ, hμ⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, hs⟩
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have ht : μ + μ⁻¹ = t := by
    field_simp
    linear_combination hμ
  subst ht
  have h1 := (quadSeq_add_inv hμ0 n).2
  rw [h, mul_zero] at h1
  refine ⟨2 * (n + 1), μ, by omega, ?_, rfl⟩
  have h2 : μ ^ (n + 1) = μ⁻¹ ^ (n + 1) := (sub_eq_zero.mp h1.symm)
  rw [two_mul, pow_add]
  nth_rewrite 2 [h2]
  rw [← mul_pow, mul_inv_cancel₀ hμ0, one_pow]

end RootsOfUnity

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Cups

variable (V : C) [ExactPairing V V]

/-- The vector of `Hom(V, (V ⊗ V) ⊗ V)` with a cup on the first two factors, for an object `V`
with an exact pairing with itself. -/
def cupLeft : V ⟶ (V ⊗ V) ⊗ V :=
  (λ_ V).inv ≫ η_ V V ▷ V

/-- The vector of `Hom(V, (V ⊗ V) ⊗ V)` with a cup on the last two factors. -/
def cupRight : V ⟶ (V ⊗ V) ⊗ V :=
  (ρ_ V).inv ≫ V ◁ η_ V V ≫ (α_ V V V).inv

variable {V} {δ : k}

/-- A cup followed by a cap on the same two factors is the loop value. -/
theorem cupLeft_comp_cupCap (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    cupLeft V ≫ (ε_ V V ≫ η_ V V) ▷ V = δ • cupLeft V := by
  rw [cupLeft, Category.assoc, ← comp_whiskerRight, ← Category.assoc (η_ V V), hloop,
    Linear.smul_comp, Category.id_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cap on the first two factors turns the cup on the last two into the cup on the first
two. -/
theorem cupRight_comp_cupCap :
    cupRight V ≫ (ε_ V V ≫ η_ V V) ▷ V = cupLeft V := by
  rw [cupRight, cupLeft, comp_whiskerRight]
  simp only [Category.assoc]
  rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cap on the last two factors turns the cup on the first two into the cup on the last
two. -/
theorem cupLeft_comp_assoc_cupCap :
    cupLeft V ≫ (α_ V V V).hom ≫ V ◁ (ε_ V V ≫ η_ V V) ≫ (α_ V V V).inv = cupRight V := by
  rw [cupRight, cupLeft, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc]

/-- A cup followed by a cap on the last two factors is the loop value. -/
theorem cupRight_comp_assoc_cupCap (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    cupRight V ≫ (α_ V V V).hom ≫ V ◁ (ε_ V V ≫ η_ V V) ≫ (α_ V V V).inv = δ • cupRight V := by
  rw [cupRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (η_ V V), hloop,
    Linear.smul_comp, Category.id_comp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cap on the last two factors sends the cup on the first two to the identity. -/
theorem cupLeft_comp_capRight :
    cupLeft V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ (ρ_ V).hom = 𝟙 V := by
  rw [cupLeft]
  simp only [Category.assoc]
  rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The cap on the last two factors sends the cup on the last two to the loop value. -/
theorem cupRight_comp_capRight (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    cupRight V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ (ρ_ V).hom = δ • 𝟙 V := by
  rw [cupRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hloop, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

/-- The cap on the first two factors sends the cup on the first two to the loop value. -/
theorem cupLeft_comp_capLeft (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    cupLeft V ≫ ε_ V V ▷ V ≫ (λ_ V).hom = δ • 𝟙 V := by
  rw [cupLeft]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hloop, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cap on the first two factors sends the cup on the last two to the identity. -/
theorem cupRight_comp_capLeft :
    cupRight V ≫ ε_ V V ▷ V ≫ (λ_ V).hom = 𝟙 V := by
  rw [cupRight]
  simp only [Category.assoc]
  rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The two cup vectors are linearly independent when `V` is not zero and the loop value is
not `± 1`. -/
theorem eq_zero_of_smul_cupLeft_add_smul_cupRight (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) {x y : k} (h : x • cupLeft V + y • cupRight V = 0) :
    x = 0 ∧ y = 0 := by
  have h1 := congrArg (· ≫ (α_ V V V).hom ≫ V ◁ ε_ V V ≫ (ρ_ V).hom) h
  have h2 := congrArg (· ≫ ε_ V V ▷ V ≫ (λ_ V).hom) h
  simp only [Preadditive.add_comp, Linear.smul_comp, Limits.zero_comp] at h1 h2
  rw [cupLeft_comp_capRight, cupRight_comp_capRight hloop, smul_smul, ← add_smul] at h1
  rw [cupLeft_comp_capLeft hloop, cupRight_comp_capLeft, smul_smul, ← add_smul] at h2
  have e1 : x + y * δ = 0 := (smul_eq_zero.mp h1).resolve_right hV
  have e2 : x * δ + y = 0 := (smul_eq_zero.mp h2).resolve_right hV
  have hx : x * (δ ^ 2 - 1) = 0 := by linear_combination δ * e2 - e1
  have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hδ)
  refine ⟨hx0, ?_⟩
  rw [hx0] at e2
  linear_combination e2

end Cups

section Braiding

variable [BraidedCategory C] {V : C} [ExactPairing V V] {A : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For a braiding of Kauffman bracket form `A + A⁻¹ U`, `U` the cap followed by the cup with
loop value `-A² - A⁻²`, the inverse braiding is `A⁻¹ + A U`. -/
theorem braiding_inv (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    (β_ V V).inv = A⁻¹ • 𝟙 (V ⊗ V) + A • (ε_ V V ≫ η_ V V) := by
  have hU : (ε_ V V ≫ η_ V V) ≫ (ε_ V V ≫ η_ V V) =
      (-(A ^ 2) - A⁻¹ ^ 2) • (ε_ V V ≫ η_ V V) := by
    rw [Category.assoc, ← Category.assoc (η_ V V), hloop, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul]
  have h1 : (β_ V V).hom ≫ (A⁻¹ • 𝟙 (V ⊗ V) + A • (ε_ V V ≫ η_ V V)) = 𝟙 _ := by
    rw [hβ]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hU, smul_smul]
    match_scalars <;> field_simp
    ring
  rw [← cancel_epi (β_ V V).hom, Iso.hom_inv_id, h1]

/-- The braiding of the first two factors on the cup on the first two factors. -/
theorem cupLeft_comp_braiding {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    cupLeft V ≫ (β_ V V).hom ▷ V = (A + A⁻¹ * δ) • cupLeft V := by
  rw [hβ, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, cupLeft_comp_cupCap hloop, smul_smul, ← add_smul]

/-- The braiding of the first two factors on the cup on the last two factors. -/
theorem cupRight_comp_braiding
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    cupRight V ≫ (β_ V V).hom ▷ V = A • cupRight V + A⁻¹ • cupLeft V := by
  rw [hβ, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, cupRight_comp_cupCap]

omit [BraidedCategory C] in
/-- Conjugating by the associator an endomorphism `x + y U` of the last two factors. -/
theorem assoc_whiskerLeft_assoc (x y : k) :
    (α_ V V V).hom ≫ V ◁ (x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V)) ≫ (α_ V V V).inv =
      x • 𝟙 ((V ⊗ V) ⊗ V) +
        y • ((α_ V V V).hom ≫ V ◁ (ε_ V V ≫ η_ V V) ≫ (α_ V V V).inv) := by
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- The inverse braiding of the last two factors on the cup on the first two factors. -/
theorem cupLeft_comp_assoc_braiding_inv (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    cupLeft V ≫ (α_ V V V).hom ≫ V ◁ (β_ V V).inv ≫ (α_ V V V).inv =
      A⁻¹ • cupLeft V + A • cupRight V := by
  rw [braiding_inv hA hloop hβ, assoc_whiskerLeft_assoc, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, cupLeft_comp_assoc_cupCap]

/-- The inverse braiding of the last two factors on the cup on the last two factors. -/
theorem cupRight_comp_assoc_braiding_inv (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    cupRight V ≫ (α_ V V V).hom ≫ V ◁ (β_ V V).inv ≫ (α_ V V V).inv =
      (A⁻¹ + A * (-(A ^ 2) - A⁻¹ ^ 2)) • cupRight V := by
  rw [braiding_inv hA hloop hβ, assoc_whiskerLeft_assoc, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, cupRight_comp_assoc_cupCap hloop, smul_smul, ← add_smul]

/-- **Infinite image on three strands.** Let `V` be an object of a linear braided monoidal
category over a field with an exact pairing with itself, of loop value `-A² - A⁻²`, whose
braiding with itself is `A + A⁻¹ U` for the cap followed by the cup `U`. If `V` is not zero,
the loop value is not `± 1`, and no term after the first of the sequence `quadSeq t` for
`t = 1 - A⁴ - A⁻⁴` vanishes, then the braid group on three strands has infinite image on
`Hom(V, V^{⊗3})`: the braid `σ₁ σ₂⁻¹` acts on the plane of the two cup vectors with trace `t`
and determinant `1`, and none of its powers is a scalar. -/
theorem not_finite_range_homRep_of_quadSeq (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (hV : 𝟙 V ≠ 0)
    (hδ : (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 ≠ 1)
    (ht : ∀ n : ℕ, quadSeq (1 - A ^ 4 - A⁻¹ ^ 4) (n + 1) ≠ 0) :
    ¬ (Set.range (homRep k V V 3)).Finite := by
  have hg : ∀ f : V ⟶ (V ⊗ V) ⊗ V,
      homRep k V V 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2) *
        (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹) (f ≫ (tensorPowThreeIso V).hom) =
      ((f ≫ (α_ V V V).hom ≫ V ◁ (β_ V V).inv ≫ (α_ V V V).inv) ≫ (β_ V V).hom ▷ V) ≫
        (tensorPowThreeIso V).hom := by
    intro f
    rw [map_mul, Module.End.mul_apply, homRep_three_σ_one_inv, homRep_three_σ_zero]
  have hg1 : homRep k V V 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2) *
        (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹) (cupLeft V ≫ (tensorPowThreeIso V).hom) =
      (1 - A⁻¹ ^ 4) • (cupLeft V ≫ (tensorPowThreeIso V).hom) +
        A ^ 2 • (cupRight V ≫ (tensorPowThreeIso V).hom) := by
    rw [hg, cupLeft_comp_assoc_braiding_inv hA hloop hβ, Preadditive.add_comp, Linear.smul_comp,
      Linear.smul_comp, cupLeft_comp_braiding hloop hβ, cupRight_comp_braiding hβ]
    simp only [Preadditive.add_comp, Linear.smul_comp, smul_add, smul_smul]
    match_scalars
    · field_simp
      ring
    · field_simp
  have hg2 : homRep k V V 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2) *
        (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹) (cupRight V ≫ (tensorPowThreeIso V).hom) =
      (-(A ^ 2)) • (cupLeft V ≫ (tensorPowThreeIso V).hom) +
        (-(A ^ 4)) • (cupRight V ≫ (tensorPowThreeIso V).hom) := by
    rw [hg, cupRight_comp_assoc_braiding_inv hA hloop hβ, Linear.smul_comp,
      cupRight_comp_braiding hβ]
    simp only [Preadditive.add_comp, Linear.smul_comp, smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring
  refine not_finite_range_of_quadratic (homRep k V V 3)
    (Braid.BraidGroup.σ (n := 3) (0 : Fin 2) * (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹)
    (cupLeft V ≫ (tensorPowThreeIso V).hom) (1 - A ^ 4 - A⁻¹ ^ 4) ?_ ?_ ht
  · rw [hg1, map_add, map_smul, map_smul, hg1, hg2]
    match_scalars <;> field_simp <;> ring
  · intro c hc
    rw [hg1] at hc
    have h0 : (1 - A⁻¹ ^ 4 - c) • cupLeft V + A ^ 2 • cupRight V = 0 := by
      rw [← cancel_mono (tensorPowThreeIso V).hom, Limits.zero_comp, Preadditive.add_comp,
        Linear.smul_comp, Linear.smul_comp, sub_smul, sub_add_eq_add_sub, hc, sub_self]
    exact pow_ne_zero 2 hA (eq_zero_of_smul_cupLeft_add_smul_cupRight hloop hV hδ h0).2

end Braiding

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {V : C} [ExactPairing V V]
  {A : ℂ} {ℓ : ℕ}

/-- **Infinite image on three strands at a root of unity.** Let `V` be an object of a complex
linear braided monoidal category with an exact pairing with itself, of loop value `-A² - A⁻²`,
whose braiding with itself is `A + A⁻¹ U` for the cap followed by the cup `U`, where `A⁴` is a
primitive root of unity of order `ℓ ≥ 5`, `ℓ ≠ 6`, `ℓ ≠ 10`. If `V` is not zero, the braid group
on three strands has infinite image on `Hom(V, V^{⊗3})`. -/
theorem not_finite_range_homRep (h5 : 5 ≤ ℓ) (h6 : ℓ ≠ 6) (h10 : ℓ ≠ 10)
    (hA : IsPrimitiveRoot (A ^ 4) ℓ)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (hV : 𝟙 V ≠ 0) :
    ¬ (Set.range (homRep ℂ V V 3)).Finite := by
  have hℓ : ℓ ≠ 0 := by omega
  have hA0 : A ≠ 0 := by
    rintro rfl
    have h := hA.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow hℓ] at h
    exact zero_ne_one h
  refine not_finite_range_homRep_of_quadSeq hA0 hloop hβ hV ?_ ?_
  · intro h
    have h8 : A ^ 8 + A ^ 4 + 1 = 0 := by
      field_simp at h
      linear_combination h
    have h1 : (A ^ 4) ^ 3 = 1 := by linear_combination (A ^ 4 - 1) * h8
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 3 h1)
    omega
  · intro n hn
    obtain ⟨m, μ, hm, hμ, ht⟩ := exists_pow_eq_one_of_quadSeq_eq_zero hn
    refine add_inv_add_add_inv_ne_one h5 h6 h10 hA hm hμ ?_
    rw [ht, inv_pow]
    ring

end Complex

end BraidRep.Kauffman
