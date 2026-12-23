/-
The braiding of a self-dual object is of Kauffman bracket form as soon as it is a combination
of the identity and the cap-cup.
-/
import Canon.Lemmas.BraidRep.Kauffman
import Canon.Lemmas.BraidRep.SmallRank.Loop
import Canon.Lemmas.JonesRep.PathModel

/-!
# The Kauffman form of the braiding of a self-dual object

Let `V` be an object of a linear braided monoidal category with an exact pairing with itself, of
loop value `η ≫ ε = δ`, and write `U = ε ≫ η` for the cap followed by the cup.

* `cupRight_comp_braiding_comp_assoc_braiding`: a strand slides over a cup. By naturality of the
  braiding and the hexagon identity, the two braidings `σ₁ σ₂` carry the cup on the last two
  factors of `V ⊗ V ⊗ V` to the cup on the first two.
* `mul_eq_one_and_of_braiding_eq`, `exists_braiding_eq`: if `V` is not zero, `δ² ≠ 1` and the
  braiding of `V` with itself is a combination `a + b U`, then `b = a⁻¹` and `δ = -a² - a⁻²`:
  the braiding has the form of the Kauffman bracket.
* `exists_eq_smul_id_add_smul_cupCap`: every endomorphism of `V ⊗ V` is such a combination when
  `V ⊗ V` is the sum of the unit and of one more object, both with scalar endomorphisms and
  without morphisms between them, and `δ ≠ 0`. This is the case for an object of
  Temperley–Lieb type: `V ⊗ V = 1 ⊕ W₃`.
* `exists_mul_kauffmanA`: over the complex numbers, if `-a² - a⁻² = s · 2 cos(π/r)` for a sign
  `s` then `a = ζ A` or `a = ζ A⁻¹` for the number `A = i e^{-πi/(2r)}` of the path model and a
  fourth root of unity `ζ` with `ζ² = s`.
* `exists_braiding_eq_kauffmanA`: the three together, for `r ≥ 4`.
* `BraidRep.SmallRank.IsTLType.exists_braiding_eq_kauffmanA`: the braiding of an object of
  Temperley–Lieb type at `r ≥ 4` in a unitary braided fusion category is `ζ A + (ζ A)⁻¹ U` or
  `ζ A⁻¹ + (ζ A⁻¹)⁻¹ U` for a fourth root of unity `ζ`, and the loop value is
  `ζ² · 2 cos(π/r)`.
-/

namespace BraidRep.Kauffman

open CategoryTheory MonoidalCategory

universe w v u

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (V : C)
  [ExactPairing V V]

/-- A strand slides over a cup: the braiding of the first two factors followed by the braiding
of the last two carries the cup on the last two factors of `(V ⊗ V) ⊗ V` to the cup on the
first two. -/
theorem cupRight_comp_braiding_comp_assoc_braiding :
    cupRight V ≫ (β_ V V).hom ▷ V ≫ (α_ V V V).hom ≫ V ◁ (β_ V V).hom ≫ (α_ V V V).inv =
      cupLeft V := by
  have hex := BraidedCategory.hexagon_forward V V V
  have hnat := BraidedCategory.braiding_naturality_right V (η_ V V)
  rw [braiding_tensorUnit_right] at hnat
  rw [cupRight, cupLeft]
  simp only [Category.assoc]
  rw [← Category.assoc ((β_ V V).hom ▷ V), ← Category.assoc ((β_ V V).hom ▷ V ≫ _),
    Category.assoc ((β_ V V).hom ▷ V), ← hex]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [hnat]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Slide

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Combination

variable {V : C} [ExactPairing V V] {δ : k}

/-- A combination of the identity and the cap-cup on the first two factors, on the cup on the
last two factors. -/
theorem cupRight_comp_combination (x y : k) :
    cupRight V ≫ (x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V)) ▷ V =
      x • cupRight V + y • cupLeft V := by
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, cupRight_comp_cupCap]

/-- A combination of the identity and the cap-cup on the last two factors, on the cup on the
first two factors. -/
theorem cupLeft_comp_assoc_combination (x y : k) :
    cupLeft V ≫ (α_ V V V).hom ≫ V ◁ (x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V)) ≫ (α_ V V V).inv =
      x • cupLeft V + y • cupRight V := by
  rw [assoc_whiskerLeft_assoc, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id, cupLeft_comp_assoc_cupCap]

/-- A combination of the identity and the cap-cup on the last two factors, on the cup on the
last two factors. -/
theorem cupRight_comp_assoc_combination (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (x y : k) :
    cupRight V ≫ (α_ V V V).hom ≫ V ◁ (x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V)) ≫ (α_ V V V).inv =
      (x + y * δ) • cupRight V := by
  rw [assoc_whiskerLeft_assoc, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id, cupRight_comp_assoc_cupCap hloop, smul_smul, ← add_smul]

/-- The identity of `V ⊗ V` and the cap-cup are linearly independent when `V` is not zero and
the loop value is not `± 1`. -/
theorem eq_zero_of_smul_id_add_smul_cupCap (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) {x y : k}
    (h : x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V) = 0) : x = 0 ∧ y = 0 := by
  have h1 := cupRight_comp_combination (V := V) x y
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, add_comm] at h1
  exact (eq_zero_of_smul_cupLeft_add_smul_cupRight hloop hV hδ h1.symm).symm

end Combination

section Braiding

variable [BraidedCategory C] {V : C} [ExactPairing V V] {δ : k}

/-- If the braiding of a nonzero object `V` with itself is a combination `a + b U` of the
identity and the cap-cup `U`, and the loop value `δ` is not `± 1`, then `a b = 1` and
`a² + a b δ + b² = 0`: slide a strand over a cup and compare the coefficients of the two cup
vectors. -/
theorem mul_eq_one_and_of_braiding_eq (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (hV : 𝟙 V ≠ 0)
    (hδ : δ ^ 2 ≠ 1) {a b : k}
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + b • (ε_ V V ≫ η_ V V)) :
    a * b = 1 ∧ a ^ 2 + a * b * δ + b ^ 2 = 0 := by
  have h := cupRight_comp_braiding_comp_assoc_braiding V
  rw [← Category.assoc, hβ, cupRight_comp_combination, Preadditive.add_comp, Linear.smul_comp,
    Linear.smul_comp, cupRight_comp_assoc_combination hloop, cupLeft_comp_assoc_combination,
    smul_add, smul_smul, smul_smul, smul_smul] at h
  have h0 : (b * a - 1) • cupLeft V + (a * (a + b * δ) + b * b) • cupRight V = 0 := by
    rw [← sub_eq_zero.mpr h]
    module
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_cupLeft_add_smul_cupRight hloop hV hδ h0
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **The Kauffman form of the braiding.** Let `V` be a nonzero object of a linear braided
monoidal category over a field, with an exact pairing with itself of loop value `δ ≠ ± 1`. If
the braiding of `V` with itself is a combination of the identity and the cap-cup `U`, then it is
`a + a⁻¹ U` for a scalar `a` with `δ = -a² - a⁻²`. -/
theorem exists_braiding_eq (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (hV : 𝟙 V ≠ 0)
    (hδ : δ ^ 2 ≠ 1)
    (hβ : ∃ a b : k, (β_ V V).hom = a • 𝟙 (V ⊗ V) + b • (ε_ V V ≫ η_ V V)) :
    ∃ a : k, a ≠ 0 ∧ δ = -(a ^ 2) - a⁻¹ ^ 2 ∧
      (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V) := by
  obtain ⟨a, b, hab⟩ := hβ
  obtain ⟨h1, h2⟩ := mul_eq_one_and_of_braiding_eq hloop hV hδ hab
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right h1
  subst hb
  refine ⟨a, ha, ?_, hab⟩
  rw [h1, one_mul] at h2
  linear_combination h2

end Braiding

section Span

variable {V : C} [ExactPairing V V] {δ : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The endomorphisms of `V ⊗ V`.** Let `V ⊗ V` be the sum of the unit and of an object `X`,
given by inclusions and projections, such that the endomorphisms of the unit and of `X` are
scalars and there are no nonzero morphisms between the two. If the cap-cup `U` of `V` is not
zero, every endomorphism of `V ⊗ V` is a combination of the identity and `U`. -/
theorem exists_eq_smul_id_add_smul_cupCap {X : C} (i₁ : 𝟙_ C ⟶ V ⊗ V) (p₁ : V ⊗ V ⟶ 𝟙_ C)
    (i₃ : X ⟶ V ⊗ V) (p₃ : V ⊗ V ⟶ X) (hsum : p₁ ≫ i₁ + p₃ ≫ i₃ = 𝟙 (V ⊗ V))
    (hend₁ : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (hend₃ : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (h13 : ∀ f : 𝟙_ C ⟶ X, f = 0)
    (h31 : ∀ f : X ⟶ 𝟙_ C, f = 0) (hU : ε_ V V ≫ η_ V V ≠ 0) (f : V ⊗ V ⟶ V ⊗ V) :
    ∃ x y : k, f = x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V) := by
  -- every endomorphism is a combination of the two projectors
  have key : ∀ g : V ⊗ V ⟶ V ⊗ V, ∃ x y : k, g = x • (p₁ ≫ i₁) + y • (p₃ ≫ i₃) := by
    intro g
    obtain ⟨x, hx⟩ := hend₁ (i₁ ≫ g ≫ p₁)
    obtain ⟨y, hy⟩ := hend₃ (i₃ ≫ g ≫ p₃)
    refine ⟨x, y, ?_⟩
    have h1 : g = (p₁ ≫ i₁ + p₃ ≫ i₃) ≫ g ≫ (p₁ ≫ i₁ + p₃ ≫ i₃) := by
      rw [hsum, Category.id_comp, Category.comp_id]
    have e11 : (p₁ ≫ i₁) ≫ g ≫ (p₁ ≫ i₁) = x • (p₁ ≫ i₁) := by
      have : (p₁ ≫ i₁) ≫ g ≫ (p₁ ≫ i₁) = p₁ ≫ (i₁ ≫ g ≫ p₁) ≫ i₁ := by
        simp only [Category.assoc]
      rw [this, hx, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    have e33 : (p₃ ≫ i₃) ≫ g ≫ (p₃ ≫ i₃) = y • (p₃ ≫ i₃) := by
      have : (p₃ ≫ i₃) ≫ g ≫ (p₃ ≫ i₃) = p₃ ≫ (i₃ ≫ g ≫ p₃) ≫ i₃ := by
        simp only [Category.assoc]
      rw [this, hy, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    have e13 : (p₁ ≫ i₁) ≫ g ≫ (p₃ ≫ i₃) = 0 := by
      have : (p₁ ≫ i₁) ≫ g ≫ (p₃ ≫ i₃) = p₁ ≫ (i₁ ≫ g ≫ p₃) ≫ i₃ := by
        simp only [Category.assoc]
      rw [this, h13 (i₁ ≫ g ≫ p₃), Limits.zero_comp, Limits.comp_zero]
    have e31 : (p₃ ≫ i₃) ≫ g ≫ (p₁ ≫ i₁) = 0 := by
      have : (p₃ ≫ i₃) ≫ g ≫ (p₁ ≫ i₁) = p₃ ≫ (i₃ ≫ g ≫ p₁) ≫ i₁ := by
        simp only [Category.assoc]
      rw [this, h31 (i₃ ≫ g ≫ p₁), Limits.zero_comp, Limits.comp_zero]
    rw [h1, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      Preadditive.comp_add, e11, e33, e13, e31, add_zero, zero_add]
  -- the cap-cup is a multiple of the projector on the unit
  obtain ⟨c, d, hcd⟩ := key (ε_ V V ≫ η_ V V)
  have hd : d • (p₃ ≫ i₃) = 0 := by
    have h1 := congrArg (fun g => g ≫ (p₃ ≫ i₃)) hcd
    have h2 : (ε_ V V ≫ η_ V V) ≫ p₃ ≫ i₃ = 0 := by
      have : (ε_ V V ≫ η_ V V) ≫ p₃ ≫ i₃ = ε_ V V ≫ (η_ V V ≫ p₃) ≫ i₃ := by
        simp only [Category.assoc]
      rw [this, h13 (η_ V V ≫ p₃), Limits.zero_comp, Limits.comp_zero]
    have h3 : (p₁ ≫ i₁) ≫ p₃ ≫ i₃ = 0 := by
      have : (p₁ ≫ i₁) ≫ p₃ ≫ i₃ = p₁ ≫ (i₁ ≫ p₃) ≫ i₃ := by simp only [Category.assoc]
      rw [this, h13 (i₁ ≫ p₃), Limits.zero_comp, Limits.comp_zero]
    have h4 : (p₃ ≫ i₃) ≫ p₃ ≫ i₃ = p₃ ≫ i₃ := by
      have h5 := congrArg (fun g => g ≫ (p₃ ≫ i₃)) hsum
      simp only [Preadditive.add_comp, Category.id_comp] at h5
      rw [h3, zero_add] at h5
      exact h5
    simp only [Preadditive.add_comp, Linear.smul_comp] at h1
    rw [h2, h3, h4, smul_zero, zero_add] at h1
    exact h1.symm
  rw [hd, add_zero] at hcd
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcd
    exact hU hcd
  have hP : p₁ ≫ i₁ = c⁻¹ • (ε_ V V ≫ η_ V V) := by
    rw [hcd, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨x, y, hxy⟩ := key f
  have hP3 : p₃ ≫ i₃ = 𝟙 (V ⊗ V) - c⁻¹ • (ε_ V V ≫ η_ V V) := by
    rw [← hP, ← hsum, add_sub_cancel_left]
  refine ⟨y, (x - y) * c⁻¹, ?_⟩
  rw [hxy, hP, hP3]
  module

end Span

section Complex

open JonesRep

/-- For `r ≥ 4` the square of `2 cos(π/r)` is greater than one. -/
theorem one_lt_two_mul_cos_sq {r : ℕ} (hr : 4 ≤ r) : 1 < (2 * Real.cos (Real.pi / r)) ^ 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Real.pi / r ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
  have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hr0).le
      (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_four] at h2
  have h3 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- **The scalars of the Kauffman form at a root of unity.** If `-a² - a⁻² = s · 2 cos(π/r)` for
a sign `s` and a nonzero complex number `a`, then `a = ζ A` or `a = ζ A⁻¹` for the number
`A = i e^{-πi/(2r)}` of the path model and a number `ζ` with `ζ² = s`, a fourth root of
unity. -/
theorem exists_mul_kauffmanA {r : ℕ} {s a : ℂ} (hs : s * s = 1) (ha : a ≠ 0)
    (h : -(a ^ 2) - a⁻¹ ^ 2 = s * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) :
    ∃ ζ : ℂ, ζ ^ 2 = s ∧ ζ ^ 4 = 1 ∧ (a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹) := by
  have hA := kauffmanA_ne_zero r
  have hcos : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) =
      -(kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) := by
    rw [kauffmanA_sq_add_inv_sq, neg_neg]
  rw [hcos] at h
  have key : (a ^ 2 - s * kauffmanA r ^ 2) * (a ^ 2 * kauffmanA r ^ 2 - s) = 0 := by
    field_simp at h
    linear_combination (-1 : ℂ) * h + kauffmanA r ^ 2 * hs
  have h4 : ∀ ζ : ℂ, ζ ^ 2 = s → ζ ^ 4 = 1 := fun ζ hζ => by
    rw [show ζ ^ 4 = ζ ^ 2 * ζ ^ 2 by ring, hζ, hs]
  rcases mul_eq_zero.mp key with h1 | h1
  · refine ⟨a / kauffmanA r, ?_, h4 _ ?_, Or.inl ?_⟩
    · rw [div_pow]
      field_simp
      linear_combination h1
    · rw [div_pow]
      field_simp
      linear_combination h1
    · field_simp
  · refine ⟨a * kauffmanA r, ?_, h4 _ ?_, Or.inr ?_⟩
    · rw [mul_pow]
      linear_combination h1
    · rw [mul_pow]
      linear_combination h1
    · field_simp

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {V : C} [ExactPairing V V]

/-- **The Kauffman form of the braiding at a root of unity.** Let `V` be a nonzero object of a
complex linear braided monoidal category with an exact pairing with itself of loop value
`s · 2 cos(π/r)` for a sign `s` and `r ≥ 4`. If the braiding of `V` with itself is a combination
of the identity and the cap-cup `U`, then it is `a + a⁻¹ U` with `a = ζ A` or `a = ζ A⁻¹`, for
the number `A = i e^{-πi/(2r)}` of the path model and a fourth root of unity `ζ` with
`ζ² = s`. -/
theorem exists_braiding_eq_kauffmanA {r : ℕ} (hr : 4 ≤ r) {s : ℂ} (hs : s * s = 1)
    (hloop : η_ V V ≫ ε_ V V = (s * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0)
    (hβ : ∃ a b : ℂ, (β_ V V).hom = a • 𝟙 (V ⊗ V) + b • (ε_ V V ≫ η_ V V)) :
    ∃ ζ a : ℂ, ζ ^ 2 = s ∧ ζ ^ 4 = 1 ∧ (a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹) ∧
      (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V) := by
  have hδ : (s * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) ^ 2 ≠ 1 := by
    rw [mul_pow, sq s, hs, one_mul, ← Complex.ofReal_pow]
    intro h1
    have h2 : (2 * Real.cos (Real.pi / r)) ^ 2 = 1 := by exact_mod_cast h1
    exact absurd h2 (one_lt_two_mul_cos_sq hr).ne'
  obtain ⟨a, ha, hδa, hβa⟩ := exists_braiding_eq hloop hV hδ hβ
  obtain ⟨ζ, h2, h4, hζ⟩ := exists_mul_kauffmanA hs ha hδa.symm
  exact ⟨ζ, a, h2, h4, hζ, hβa⟩

end Complex

end BraidRep.Kauffman

namespace BraidRep.SmallRank

open CategoryTheory MonoidalCategory TensorCat JonesRep

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {r : ℕ} {V : C} {W : ℕ → C}

/-- **The endomorphisms of `V ⊗ V` for an object of Temperley–Lieb type** at `r ≥ 4` in a fusion
category over `ℂ`, with an exact pairing with itself whose loop value is not `± 1`: every
endomorphism of `V ⊗ V = 1 ⊕ W 3` is a combination of the identity and the cap-cup. -/
theorem IsTLType.exists_eq_smul_id_add_smul_cupCap (h : IsTLType r V W) (hr : 4 ≤ r)
    [ExactPairing V V] {δ : ℂ} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (hδ : δ ^ 2 ≠ 1)
    (f : V ⊗ V ⟶ V ⊗ V) : ∃ x y : ℂ, f = x • 𝟙 (V ⊗ V) + y • (ε_ V V ≫ η_ V V) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have := IsLocallyFinite.hasKernels ℂ C
  have := h.simple_gen (by omega)
  obtain ⟨e⟩ := h.gen
  obtain ⟨u⟩ := h.unit
  obtain ⟨incD, prjD, incU, prjU, -, -, hsum, -, -⟩ := h.fusion 2 (by omega) (by omega)
  have hU : ε_ V V ≫ η_ V V ≠ 0 := by
    intro h0
    have h1 : (0 : ℂ) • 𝟙 (V ⊗ V) + (1 : ℂ) • (ε_ V V ≫ η_ V V) = 0 := by
      rw [h0, zero_smul, smul_zero, add_zero]
    exact one_ne_zero (Kauffman.eq_zero_of_smul_id_add_smul_cupCap hloop (id_nonzero V) hδ h1).2
  refine Kauffman.exists_eq_smul_id_add_smul_cupCap (X := W 3)
    (u.inv ≫ incD ≫ V ◁ e.hom) (V ◁ e.inv ≫ prjD ≫ u.hom) (incU ≫ V ◁ e.hom)
    (V ◁ e.inv ≫ prjU) ?_ ?_ (fun g => h.end_eq ℂ (by omega) (by omega) g) ?_ ?_ hU f
  · have h1 : (V ◁ e.inv ≫ prjD ≫ u.hom) ≫ u.inv ≫ incD ≫ V ◁ e.hom +
        (V ◁ e.inv ≫ prjU) ≫ incU ≫ V ◁ e.hom =
        V ◁ e.inv ≫ (prjD ≫ incD + prjU ≫ incU) ≫ V ◁ e.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.comp_add,
        Preadditive.add_comp]
    rw [h1, hsum, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  · intro g
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) g
    exact ⟨c, hc.symm⟩
  · intro g
    have h1 := h.hom_eq_zero (l := 1) (l' := 3) (by omega) (by omega) (by omega) (by omega) rfl
      (by omega) (u.hom ≫ g)
    rw [← cancel_epi u.hom, h1, Limits.comp_zero]
  · intro g
    have h1 := h.hom_eq_zero (l := 3) (l' := 1) (by omega) (by omega) (by omega) (by omega) rfl
      (by omega) (g ≫ u.inv)
    rw [← cancel_mono u.inv, h1, Limits.zero_comp]

variable [BraidedCategory C]

/-- **The braiding of an object of Temperley–Lieb type in a unitary braided fusion category**,
`r ≥ 4`: for every exact pairing of the object with itself there is a fourth root of unity `ζ`
such that the loop value is `ζ² · 2 cos(π/r)` and the braiding is `a + a⁻¹ U` with `a = ζ A` or
`a = ζ A⁻¹`, where `U` is the cap-cup and `A = i e^{-πi/(2r)}` the number of the path model. -/
theorem IsTLType.exists_braiding_eq_kauffmanA [DaggerCategory C] [IsUnitaryFusion C]
    (h : IsTLType r V W) (hr : 4 ≤ r) [ExactPairing V V] :
    ∃ ζ a : ℂ, ζ ^ 4 = 1 ∧ (a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹) ∧
      (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V) ∧
      η_ V V ≫ ε_ V V = (ζ ^ 2 * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have := h.simple_gen (by omega)
  obtain ⟨s, hs, hloop⟩ := h.exists_loop hr
  have hδ : (s * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) ^ 2 ≠ 1 := by
    rw [mul_pow, sq s, hs, one_mul, ← Complex.ofReal_pow]
    intro h1
    have h2 : (2 * Real.cos (Real.pi / r)) ^ 2 = 1 := by exact_mod_cast h1
    exact absurd h2 (Kauffman.one_lt_two_mul_cos_sq hr).ne'
  obtain ⟨ζ, a, h2, h4, ha, hβ⟩ := Kauffman.exists_braiding_eq_kauffmanA hr hs hloop
    (id_nonzero V) (h.exists_eq_smul_id_add_smul_cupCap hr hloop hδ _)
  exact ⟨ζ, a, h4, ha, hβ, by rw [h2, hloop]⟩

end BraidRep.SmallRank
