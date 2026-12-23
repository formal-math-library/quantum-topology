/-
Quantum `sl₂` at a sixteenth root of unity in the Crane–Yetter state sum: representatives of
the simple objects, and the sum over the colourings of one tetrahedron.
-/
import Canon.Lemmas.CraneYetter.Representatives
import Canon.Lemmas.CraneYetter.Tetrahedron
import Canon.Lemmas.QuantumSl2.IsingDimensions

/-!
# Quantum `sl₂` at a sixteenth root of unity and the Crane–Yetter state sum

The quotient category `QuantumSl2.FundamentalQuotient s` of quantum `sl₂`, for `q = s ^ 2` with
`q ^ 2` a primitive fourth root of unity, is a braided fusion category with a ribbon structure
and three classes of simple objects, of dimensions `1`, `d`, `1` with `d = s ^ 2 + s ^ (-2)`
and `d ^ 2 = 2`.

* `CraneYetter.tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2`: a sum over the classes of
  a function `g` of the dimension is `g 1 + g d + g 1`.
* `CraneYetter.tetrahedron.finsum_colouring_quantumSl2`: the sum over the colourings of one
  tetrahedron of the weight `A ∏_σ dim(c σ) ∏_τ f(dim(c τ))` is `A 16 (2 f(1) + 2 f(d))`,
  since `N = 1 + d² + 1 = 4` and `d² = 2`.
* `CraneYetter.tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex`,
  `CraneYetter.tetrahedron.finsum_colouring_quantumSl2_complex`: the same over the complex
  numbers for `s = exp(2πi/16)`, where `d = √2`.
* `CraneYetter.tetrahedron.sixteenthRoot`: the unit `exp(2πi/16)` of the complex numbers.
* `CraneYetter.exists_representatives_quantumSl2`: over the complex numbers, for
  `s = exp(2πi/16)`, the category has a family of simple objects as the state sum asks, with
  `N = 4 ≠ 0`.
-/

namespace CraneYetter

namespace tetrahedron

open CategoryTheory MonoidalCategory TensorCat QuantumSl2 QuantumSl2.FundamentalQuotient

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}
  {S : SimpleClass (FundamentalQuotient s) → FundamentalQuotient s}

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the sum over the classes of
simple objects of the quotient category of quantum `sl₂` of a function `g` of the dimension of
a simple object `S a` in the class `a` is `g 1 + g d + g 1`, where `d = s ^ 2 + s ^ (-2)`. -/
theorem finsum_comp_ribbonScalarDim_quantumSl2 (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (hS : ∀ a, Nonempty (S a ≅ a.out)) {M : Type*} [AddCommMonoid M] (g : k → M) :
    ∑ᶠ a : SimpleClass (FundamentalQuotient s), g (ribbonScalarDim k (twist s) (S a)) =
      g 1 + g ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) + g 1 := by
  obtain ⟨e, -, -, hd, -⟩ := exists_simpleClass_equiv_ribbonScalarDim_of_four hs
  have hSd : ∀ a, ribbonScalarDim k (twist s) (S a) = ribbonScalarDim k (twist s) a.out :=
    fun a => by
      obtain ⟨i⟩ := hS a
      exact ribbonScalarDim_eq_of_iso k (twist s) i
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_three, hSd, hSd, hSd, hd, hd,
    hd]
  rfl

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity: for the quotient category of
quantum `sl₂` with its twist, a simple object `S a` in each class `a` and bases `B` of the
spaces of morphisms `S a ⊗ S b ⟶ S c`, the sum over the colourings of one tetrahedron of the
weight `A ∏_σ dim(S (c σ)) ∏_τ f(dim(S (c τ)))` is `A 16 (2 f(1) + 2 f(d))`, where
`d = s ^ 2 + s ^ (-2)`. -/
theorem finsum_colouring_quantumSl2 (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (hS : ∀ a, Nonempty (S a ≅ a.out))
    {ι : SimpleClass (FundamentalQuotient s) → SimpleClass (FundamentalQuotient s) →
      SimpleClass (FundamentalQuotient s) → Type*}
    (B : ∀ a b c : SimpleClass (FundamentalQuotient s),
      Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) (A : k) (f : k → k)
    (F : Colouring complex (SimpleClass (FundamentalQuotient s)) ι →
      complex.OrdFourSimplex → k) :
    ∑ᶠ c : Colouring complex (SimpleClass (FundamentalQuotient s)) ι,
        A * (∏ᶠ σ : complex.OrdTriangle, ribbonScalarDim k (twist s) (S (c.face σ))) *
          (∏ᶠ τ : complex.OrdTetrahedron, f (ribbonScalarDim k (twist s) (S (c.tet τ)))) *
          ∏ᶠ ξ : complex.OrdFourSimplex, F c ξ =
      A * 16 * (2 * f 1 + 2 * f ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) := by
  have h2 : 2 ≤ 4 := by decide
  have := isFusion h2 hs
  rw [finsum_colouring_of_isRibbon (isRibbon_twist h2 hs) hS B A
      (fun t => f (ribbonScalarDim k (twist s) (S t))) F,
    finsum_comp_ribbonScalarDim_quantumSl2 hs hS (fun x => x ^ 2),
    finsum_comp_ribbonScalarDim_quantumSl2 hs hS (fun x => f x * x ^ 2),
    sq_add_inv_sq_of_four hs]
  ring

section Complex

variable {s : ℂˣ} {S : SimpleClass (FundamentalQuotient s) → FundamentalQuotient s}

/-- The unit `exp(2πi/16)` of the complex numbers. -/
noncomputable def sixteenthRoot : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16)) (Complex.exp_ne_zero _)

/-- For `s = exp(2πi/16)`, the sum over the classes of simple objects of the quotient category
of quantum `sl₂` of a function `g` of the dimension of a simple object `S a` in the class `a`
is `g 1 + g √2 + g 1`. -/
theorem finsum_comp_ribbonScalarDim_quantumSl2_complex
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (hS : ∀ a, Nonempty (S a ≅ a.out)) {M : Type*} [AddCommMonoid M] (g : ℂ → M) :
    ∑ᶠ a : SimpleClass (FundamentalQuotient s), g (ribbonScalarDim ℂ (twist s) (S a)) =
      g 1 + g (Real.sqrt 2 : ℝ) + g 1 := by
  rw [finsum_comp_ribbonScalarDim_quantumSl2 (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs) hS,
    sq_add_inv_sq_of_eq_exp_sixteenth hs]

/-- For `s = exp(2πi/16)`: for the quotient category of quantum `sl₂` with its twist, a simple
object `S a` in each class `a` and bases `B` of the spaces of morphisms `S a ⊗ S b ⟶ S c`, the
sum over the colourings of one tetrahedron of the weight
`A ∏_σ dim(S (c σ)) ∏_τ f(dim(S (c τ)))` is `A 16 (2 f(1) + 2 f(√2))`. -/
theorem finsum_colouring_quantumSl2_complex
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (hS : ∀ a, Nonempty (S a ≅ a.out))
    {ι : SimpleClass (FundamentalQuotient s) → SimpleClass (FundamentalQuotient s) →
      SimpleClass (FundamentalQuotient s) → Type*}
    (B : ∀ a b c : SimpleClass (FundamentalQuotient s),
      Module.Basis (ι a b c) ℂ (S a ⊗ S b ⟶ S c)) (A : ℂ) (f : ℂ → ℂ)
    (F : Colouring complex (SimpleClass (FundamentalQuotient s)) ι →
      complex.OrdFourSimplex → ℂ) :
    ∑ᶠ c : Colouring complex (SimpleClass (FundamentalQuotient s)) ι,
        A * (∏ᶠ σ : complex.OrdTriangle, ribbonScalarDim ℂ (twist s) (S (c.face σ))) *
          (∏ᶠ τ : complex.OrdTetrahedron, f (ribbonScalarDim ℂ (twist s) (S (c.tet τ)))) *
          ∏ᶠ ξ : complex.OrdFourSimplex, F c ξ =
      A * 16 * (2 * f 1 + 2 * f (Real.sqrt 2 : ℝ)) := by
  rw [finsum_colouring_quantumSl2 (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs) hS B,
    sq_add_inv_sq_of_eq_exp_sixteenth hs]

/-- The square of `√2` as a complex number. -/
theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The sum `2 · 1⁻¹ + 2 · (√2)⁻¹` of the inverse dimensions, weighted by the squares of the
dimensions, is `2 + √2`. -/
theorem two_mul_inv_add_two_mul_inv :
    2 * (1 : ℂ)⁻¹ + 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2 + (Real.sqrt 2 : ℝ) := by
  have h2 := ofReal_sqrt_two_sq
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [h] at h2
    norm_num at h2
  rw [inv_one, mul_one, show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 from by
    field_simp
    exact h2.symm]
  ring

/-- The number `2 + √2` is not zero. -/
theorem two_add_sqrt_two_ne_zero : (2 : ℂ) + (Real.sqrt 2 : ℝ) ≠ 0 := by
  have h : (0 : ℝ) < 2 + Real.sqrt 2 := by positivity
  exact_mod_cast h.ne'

/-- A multiple `A · 16 · (2 · 1⁻¹ + 2 · (√2)⁻¹)` of the sum of the dimensions `2 + √2` is that
sum only when `A · 16 = 1`. -/
theorem mul_sixteen_mul_eq_iff (A : ℂ) :
    A * 16 * (2 * (1 : ℂ)⁻¹ + 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 2 + (Real.sqrt 2 : ℝ) ↔
      A * 16 = 1 := by
  rw [two_mul_inv_add_two_mul_inv]
  constructor
  · intro h
    exact mul_right_cancel₀ two_add_sqrt_two_ne_zero (h.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul]

end Complex

end tetrahedron

open CategoryTheory MonoidalCategory TensorCat QuantumSl2 QuantumSl2.FundamentalQuotient in
/-- For `s = exp(2πi/16)`, the quotient category of quantum `sl₂` over the complex numbers
with its twist has a family of simple objects, one in each class, that contains the unit
object, with the scalars as endomorphisms and non-zero dimensions, whose squares add up to
`N = 4 ≠ 0`; the coupling spaces of the family have bases. -/
theorem exists_representatives_quantumSl2 {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    ∃ (S : SimpleClass (FundamentalQuotient s) → FundamentalQuotient s)
      (_ : ∀ a b c : SimpleClass (FundamentalQuotient s),
        Module.Basis (Fin (Module.finrank ℂ (S a ⊗ S b ⟶ S c))) ℂ (S a ⊗ S b ⟶ S c)),
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        (∃ a, S a = 𝟙_ (FundamentalQuotient s)) ∧
        (∀ a, Module.finrank ℂ (S a ⟶ S a) = 1) ∧
        (∀ a, ribbonScalarDim ℂ (twist s) (S a) ≠ 0) ∧
        (∑ᶠ a, ribbonScalarDim ℂ (twist s) (S a) ^ 2) ≠ 0 := by
  have h4 := isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  have := isFusion (by decide : 2 ≤ 4) h4
  obtain ⟨S, B, hS, h1, hend, hdim⟩ := exists_representatives_of_isFusion ℂ (twist s)
  refine ⟨S, B, hS, h1, hend, hdim, ?_⟩
  have hS' : ∀ a, Nonempty (S a ≅ a.out) := fun a => by
    obtain ⟨_, h⟩ := hS a
    exact (SimpleClass.mk_eq_mk_iff (S a) a.out).1 (h.trans (SimpleClass.mk_out a).symm)
  rw [tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex hs hS' (fun x => x ^ 2),
    tetrahedron.ofReal_sqrt_two_sq]
  norm_num

end CraneYetter
