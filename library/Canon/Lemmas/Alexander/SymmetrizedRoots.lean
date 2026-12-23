/-
The symmetrised multivariable Alexander polynomial and the halving of exponents.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Alexander.LinkAbelianization

/-!
# Symmetrised Alexander polynomials and the halving of exponents

A symmetrised multivariable Alexander polynomial of a link with `n` components has half-integral
exponents, so it is the image of a Laurent polynomial `D` with integral exponents under the map
that halves all exponents: `D` is the polynomial written in the square roots of the variables.
This file describes the polynomials `D` whose image is a symmetrised polynomial: they are the
products `s^a Δ₀(s₁², …, sₙ²)`, for a multivariable Alexander polynomial `Δ₀` and a vector `a` of
integers, that are symmetric up to sign under the inversion of all variables
(`Knot.Link.isSymmetrizedAlexanderPolynomial_mapDomain_half_iff`).  It also records the
polynomial `t₀² - t₀ + 1` of the trefoil in the multivariable form
(`Knot.Link.isMultivariableAlexanderPolynomial_torusKnot_two_three`), its symmetrised polynomial
`t₀⁻¹ - 1 + t₀` (`Knot.Link.isSymmetrizedAlexanderPolynomial_torusKnot_two_three`) and the
exponents that occur in the symmetrised polynomials of the trefoil.
-/

open scoped Manifold
open Metric

/-- Pushing forward along a map of the exponents commutes with subtraction. -/
theorem AddMonoidAlgebra.mapDomain_sub' {A B : Type*} (f : A → B) (p q : AddMonoidAlgebra ℤ A) :
    AddMonoidAlgebra.mapDomain f (p - q) =
      AddMonoidAlgebra.mapDomain f p - AddMonoidAlgebra.mapDomain f q :=
  eq_sub_of_add_eq (by rw [← AddMonoidAlgebra.mapDomain_add, sub_add_cancel])

namespace Knot

namespace Link

variable {n : ℕ}

/-- The halving of exponents `u ↦ u / 2`, from `ℤⁿ` to `ℚⁿ`, as an additive homomorphism. -/
def halfExponentHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) where
  toFun u i := (u i : ℚ) / 2
  map_zero' := by
    ext i
    simp
  map_add' u v := by
    ext i
    simp [add_div]

/-- The halving of exponents is injective. -/
theorem half_injective :
    Function.Injective (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) := by
  intro u v h
  funext i
  have h1 : (u i : ℚ) / 2 = (v i : ℚ) / 2 := congrFun h i
  exact_mod_cast (div_left_inj' (two_ne_zero (α := ℚ))).1 h1

/-- Halving the exponents of Laurent polynomials is injective. -/
theorem mapDomain_half_injective :
    Function.Injective (AddMonoidAlgebra.mapDomain (R := ℤ)
      (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)) :=
  AddMonoidAlgebra.mapDomain_injective half_injective

/-- Halving the exponents is multiplicative. -/
theorem mapDomain_half_mul (p q : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) (p * q) =
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) p *
        AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) q :=
  AddMonoidAlgebra.mapDomain_mul (R := ℤ) (halfExponentHom n) p q

/-- Halving the exponents sends `1` to `1`. -/
theorem mapDomain_half_one :
    AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)
      (1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.one_def]
  congr 1
  ext i
  simp

/-- Doubling the exponents and then halving them is the inclusion of `ℤⁿ` into `ℚⁿ`. -/
theorem mapDomain_half_mapDomain_two_smul (p : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => 2 • u) p) =
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) p := by
  rw [AddMonoidAlgebra.mapDomain_mapDomain']
  congr 1
  funext u i
  show (((2 • u) i : ℤ) : ℚ) / 2 = (u i : ℚ)
  rw [Pi.smul_apply, nsmul_eq_mul]
  push_cast
  ring

/-- Halving the exponents commutes with the inversion of all variables. -/
theorem mapDomain_neg_mapDomain_half (p : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v)
        (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) p) =
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) p) := by
  rw [AddMonoidAlgebra.mapDomain_mapDomain', AddMonoidAlgebra.mapDomain_mapDomain']
  congr 1
  funext u i
  simp only [Function.comp_apply, Pi.neg_apply]
  push_cast
  ring

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The symmetrised polynomial in the square roots of the variables.**  The image of a Laurent
polynomial `D` under the halving of exponents is a symmetrised multivariable Alexander
polynomial of the link exactly when `D = s^a Δ₀(s₁², …, sₙ²)` for a multivariable Alexander
polynomial `Δ₀` of the link and a vector `a` of integers, and `D` is symmetric up to sign under
the inversion of all variables. -/
theorem isSymmetrizedAlexanderPolynomial_mapDomain_half_iff
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D) ↔
      ∃ (Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
        L.IsMultivariableAlexanderPolynomial Δ₀ ∧
          D = AddMonoidAlgebra.single a (1 : ℤ) *
            AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => 2 • u) Δ₀ ∧
          (AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) D = D ∨
            AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) D = -D) := by
  have hsingle : ∀ a : Fin n → ℤ,
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.single a (1 : ℤ)) =
        AddMonoidAlgebra.single (fun i => (a i : ℚ) / 2) (1 : ℤ) := fun a =>
    AddMonoidAlgebra.mapDomain_single
  have hsym : ∀ E : AddMonoidAlgebra ℤ (Fin n → ℤ),
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v)
          (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) E) =
          AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) E ∨
        AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v)
          (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) E) =
          -AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) E) ↔
      (AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) E = E ∨
        AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) E = -E) := by
    intro E
    rw [mapDomain_neg_mapDomain_half, ← AddMonoidAlgebra.mapDomain_neg',
      mapDomain_half_injective.eq_iff, mapDomain_half_injective.eq_iff]
  constructor
  · intro h
    obtain ⟨Δ₀, a, hΔ₀, hΔ⟩ := h.exists_int
    obtain ⟨-, -, -, -, hs⟩ := h
    refine ⟨Δ₀, a, hΔ₀, mapDomain_half_injective ?_, (hsym D).1 hs⟩
    rw [hΔ, mapDomain_half_mul, hsingle, mapDomain_half_mapDomain_two_smul]
  · rintro ⟨Δ₀, a, hΔ₀, hD, hs⟩
    refine ⟨Δ₀, fun i => (a i : ℚ) / 2, hΔ₀, ?_, (hsym D).2 hs⟩
    rw [hD, mapDomain_half_mul, hsingle, mapDomain_half_mapDomain_two_smul]

/-- The Laurent polynomial `t₀² - t₀ + 1` is a multivariable Alexander polynomial of the trefoil,
the torus knot `T(2, 3)`. -/
theorem isMultivariableAlexanderPolynomial_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    (torusKnot 2 3 h).IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1 + 1) := by
  have := pathConnectedSpace_complement_torusKnot 2 3 h
  obtain ⟨Δ, hΔ⟩ := (torusKnot 2 3 h).exists_isMultivariableAlexanderPolynomial
  have h1 := (Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).1
    hΔ.isAlexanderPolynomial
  have h2 : (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 : LaurentPolynomial ℤ) =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)
        (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1 + 1) := by
    rw [map_add, map_sub, map_one, AddMonoidAlgebra.mapDomainRingEquiv_single,
      AddMonoidAlgebra.mapDomainRingEquiv_single]
    rfl
  rw [h2] at h1
  have h3 := h1.map (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)).symm
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h3
  exact hΔ.of_associated h3

/-- The coefficients of the image of a Laurent polynomial under an injective map of the
exponents. -/
theorem coeff_mapDomain_of_injective {A B : Type*} {f : A → B} (hf : Function.Injective f)
    (p : AddMonoidAlgebra ℤ A) (a : A) :
    (AddMonoidAlgebra.mapDomain f p).coeff (f a) = p.coeff a :=
  Finsupp.mapDomain_apply hf p.coeff a

/-- Halving the exponents of `s² - 1 + s⁻²` gives `t - 1 + t⁻¹`. -/
theorem mapDomain_half_trefoil :
    AddMonoidAlgebra.mapDomain (fun (u : Fin 1 → ℤ) (i : Fin 1) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.single (fun _ => 2) 1 - 1 + AddMonoidAlgebra.single (fun _ => -2) 1 :
          AddMonoidAlgebra ℤ (Fin 1 → ℤ)) =
      (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1 :
        AddMonoidAlgebra ℤ (Fin 1 → ℚ)) := by
  have e1 : (fun i : Fin 1 => (((fun _ => 2 : Fin 1 → ℤ) i : ℤ) : ℚ) / 2) = fun _ => 1 := by
    ext i
    norm_num
  have e2 : (fun i : Fin 1 => (((fun _ => -2 : Fin 1 → ℤ) i : ℤ) : ℚ) / 2) = fun _ => -1 := by
    ext i
    norm_num
  rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_sub', mapDomain_half_one,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single, e1, e2]
  abel

/-- The Laurent polynomial `t⁻¹ - 1 + t` is a symmetrised multivariable Alexander polynomial of
the trefoil, the torus knot `T(2, 3)`: it is `s² - 1 + s⁻² = s⁻² (s⁴ - s² + 1)` with the
exponents halved. -/
theorem isSymmetrizedAlexanderPolynomial_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial
      (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1) := by
  rw [← mapDomain_half_trefoil]
  refine (isSymmetrizedAlexanderPolynomial_mapDomain_half_iff _).2
    ⟨_, fun _ => -2, isMultivariableAlexanderPolynomial_torusKnot_two_three h, ?_, Or.inl ?_⟩
  · have e1 : (fun _ => -2 : Fin 1 → ℤ) + (2 • fun _ => 2) = fun _ => 2 := by
      ext i
      simp
    have e2 : (fun _ => -2 : Fin 1 → ℤ) + (2 • fun _ => 1) = 0 := by
      ext i
      simp
    rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_sub',
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, mul_add, mul_sub,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, e1, e2, smul_zero, add_zero, mul_one]
  · have e1 : -(fun _ => 2 : Fin 1 → ℤ) = fun _ => -2 := rfl
    have e2 : -(fun _ => -2 : Fin 1 → ℤ) = fun _ => 2 := by
      ext i
      simp
    rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_sub',
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, e1, e2, neg_zero]
    abel

/-- A symmetrised multivariable Alexander polynomial of the trefoil has no monomial `t^c` with
`c` other than `-1`, `0` and `1`. -/
theorem coeff_eq_zero_of_isSymmetrizedAlexanderPolynomial_torusKnot_two_three
    (h : Int.gcd 2 3 = 1) {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)}
    (hΔ : (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial Δ) {c : ℚ} (h1 : c ≠ -1)
    (h0 : c ≠ 0) (h1' : c ≠ 1) : Δ.coeff (fun _ => c) = 0 := by
  have := pathConnectedSpace_complement_torusKnot 2 3 h
  have key : ∀ a b : ℚ, ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
    fun a b => ⟨fun e => congrFun e 0, fun e => by rw [e]⟩
  have z : ∀ b : ℚ, ((0 : Fin 1 → ℚ) = fun _ => b) ↔ 0 = b :=
    fun b => ⟨fun e => congrFun e 0, fun e => by rw [← e]; rfl⟩
  have hV : (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
      AddMonoidAlgebra.single (fun _ => 1) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ)).coeff
        (fun _ => c) = 0 := by
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
      Pi.add_apply, Finsupp.single_apply, key, z, h1.symm, h0.symm, h1'.symm, if_false]
    norm_num
  have hne : (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
      AddMonoidAlgebra.single (fun _ => 1) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) ≠ 0 := by
    intro h2
    have h3 := congrArg (fun f : AddMonoidAlgebra ℤ (Fin 1 → ℚ) => f.coeff (fun _ => 1)) h2
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
      Pi.add_apply, Finsupp.single_apply, key, z, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h3
    norm_num at h3
  rcases (isSymmetrizedAlexanderPolynomial_torusKnot_two_three h).eq_or_eq_neg hΔ hne with
    rfl | rfl
  · exact hV
  · rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hV, neg_zero]

end Link

end Knot
