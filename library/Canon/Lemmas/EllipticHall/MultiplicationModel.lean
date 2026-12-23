/-
A representation of half of the specialised elliptic Hall algebra on polynomials.
-/
import Canon.Lemmas.EllipticHall.QuantumTorus
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomials as a module of the half plane of the specialised algebra

The quantum torus acts on functions of integer exponents by shifting and scaling in the first
variable.  The generators `u_(m,n)` with `m ≥ 0` keep the polynomials among these functions, so
`u_(1,0)` multiplies by a multiple of the first variable there.

## Main results

* `EllipticHall.exists_multiplicationModel`: this representation with two of its values.
-/

noncomputable section

namespace EllipticHall

open MvPolynomial

variable {K : Type*} [Field K]

/-- A function of integer exponents for each polynomial: its coefficients, `0` off the natural
exponents. -/
def exponentInclusion : MvPolynomial ℕ K →ₗ[K] ((ℕ →₀ ℤ) → K) :=
  (MvPolynomial.basisMonomials ℕ K).constr K fun d =>
    Pi.single (d.mapRange Nat.cast (by simp)) (1 : K)

/-- The function of a monomial. -/
theorem exponentInclusion_monomial (d : ℕ →₀ ℕ) (c : K) :
    exponentInclusion (monomial d c) = Pi.single (d.mapRange Nat.cast (by simp)) c := by
  have h : monomial d c = c • MvPolynomial.basisMonomials ℕ K d := by simp [smul_monomial]
  rw [h, map_smul, exponentInclusion, Module.Basis.constr_basis, ← Pi.single_smul', smul_eq_mul,
    mul_one]

/-- The function at a natural exponent is the coefficient. -/
theorem exponentInclusion_apply (P : MvPolynomial ℕ K) (d : ℕ →₀ ℕ) :
    exponentInclusion P (d.mapRange Nat.cast (by simp)) = P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [exponentInclusion_monomial, coeff_monomial, Pi.single_apply]
    exact if_congr ((Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) (by simp)
      Nat.cast_injective).eq_iff.trans eq_comm) rfl rfl
  | add P Q hP hQ => rw [map_add, Pi.add_apply, hP, hQ, coeff_add]

/-- Different polynomials have different functions. -/
theorem exponentInclusion_injective :
    Function.Injective (exponentInclusion : MvPolynomial ℕ K →ₗ[K] _) := fun P Q h =>
  MvPolynomial.ext P Q fun d => by
    rw [← exponentInclusion_apply, ← exponentInclusion_apply, h]

/-- The operator of a lattice vector `(m, n)`: shift by `m` in the first exponent and scale. -/
def exponentShift (c s : Kˣ) (x : ℤ × ℤ) : Module.End K ((ℕ →₀ ℤ) → K) where
  toFun f p :=
    ((c ^ x.1 * s ^ (x.2 * (x.1 - 2 * p 0)) : Kˣ) : K) * f (p - Finsupp.single 0 x.1)
  map_add' f g := by funext p; simp [mul_add]
  map_smul' a f := by funext p; simp [mul_left_comm]

/-- The shifts multiply as the quantum torus does. -/
theorem exponentShift_mul (c s : Kˣ) (x y : ℤ × ℤ) :
    exponentShift c s x * exponentShift c s y =
      ((s ^ det x y : Kˣ) : K) • exponentShift c s (x + y) := by
  refine LinearMap.ext fun f => funext fun p => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    exponentShift, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Units.val_mul, Prod.fst_add,
    Prod.snd_add, Finsupp.single_add, sub_sub]
  congr 2
  have key : ∀ a b P Q D R : ℤ, P + Q = D + R →
      c ^ a * s ^ P * c ^ b * s ^ Q = s ^ D * c ^ (a + b) * s ^ R := fun a b P Q D R h => by
    calc c ^ a * s ^ P * c ^ b * s ^ Q = c ^ a * c ^ b * (s ^ P * s ^ Q) := by ac_rfl
      _ = c ^ (a + b) * (s ^ D * s ^ R) := by rw [← zpow_add, ← zpow_add, ← zpow_add, h]
      _ = s ^ D * c ^ (a + b) * s ^ R := by ac_rfl
  refine key _ _ _ _ _ _ ?_
  simp [det]
  ring

/-- A shift of a monomial. -/
theorem exponentShift_monomial (c s : Kˣ) (x : ℤ × ℤ) (hx : 0 ≤ x.1) (d : ℕ →₀ ℕ) (a : K) :
    exponentShift c s x (exponentInclusion (monomial d a)) =
      exponentInclusion (monomial (d + Finsupp.single 0 x.1.toNat)
        (((c ^ x.1 * s ^ (x.2 * (x.1 - 2 * ((d 0 : ℤ) + x.1))) : Kˣ) : K) * a)) := by
  rw [exponentInclusion_monomial, exponentInclusion_monomial,
    Finsupp.mapRange_add (by simp), Finsupp.mapRange_single, Int.toNat_of_nonneg hx]
  refine funext fun p => ?_
  simp only [exponentShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases h : p = d.mapRange Nat.cast (by simp) + Finsupp.single 0 x.1
  · subst h
    simp
  · rw [if_neg h, if_neg fun h' => h (sub_eq_iff_eq_add.1 h'), mul_zero]

/-- The operators which keep the polynomials. -/
def polynomialStabiliser : Subalgebra K (Module.End K ((ℕ →₀ ℤ) → K)) where
  carrier := {f | ∀ P, f (exponentInclusion P) ∈ LinearMap.range exponentInclusion}
  mul_mem' {f g} hf hg P := by
    obtain ⟨Q, hQ⟩ := hg P
    rw [Module.End.mul_apply, ← hQ]
    exact hf Q
  one_mem' P := LinearMap.mem_range_self _ P
  add_mem' {f g} hf hg P := by
    rw [LinearMap.add_apply]
    exact add_mem (hf P) (hg P)
  zero_mem' P := by simp
  algebraMap_mem' r P := by
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ P)

/-- An operator that keeps the polynomials, on the polynomials. -/
def restrictPolynomial (f : polynomialStabiliser (K := K)) :
    Module.End K (MvPolynomial ℕ K) :=
  (LinearEquiv.ofInjective exponentInclusion exponentInclusion_injective).symm.toLinearMap ∘ₗ
    ((f.1 ∘ₗ exponentInclusion).codRestrict _ f.2)

/-- The restricted operator has the values of the operator. -/
theorem exponentInclusion_restrictPolynomial (f : polynomialStabiliser (K := K))
    (P : MvPolynomial ℕ K) :
    exponentInclusion (restrictPolynomial f P) = f.1 (exponentInclusion P) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective exponentInclusion exponentInclusion_injective).apply_symm_apply
      ⟨_, f.2 P⟩)

/-- Restriction to the polynomials is a homomorphism. -/
def restrictPolynomialHom :
    polynomialStabiliser (K := K) →ₐ[K] Module.End K (MvPolynomial ℕ K) :=
  AlgHom.ofLinearMap
    { toFun := restrictPolynomial
      map_add' := fun f g => LinearMap.ext fun P => exponentInclusion_injective <| by
        simp [exponentInclusion_restrictPolynomial]
      map_smul' := fun a f => LinearMap.ext fun P => exponentInclusion_injective <| by
        simp [exponentInclusion_restrictPolynomial] }
    (LinearMap.ext fun P => exponentInclusion_injective <| by
      simp [exponentInclusion_restrictPolynomial])
    fun f g => LinearMap.ext fun P => exponentInclusion_injective <| by
      simp [exponentInclusion_restrictPolynomial]

/-- Generators of the half plane of the specialised algebra. -/
abbrev halfPlaneGenerators (s : Kˣ) : Subalgebra K (DiagonalAlgebra s) :=
  Algebra.adjoin K (DiagonalAlgebra.u s '' {x : Index | 0 ≤ (x : ℤ × ℤ).1})

/-- **The half plane of the specialised algebra acts on polynomials**, `u_(1,0)` multiplying by a
multiple of the first variable and `u_(0,1)` scaling that variable. -/
theorem exists_multiplicationModel (c s : Kˣ) (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) :
    ∃ ρ : halfPlaneGenerators s →ₐ[K] Module.End K (MvPolynomial ℕ K),
      ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
        (hm : DiagonalAlgebra.u s x ∈ halfPlaneGenerators s),
        ((x : ℤ × ℤ) = (1, 0) → ∀ f, ρ ⟨_, hm⟩ f =
          (torusScalar s x * (c : K)) • (X 0 * f)) ∧
        ((x : ℤ × ℤ) = (0, 1) → ρ ⟨_, hm⟩ (X 0) =
          (torusScalar s x * ((s ^ (-2 : ℤ) : Kˣ) : K)) • X 0) := by
  obtain ⟨φ, hφ⟩ := exists_representation_of_shifts s hs (exponentShift c s)
    (exponentShift_mul c s)
  have hle : halfPlaneGenerators s ≤ polynomialStabiliser.comap φ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩ P
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      show φ _ _ ∈ _
      rw [hφ, LinearMap.smul_apply, exponentShift_monomial c s _ hx, ← map_smul]
      exact LinearMap.mem_range_self _ _
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact add_mem hP hQ
  refine ⟨restrictPolynomialHom.comp
    ((φ.comp (halfPlaneGenerators s).val).codRestrict _ fun a => hle a.2),
    fun x hx hm => ⟨fun he f => ?_, fun he => ?_⟩⟩
  · refine exponentInclusion_injective ?_
    refine (exponentInclusion_restrictPolynomial _ f).trans ?_
    show φ (DiagonalAlgebra.u s x) (exponentInclusion f) = _
    rw [hφ, LinearMap.smul_apply, map_smul, ← smul_smul]
    congr 1
    induction f using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [he, exponentShift_monomial c s _ zero_le_one, ← map_smul, X, monomial_mul, smul_monomial,
        add_comm d]
      simp
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, mul_add, map_add, smul_add]
  · refine exponentInclusion_injective ?_
    refine (exponentInclusion_restrictPolynomial _ _).trans ?_
    show φ (DiagonalAlgebra.u s x) (exponentInclusion (X 0)) = _
    rw [hφ, LinearMap.smul_apply, map_smul, he, X, exponentShift_monomial c s _ le_rfl,
      ← smul_smul, ← map_smul, ← map_smul]
    simp
    simp only [← map_smul, smul_monomial, smul_eq_mul, mul_one]

end EllipticHall
