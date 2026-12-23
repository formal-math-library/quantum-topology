/-
The Fock space of the Heisenberg algebra with the action of the invertible power series.
-/
import Canon.Lemmas.ComplementaryLemmas.HeisenbergPair.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

/-!
# The Fock space

The Heisenberg algebra `k((t)) ⊕ k` acts on the polynomials in variables `x₀, x₁, …`: the central
element `(0, 1)` acts as the identity, `t ^ (-n - 1)` as multiplication by `xₙ`, `t ^ (n + 1)` as
`(n + 1) ∂ / ∂xₙ` and the constants as zero.  An invertible power series `u` acts by the
substitution `xₙ ↦ xₙ + cₙ`, where `cₙ` are the coefficients of `u' / u`.

## Main definitions

All names are in `ComplementaryLemmas.HeisenbergPair`.

* `fockAction`: the action of the Heisenberg algebra on polynomials.
* `translation`: the action of the invertible power series.
* `FockSpace`: the polynomials as a module over the Heisenberg algebra.

## Main results

* `one_lie`: the central element acts on the Fock space as the identity.
* `fockRepresentation_lie`: the two actions are compatible.
* `isAlgebraic_fockRepresentation`: the action of the group is algebraic, and its derivative is the
  action of the power series.
-/

noncomputable section

open HopfAlgebra LieAlgebra LaurentSeries MvPolynomial TensorProduct
open scoped PowerSeries

namespace ComplementaryLemmas.HeisenbergPair

open RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

section Operators

variable (k : Type*) [Field k]

/-- The linear polynomial `∑ cₙ xₙ` of the coefficients `cₙ` of the negative powers `t ^ (-n - 1)`
in a Laurent series. -/
def creation : LaurentSeries k →ₗ[k] MvPolynomial ℕ k :=
  Finsupp.linearCombination k X ∘ₗ polarCoeff k

/-- The derivation `∑ cₙ ∂ / ∂xₙ` of the coefficients `cₙ` of the powers `t ^ n` in the derivative
of a Laurent series. -/
def annihilation : LaurentSeries k →ₗ[k] Derivation k (MvPolynomial ℕ k) (MvPolynomial ℕ k) :=
  (mkDerivationEquiv k).toLinearMap ∘ₗ (Algebra.linearMap k (MvPolynomial ℕ k)).compLeft ℕ ∘ₗ
    derivCoeff k

variable {k}

/-- The derivation of a variable is constant. -/
@[simp]
theorem annihilation_X (f : LaurentSeries k) (n : ℕ) :
    annihilation k f (X n) = C (derivCoeff k f n) :=
  mkDerivation_X k _ n

/-- The derivation of a linear polynomial is constant. -/
theorem annihilation_creation (f h : LaurentSeries k) : annihilation k f (creation k h) =
    C (Finsupp.linearCombination k (derivCoeff k f) (polarCoeff k h)) := by
  rw [creation, LinearMap.comp_apply]
  induction polarCoeff k h using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single n c => simp [smul_eq_C_mul]

/-- The derivations commute. -/
theorem annihilation_comm (f h : LaurentSeries k) (p : MvPolynomial ℕ k) :
    annihilation k f (annihilation k h p) = annihilation k h (annihilation k f p) := by
  have h₀ : ⁅annihilation k f, annihilation k h⁆ = 0 := derivation_ext fun n ↦ by
    simp [Derivation.commutator_apply]
  rw [← sub_eq_zero, ← Derivation.commutator_apply, h₀, Derivation.zero_apply]

variable (k) in
/-- The action of an invertible power series `u` on polynomials: the substitution `xₙ ↦ xₙ + cₙ` for
the coefficients `cₙ` of `u' / u`. -/
def translation : Representation k k⟦X⟧ˣ (MvPolynomial ℕ k) where
  toFun u := (aeval fun n ↦ X n + C (PowerSeries.coeff n (logDerivative u))).toLinearMap
  map_one' := by
    refine (congrArg AlgHom.toLinearMap (algHom_ext fun n ↦ ?_)).trans AlgHom.toLinearMap_id
    simp
  map_mul' u v := by
    refine (congrArg AlgHom.toLinearMap (algHom_ext fun n ↦ ?_)).trans (AlgHom.comp_toLinearMap _ _)
    simp [logDerivative_mul, add_assoc]

/-- The group acts by automorphisms of the algebra of polynomials. -/
theorem translation_mul (u : k⟦X⟧ˣ) (p q : MvPolynomial ℕ k) :
    translation k u (p * q) = translation k u p * translation k u q :=
  map_mul (aeval fun n ↦ X n + C (PowerSeries.coeff n (logDerivative u))) p q

/-- The action on the variables. -/
theorem translation_X (u : k⟦X⟧ˣ) (n : ℕ) :
    translation k u (X n) = X n + C (PowerSeries.coeff n (logDerivative u)) :=
  aeval_X _ n

/-- The action on the constants. -/
theorem translation_C (u : k⟦X⟧ˣ) (c : k) : translation k u (C c) = C c :=
  aeval_C _ c

/-- The action on the linear polynomials. -/
theorem translation_creation (u : k⟦X⟧ˣ) (f : LaurentSeries k) :
    translation k u (creation k f) = creation k f + C (Finsupp.linearCombination k
      (fun n ↦ PowerSeries.coeff n (logDerivative u)) (polarCoeff k f)) := by
  rw [creation, LinearMap.comp_apply]
  induction polarCoeff k f using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    ring
  | single n c =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, translation_X,
      smul_add, smul_eq_mul, map_mul, smul_eq_C_mul (C _)]

/-- The group commutes with the derivations. -/
theorem translation_annihilation (u : k⟦X⟧ˣ) (f : LaurentSeries k) (p : MvPolynomial ℕ k) :
    translation k u (annihilation k f p) = annihilation k f (translation k u p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [derivation_C, translation_C, derivation_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, translation_mul, translation_mul, hp,
      translation_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, translation_X, map_add,
      derivation_C, add_zero, annihilation_X, translation_C]

end Operators

variable (k : Type*) [Field k] [CharZero k]

/-- The action of the Heisenberg algebra on the polynomials in `x₀, x₁, …`. -/
def fockAction : Heisenberg k →ₗ⁅k⁆ Module.End k (MvPolynomial ℕ k) where
  toFun x := (coords k x).2 • 1 + LinearMap.mulLeft k (creation k (coords k x).1) +
    (annihilation k (coords k x).1).toLinearMap
  map_add' x y := LinearMap.ext fun p ↦ by
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul, LinearMap.add_apply,
      LinearMap.mulLeft_apply, add_mul, Derivation.coeFn_coe, Derivation.add_apply]
    abel
  map_smul' c x := LinearMap.ext fun p ↦ by
    simp [mul_smul]
  map_lie' {x y} := LinearMap.ext fun p ↦ by
    simp only [coords_lie, Ring.lie_def, residuePairing_eq, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, smul_eq_C_mul, map_add, map_sub,
      Derivation.leibniz, derivation_C, smul_eq_mul, annihilation_creation,
      annihilation_comm (coords k x).1 (coords k y).1 p]
    exact (add_zero _).trans (by ring)

variable {k}

/-- The values of the action of the Heisenberg algebra on polynomials. -/
theorem fockAction_apply (x : Heisenberg k) (p : MvPolynomial ℕ k) : fockAction k x p =
    (coords k x).2 • p + creation k (coords k x).1 * p + annihilation k (coords k x).1 p :=
  rfl

/-- The central element acts as the identity. -/
theorem fockAction_one (p : MvPolynomial ℕ k) : fockAction k (one k : Heisenberg k) p = p := by
  rw [fockAction_apply, one, LinearEquiv.apply_symm_apply, map_zero, map_zero, one_smul, zero_mul,
    add_zero, Derivation.zero_apply, add_zero]

/-- The negative powers of `t` act as multiplication by the variables. -/
theorem fockAction_single (n : ℕ) (p : MvPolynomial ℕ k) :
    fockAction k ((coords k).symm (HahnSeries.single (-n - 1 : ℤ) 1, 0)) p = X n * p := by
  have h : annihilation k (HahnSeries.single (-n - 1 : ℤ) 1) = 0 := derivation_ext fun m ↦ by
    simp [derivCoeff_single]
  rw [fockAction_apply, LinearEquiv.apply_symm_apply, zero_smul, zero_add, creation,
    LinearMap.comp_apply, polarCoeff_single, Finsupp.linearCombination_single, one_smul, h,
    Derivation.zero_apply, add_zero]

/-- The positive powers of `t` act as multiples of the partial derivatives. -/
theorem fockAction_single_succ (n : ℕ) (p : MvPolynomial ℕ k) :
    fockAction k ((coords k).symm (HahnSeries.single (n + 1 : ℤ) 1, 0)) p =
      ((n : k) + 1) • pderiv n p := by
  have h₁ : polarCoeff k (HahnSeries.single (n + 1 : ℤ) 1) = 0 := Finsupp.ext fun m ↦ by
    rw [polarCoeff_apply, HahnSeries.coeff_single_of_ne (by omega), Finsupp.zero_apply]
  have h₂ : annihilation k (HahnSeries.single (n + 1 : ℤ) 1) = ((n : k) + 1) • pderiv n :=
    derivation_ext fun m ↦ by
      rw [annihilation_X, derivCoeff_apply, Derivation.smul_apply]
      obtain rfl | h := eq_or_ne m n
      · rw [HahnSeries.coeff_single_same, pderiv_X_self, mul_one, smul_eq_C_mul, mul_one]
      · rw [HahnSeries.coeff_single_of_ne (by omega), pderiv_X_of_ne h, mul_zero, smul_zero,
          map_zero]
  rw [fockAction_apply, LinearEquiv.apply_symm_apply, creation, LinearMap.comp_apply, h₁, h₂,
    map_zero, zero_smul, zero_mul, zero_add, zero_add, Derivation.smul_apply]

/-- The power series act as derivations. -/
theorem fockAction_inclusion (q : k⟦X⟧) (p : MvPolynomial ℕ k) :
    fockAction k (inclusion k q) p = annihilation k (HahnSeries.ofPowerSeries ℤ k q) p := by
  rw [fockAction_apply, coords_inclusion, creation, LinearMap.comp_apply, polarCoeff_ofPowerSeries,
    map_zero, zero_mul, zero_smul, zero_add, zero_add]

/-- The action of the group on polynomials is compatible with that of the Heisenberg algebra. -/
theorem translation_fockAction (u : k⟦X⟧ˣ) (x : Heisenberg k) (p : MvPolynomial ℕ k) :
    translation k u (fockAction k x p) = fockAction k (adjoint k u x) (translation k u p) := by
  have h : coords k (adjoint k u x) = ((coords k x).1, (coords k x).2 + residue u x) := by
    rw [adjoint_apply, map_add, map_smul, one, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_ <;> simp
  rw [fockAction_apply, fockAction_apply, h, map_add, map_add, map_smul, translation_mul,
    translation_creation, translation_annihilation, residue_apply, coeff_mul_ofPowerSeries]
  simp only [smul_eq_C_mul, map_add]
  ring

variable (k) in
/-- The Fock space: the polynomials in `x₀, x₁, …` as a module over the Heisenberg algebra. -/
def FockSpace : Type _ :=
  MvPolynomial ℕ k

instance : AddCommGroup (FockSpace k) :=
  inferInstanceAs (AddCommGroup (MvPolynomial ℕ k))

instance : Module k (FockSpace k) :=
  inferInstanceAs (Module k (MvPolynomial ℕ k))

instance : LieRingModule (Heisenberg k) (FockSpace k) :=
  LieRingModule.compLieHom (MvPolynomial ℕ k) (fockAction k)

instance : LieModule k (Heisenberg k) (FockSpace k) :=
  LieModule.compLieHom (MvPolynomial ℕ k) (fockAction k)

variable (k) in
/-- The vacuum vector of the Fock space: the polynomial `1`. -/
def vacuum : FockSpace k :=
  (1 : MvPolynomial ℕ k)

variable (k) in
/-- The action of the invertible power series on the Fock space. -/
def fockRepresentation : Representation k k⟦X⟧ˣ (FockSpace k) :=
  translation k

/-- The central element acts on the Fock space as the identity. -/
theorem one_lie (v : FockSpace k) : ⁅(one k : Heisenberg k), v⁆ = v :=
  fockAction_one v

/-- The vacuum vector generates the Fock space. -/
theorem lieSpan_vacuum : LieSubmodule.lieSpan k (Heisenberg k) {vacuum k} = ⊤ := by
  let N := LieSubmodule.lieSpan k (Heisenberg k) {vacuum k}
  have h (p : MvPolynomial ℕ k) : (show FockSpace k from p) ∈ N := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (C c : MvPolynomial ℕ k) = c • 1 := by rw [smul_eq_C_mul, mul_one]
      rw [this]
      exact N.smul_mem c (LieSubmodule.subset_lieSpan rfl)
    | add p q hp hq => exact N.add_mem hp hq
    | mul_X p n hp =>
      rw [mul_comm, ← fockAction_single]
      exact N.lie_mem hp
  exact eq_top_iff.2 fun v _ ↦ h v

/-- The actions of the Heisenberg algebra and the group on the Fock space are compatible. -/
theorem fockRepresentation_lie (u : k⟦X⟧ˣ) (x : Heisenberg k) (v : FockSpace k) :
    fockRepresentation k u ⁅x, v⁆ = ⁅adjoint k u x, fockRepresentation k u v⁆ :=
  translation_fockAction u x v

/-- The action of the group on the Fock space is algebraic, and its derivative is the action of the
power series. -/
theorem isAlgebraic_fockRepresentation :
    (powerSeriesUnits k).IsAlgebraic (fockRepresentation k) fun ξ ↦
      LieModule.toEnd k (Heisenberg k) (FockSpace k) (inclusion k (powerSeriesUnitsLieEquiv ξ)) :=
  isAlgebraic_adjoint.of_lieSpan fockRepresentation_lie lieSpan_vacuum <| by
    rintro _ rfl
    refine ⟨vacuum k ⊗ₜ 1, fun u ↦ ?_, fun ξ ↦ ?_⟩
    · have h : fockRepresentation k u (vacuum k) = vacuum k := translation_C u 1
      simp [h]
    · have h : ⁅inclusion k (powerSeriesUnitsLieEquiv ξ), vacuum k⁆ = 0 :=
        (fockAction_inclusion _ _).trans (Derivation.map_one_eq_zero _)
      simp [h, PointDerivation.toForm_one]

end ComplementaryLemmas.HeisenbergPair
