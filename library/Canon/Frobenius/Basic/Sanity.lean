/-
Tests for Frobenius algebras and symmetric Frobenius algebras.
-/
import Canon.Frobenius.Basic
import Canon.Frobenius.Triple
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Lemmas.Frobenius.OfLinearMaps
import Canon.Lemmas.Frobenius.OneLaw
import Canon.Lemmas.Frobenius.UpperTriangular
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for Frobenius algebras

Examples: the group algebra of a finite group with the coefficient of the identity, matrix
algebras with the trace, the dual numbers, the ground ring, a twisted trace on `2 × 2` matrices
(Frobenius, not symmetric).  Non-examples: upper triangular `2 × 2` matrices, polynomial rings,
the group-like bialgebra structure on a group algebra, the zero functional.  Properties: the
coproduct is a map of bimodules and is determined by `Δ 1`, which is a copairing for the form
`(a, b) ↦ ε (a * b)`; that form is non-degenerate; the module is finitely generated and
projective; the coalgebra structure is determined by the counit; over a field every
non-degenerate invariant form comes from a Frobenius structure; homomorphisms are bijective;
commutative Frobenius algebras are cocommutative and symmetric; over a commutative ring each of
the two Frobenius laws implies the other.
-/

namespace FrobeniusAlgebra

namespace Sanity

open scoped TensorProduct

open Coalgebra

/-! ### Examples -/

/-- The group algebra of a finite group is a Frobenius algebra: the counit is the coefficient of
the identity, so that the pairing of two group elements `g`, `h` is `1` if `g = h⁻¹` and `0`
otherwise, and the coproduct is `a ↦ ∑ g, (a * g) ⊗ g⁻¹`. -/
theorem groupAlgebra_frobenius (R G : Type*) [CommSemiring R] [Group G] [Fintype G]
    [DecidableEq G] :
    ∃ c : Coalgebra R (MonoidAlgebra R G), @FrobeniusAlgebra R (MonoidAlgebra R G) _ _ _ c ∧
      (∀ a : MonoidAlgebra R G, c.counit a = a.coeff 1) ∧
      (∀ g h : G, c.counit (MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single h (1 : R)) =
        if g = h⁻¹ then 1 else 0) ∧
      ∀ a : MonoidAlgebra R G, c.comul a =
        ∑ g : G, (a * MonoidAlgebra.single g (1 : R)) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R) := by
  refine ⟨Frobenius.groupCoalgebra R G, of_copairing _ _ _ _ _ _, fun _ => rfl, fun g h => ?_,
    fun a => Frobenius.copairingComul_apply _ _ _ a⟩
  change (MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single h (1 : R)).coeff 1 = _
  rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [mul_eq_one_iff_eq_inv]

/-- The matrix algebra is a Frobenius algebra: the counit is the trace and the coproduct is
`a ↦ ∑ i j, (a * E i j) ⊗ E j i`, where `E i j` are the matrix units. -/
theorem matrix_frobenius (R n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    ∃ c : Coalgebra R (Matrix n n R), @FrobeniusAlgebra R (Matrix n n R) _ _ _ c ∧
      (∀ a : Matrix n n R, c.counit a = Matrix.trace a) ∧
      ∀ a : Matrix n n R, c.comul a =
        ∑ p : n × n, (a * Matrix.single p.1 p.2 (1 : R)) ⊗ₜ[R] Matrix.single p.2 p.1 (1 : R) :=
  ⟨Frobenius.matrixCoalgebra R n, of_copairing _ _ _ _ _ _, fun _ => rfl,
    fun a => Frobenius.copairingComul_apply _ _ _ a⟩

/-- The `2 × 2` integer matrices are a Frobenius algebra, with the trace as counit and the
coproduct `a ↦ ∑ i j, (a * E i j) ⊗ E j i`. -/
theorem matrix_frobenius_int :
    ∃ c : Coalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ),
      @FrobeniusAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c ∧
      (∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.counit a = Matrix.trace a) ∧
      ∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.comul a =
        ∑ p : Fin 2 × Fin 2,
          (a * Matrix.single p.1 p.2 (1 : ℤ)) ⊗ₜ[ℤ] Matrix.single p.2 p.1 (1 : ℤ) :=
  matrix_frobenius ℤ (Fin 2)

/-- The dual numbers `R[ε]` are a Frobenius algebra: the counit is the coefficient of `ε`, and
the coproduct sends `1` to `1 ⊗ ε + ε ⊗ 1` and `ε` to `ε ⊗ ε`. -/
theorem dualNumber_frobenius (R : Type*) [CommSemiring R] :
    ∃ c : Coalgebra R (DualNumber R), @FrobeniusAlgebra R (DualNumber R) _ _ _ c ∧
      (∀ a : DualNumber R, c.counit a = a.snd) ∧
      c.comul 1 = (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] 1 ∧
      c.comul DualNumber.eps = (DualNumber.eps : DualNumber R) ⊗ₜ[R] DualNumber.eps := by
  refine ⟨Frobenius.dualNumberCoalgebra R, of_copairing _ _ _ _ _ _, fun _ => rfl, ?_, ?_⟩
  · refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  · refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]

/-- The ground ring, with its standard coalgebra structure (`Δ r = r • (1 ⊗ 1)`, `ε = id`), is a
Frobenius algebra. -/
theorem self_frobenius (R : Type*) [CommSemiring R] : FrobeniusAlgebra R R :=
  FrobeniusAlgebra.self R

/-- The `2 × 2` integer matrices with the counit `a ↦ tr (a * u)`, `u = !![1, 1; 0, 1]`, are a
Frobenius algebra. -/
theorem twisted_frobenius_int :
    ∃ c : Coalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ),
      @FrobeniusAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c ∧
      ∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.counit a = Matrix.trace (a * !![1, 1; 0, 1]) :=
  ⟨Frobenius.twistedMatrixCoalgebra ℤ (Fin 2) (Frobenius.MatrixWitness.shear ℤ),
    of_copairing _ _ _ _ _ _, fun _ => rfl⟩

/-! ### Non-examples -/

/-- The algebra of upper triangular `2 × 2` matrices over a nontrivial commutative ring carries
no Frobenius algebra structure, whatever the coproduct and counit. -/
theorem upperTriangular_not_frobenius (R : Type*) [CommRing R] [Nontrivial R]
    (T : Subalgebra R (Matrix (Fin 2) (Fin 2) R))
    (hT : ∀ M : Matrix (Fin 2) (Fin 2) R, M ∈ T ↔ M 1 0 = 0) (c : Coalgebra R T) :
    ¬ @FrobeniusAlgebra R T _ _ _ c := by
  have hT' : T = Frobenius.upperTriangular R :=
    SetLike.ext fun M => (hT M).trans (Frobenius.mem_upperTriangular R M).symm
  subst hT'
  intro h
  obtain ⟨x, hx, hx'⟩ := Frobenius.upperTriangular_exists_ne_zero R
    (@Coalgebra.counit R _ _ _ _ c.toCoalgebraStruct)
  refine hx (@eq_of_counit_mul_right R _ _ _ _ c h x 0 fun y => ?_)
  rw [hx' y, mul_zero, map_zero]

/-- A polynomial ring over a field carries no Frobenius algebra structure. -/
theorem polynomial_not_frobenius (K : Type*) [Field K] (c : Coalgebra K (Polynomial K)) :
    ¬ @FrobeniusAlgebra K (Polynomial K) _ _ _ c := fun h =>
  Polynomial.not_finite (@moduleFinite K (Polynomial K) _ _ _ c h)

/-- The group algebra `ℤ[C₂]` with its group-like coalgebra structure (`Δ g = g ⊗ g`,
`ε g = 1`), which makes it a bialgebra, is not a Frobenius algebra. -/
theorem not_frobenius_bialgebra :
    ¬ FrobeniusAlgebra ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  intro h
  have e := eq_counit_smul_one_of_bialgebra (R := ℤ)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))
  have e' := congrArg (fun a => a.coeff (Multiplicative.ofAdd (1 : ZMod 2))) e
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [MonoidAlgebra.one_def, hne] at e'

/-- The counit of a Frobenius algebra on a nontrivial ring is not zero. -/
theorem counit_ne_zero (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Nontrivial A]
    [Coalgebra R A] [FrobeniusAlgebra R A] : (counit : A →ₗ[R] R) ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (eq_of_counit_mul_left (R := R) fun c => by simp [h])

/-! ### Properties -/

section Properties

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- The coproduct is left linear over `A`: `Δ (a * b) = (a ⊗ 1) * Δ b`. -/
theorem comul_mul_left (a b : A) :
    (comul (a * b) : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul b :=
  comul_mul_eq_tmul_one_mul a b

/-- The coproduct is right linear over `A`: `Δ (a * b) = Δ a * (1 ⊗ b)`. -/
theorem comul_mul_right (a b : A) :
    (comul (a * b) : A ⊗[R] A) = comul a * ((1 : A) ⊗ₜ[R] b) :=
  comul_mul_eq_mul_one_tmul a b

/-- The coproduct is determined by its value at `1`: `Δ a = (a ⊗ 1) * Δ 1 = Δ 1 * (1 ⊗ a)`. -/
theorem comul_eq_mul_comul_one (a : A) :
    (comul a : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul 1 ∧
      (comul a : A ⊗[R] A) = comul 1 * ((1 : A) ⊗ₜ[R] a) := by
  constructor
  · rw [← comul_mul_left, mul_one]
  · rw [← comul_mul_right, one_mul]

/-- The element `Δ 1` is central: `(a ⊗ 1) * Δ 1 = Δ 1 * (1 ⊗ a)`. -/
theorem comul_one_central (a : A) :
    (a ⊗ₜ[R] (1 : A)) * (comul 1 : A ⊗[R] A) = comul 1 * ((1 : A) ⊗ₜ[R] a) := by
  rw [← (comul_eq_mul_comul_one a).1, ← (comul_eq_mul_comul_one a).2]

/-- The element `Δ 1` is a copairing for the form `(a, b) ↦ ε (a * b)`: whenever
`Δ 1 = ∑ x i ⊗ y i`, every `a` equals `∑ ε (a * x i) • y i` and `∑ ε (y i * a) • x i`. -/
theorem comul_one_copairing {ι : Type*} (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (a : A) :
    ∑ i ∈ s, (counit (a * x i) : R) • y i = a ∧ ∑ i ∈ s, (counit (y i * a) : R) • x i = a :=
  ⟨sum_counit_mul_smul s x y h a, sum_counit_mul_smul' s x y h a⟩

/-- The form `(a, b) ↦ ε (a * b)` of a Frobenius algebra is non-degenerate on both sides. -/
theorem pairing_nondegenerate :
    (∀ a : A, (∀ b : A, (counit (a * b) : R) = 0) → a = 0) ∧
      ∀ a : A, (∀ b : A, (counit (b * a) : R) = 0) → a = 0 :=
  ⟨fun _ h => eq_of_counit_mul_left (R := R) fun b => by rw [h b, zero_mul, map_zero],
    fun _ h => eq_of_counit_mul_right (R := R) fun b => by rw [h b, mul_zero, map_zero]⟩

omit [FrobeniusAlgebra R A] in
/-- The form `(a, b) ↦ ε (a * b)` is invariant: `ε ((a * b) * c) = ε (a * (b * c))`. -/
theorem pairing_invariant (a b c : A) :
    (counit (a * b * c) : R) = counit (a * (b * c)) := by
  rw [mul_assoc]

variable (R A) in
/-- A Frobenius algebra is finitely generated and projective as a module. -/
theorem finite_projective : Module.Finite R A ∧ Module.Projective R A :=
  ⟨moduleFinite R A, moduleProjective R A⟩

/-- The two-sided ideals and the left ideals contained in the kernel of the counit of a
Frobenius algebra over a ring are zero. -/
theorem ideal_eq_bot {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Coalgebra R A]
    [FrobeniusAlgebra R A] (I : Ideal A) (h : ∀ a ∈ I, (counit a : R) = 0) : I = ⊥ :=
  ideal_eq_bot_of_counit_eq_zero I h

end Properties

/-- A Frobenius coalgebra structure on an algebra is determined by its counit: if `(Δ₁, ε)` and
`(Δ₂, ε)` are the coproduct and counit of two coalgebra structures satisfying the Frobenius law,
then `Δ₁ = Δ₂`. -/
theorem coalgebra_unique {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (Δ₁ Δ₂ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R)
    (h₁ : ∃ c : Coalgebra R A, @FrobeniusAlgebra R A _ _ _ c ∧ c.comul = Δ₁ ∧ c.counit = ε)
    (h₂ : ∃ c : Coalgebra R A, @FrobeniusAlgebra R A _ _ _ c ∧ c.comul = Δ₂ ∧ c.counit = ε) :
    Δ₁ = Δ₂ := by
  obtain ⟨c₁, f₁, rfl, rfl⟩ := h₁
  obtain ⟨c₂, f₂, rfl, e⟩ := h₂
  rw [coalgebra_eq_of_counit_eq c₁ c₂ f₁ f₂ e.symm]

/-- Over a field, a finite-dimensional algebra with a non-degenerate invariant bilinear form `B`
has a Frobenius algebra structure whose pairing `(a, b) ↦ ε (a * b)` is `B`. -/
theorem exists_of_bilinForm {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (B : A →ₗ[K] A →ₗ[K] K)
    (hinv : ∀ a b c : A, B (a * b) c = B a (b * c))
    (hnd : ∀ a : A, (∀ b : A, B b a = 0) → a = 0) :
    ∃ c : Coalgebra K A, @FrobeniusAlgebra K A _ _ _ c ∧ ∀ a b : A, c.counit (a * b) = B a b := by
  have hε : ∀ a b : A, B.flip 1 (a * b) = B a b := fun a b => by
    rw [LinearMap.flip_apply, hinv, mul_one]
  obtain ⟨c, hc, hF⟩ := exists_coalgebra_of_form (B.flip 1)
    (fun a h => hnd a fun b => by rw [← hε b a]; exact h b)
  exact ⟨c, hF, fun a b => by rw [← hε a b]; exact LinearMap.congr_fun hc (a * b)⟩

/-- Every homomorphism of Frobenius algebras (a map of algebras and of coalgebras) is
bijective. -/
theorem hom_bijective {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B] [FrobeniusAlgebra R A]
    [FrobeniusAlgebra R B] (f : A →ₐc[R] B) : Function.Bijective f :=
  bialgHom_bijective f

/-- Every homomorphism of Frobenius algebras is invertible: it has an inverse that is again a
map of algebras and of coalgebras. -/
theorem hom_exists_inverse {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B] [FrobeniusAlgebra R A]
    [FrobeniusAlgebra R B] (f : A →ₐc[R] B) :
    ∃ g : B →ₐc[R] A, g.comp f = BialgHom.id R A ∧ f.comp g = BialgHom.id R B :=
  exists_bialgHom_inverse f

/-- The tensor product of two Frobenius algebras is a Frobenius algebra, for the product
`(a ⊗ b) * (a' ⊗ b') = (a * a') ⊗ (b * b')` and the tensor product coalgebra structure, in which
the coproduct of `a ⊗ b` is `Δ a ⊗ Δ b` with the two middle factors exchanged and the counit
of `a ⊗ b` is `ε b • ε a`. -/
theorem tensorProduct_frobenius {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B] [FrobeniusAlgebra R A]
    [FrobeniusAlgebra R B] :
    FrobeniusAlgebra R (A ⊗[R] B) ∧
      (∀ (a : A) (b : B), (comul (a ⊗ₜ[R] b) : (A ⊗[R] B) ⊗[R] (A ⊗[R] B)) =
        TensorProduct.tensorTensorTensorComm R A A B B (comul a ⊗ₜ[R] comul b)) ∧
      ∀ (a : A) (b : B), (counit (a ⊗ₜ[R] b) : R) = (counit b : R) • (counit a : R) :=
  ⟨tensorProduct, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A map of algebras between Frobenius algebras that only preserves the pairings
`(a, b) ↦ ε (a * b)` is injective but need not be bijective: the diagonal map from `ℚ` to
`ℚ × ℚ`, where the counit of `ℚ × ℚ` is half the sum of the coordinates. -/
theorem exists_algHom_injective_not_surjective :
    ∃ c : Coalgebra ℚ (Fin 2 → ℚ), @FrobeniusAlgebra ℚ (Fin 2 → ℚ) _ _ _ c ∧
      ∃ f : ℚ →ₐ[ℚ] (Fin 2 → ℚ),
        (∀ a b : ℚ, c.counit (f a * f b) = (counit (a * b) : ℚ)) ∧ Function.Injective f ∧
          ¬ Function.Surjective f := by
  refine ⟨Frobenius.Diagonal.coalgebra fun _ => Units.mk0 (2⁻¹ : ℚ) (by norm_num),
    Frobenius.Diagonal.frobeniusAlgebra _, Algebra.ofId ℚ (Fin 2 → ℚ), fun a b => ?_,
    fun a b h => ?_, fun h => ?_⟩
  · change Frobenius.Diagonal.counit _ _ = a * b
    rw [Frobenius.Diagonal.counit_apply]
    simp [Algebra.ofId_apply]
  · simpa [Algebra.ofId_apply] using congrFun h 0
  · obtain ⟨a, ha⟩ := h (Pi.single 0 1)
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp [Algebra.ofId_apply] at h0 h1
    rw [h0] at h1
    exact one_ne_zero h1

/-- A commutative Frobenius algebra is cocommutative. -/
theorem cocommutative_of_comm {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Coalgebra R A] [FrobeniusAlgebra R A] :
    (TensorProduct.comm R A A).toLinearMap ∘ₗ (comul : A →ₗ[R] A ⊗[R] A) = comul :=
  (isCocomm (R := R) (A := A)).comm_comp_comul

/-! ### The definition by four linear maps -/

/-- In a Frobenius algebra over a field the product `μ` and the unit `η` are associative and
unital, and the coproduct `Δ` and the counit `ε` are coassociative and counital, as equations of
linear maps with the associators and unitors written out. -/
theorem algebra_coalgebra_laws {K A : Type*} [Field K] [Ring A] [Algebra K A] [Coalgebra K A]
    [FrobeniusAlgebra K A] :
    (LinearMap.mul' K A ∘ₗ (LinearMap.mul' K A).rTensor A =
        LinearMap.mul' K A ∘ₗ (LinearMap.mul' K A).lTensor A ∘ₗ
          (TensorProduct.assoc K A A A).toLinearMap) ∧
      (LinearMap.mul' K A ∘ₗ (Algebra.linearMap K A).rTensor A =
        (TensorProduct.lid K A).toLinearMap) ∧
      (LinearMap.mul' K A ∘ₗ (Algebra.linearMap K A).lTensor A =
        (TensorProduct.rid K A).toLinearMap) ∧
      ((TensorProduct.assoc K A A A).toLinearMap ∘ₗ (comul : A →ₗ[K] A ⊗[K] A).rTensor A ∘ₗ
        comul = (comul : A →ₗ[K] A ⊗[K] A).lTensor A ∘ₗ comul) ∧
      ((TensorProduct.lid K A).toLinearMap ∘ₗ (counit : A →ₗ[K] K).rTensor A ∘ₗ comul =
        LinearMap.id) ∧
      ((TensorProduct.rid K A).toLinearMap ∘ₗ (counit : A →ₗ[K] K).lTensor A ∘ₗ comul =
        LinearMap.id) := by
  refine ⟨?_, ?_, ?_, Coalgebra.coassoc, ?_, ?_⟩
  · ext a b c
    simp [mul_assoc]
  · ext a
    simp
  · ext a
    simp
  · ext a
    simp
  · ext a
    simp

/-- In a Frobenius algebra over a field, `(μ ⊗ 1) ∘ (1 ⊗ Δ) = Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`, the
associators being written out. -/
theorem frobenius_law {K A : Type*} [Field K] [Ring A] [Algebra K A] [Coalgebra K A]
    [FrobeniusAlgebra K A] :
    ((LinearMap.mul' K A).rTensor A ∘ₗ (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ
        (comul : A →ₗ[K] A ⊗[K] A).lTensor A = comul ∘ₗ LinearMap.mul' K A) ∧
      ((comul : A →ₗ[K] A ⊗[K] A) ∘ₗ LinearMap.mul' K A =
        (LinearMap.mul' K A).lTensor A ∘ₗ (TensorProduct.assoc K A A A).toLinearMap ∘ₗ
          (comul : A →ₗ[K] A ⊗[K] A).rTensor A) :=
  ⟨comul_comp_mul_eq_rTensor.symm, comul_comp_mul_eq_lTensor⟩

/-- Over a commutative ring the law `Δ ∘ μ = (μ ⊗ 1) ∘ (1 ⊗ Δ)` alone makes an algebra with a
coalgebra structure a Frobenius algebra. -/
theorem frobenius_iff_rTensor_law {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Coalgebra R A] : FrobeniusAlgebra R A ↔
      (comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
        (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          (comul : A →ₗ[R] A ⊗[R] A).lTensor A :=
  ⟨fun h => h.comul_comp_mul_eq_rTensor, Supplements.frobeniusAlgebra_of_rTensor_law⟩

/-- Over a commutative ring the law `Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)` alone makes an algebra with a
coalgebra structure a Frobenius algebra. -/
theorem frobenius_iff_lTensor_law {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Coalgebra R A] : FrobeniusAlgebra R A ↔
      (comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
        (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (comul : A →ₗ[R] A ⊗[R] A).rTensor A :=
  ⟨fun h => h.comul_comp_mul_eq_lTensor, Supplements.frobeniusAlgebra_of_lTensor_law⟩

/-- A vector space with linear maps `μ`, `η`, `Δ`, `ε` subject to the associativity, unit,
coassociativity, counit and Frobenius laws is a Frobenius algebra: for the ring structure
`a * b = μ (a ⊗ b)`, `1 = η 1`, the given scalar action and the coalgebra structure `(Δ, ε)`,
the product map is `μ`, the unit map is `η`, the coproduct is `Δ` and the counit is `ε`. -/
theorem frobenius_of_laws {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (μ : A ⊗[K] A →ₗ[K] A) (η : K →ₗ[K] A) (Δ : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hassoc : μ ∘ₗ μ.rTensor A = μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc K A A A).toLinearMap)
    (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid K A).toLinearMap)
    (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid K A).toLinearMap)
    (hcoassoc : (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ)
    (hrcounit : ε.rTensor A ∘ₗ Δ = TensorProduct.mk K K A 1)
    (hlcounit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk K A K).flip 1)
    (hfrob₁ : Δ ∘ₗ μ =
      μ.rTensor A ∘ₗ (TensorProduct.assoc K A A A).symm.toLinearMap ∘ₗ Δ.lTensor A)
    (hfrob₂ : Δ ∘ₗ μ =
      μ.lTensor A ∘ₗ (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A) :
    letI := ringOfLinearMap μ η hassoc hone_mul hmul_one
    letI := algebraOfLinearMap μ η hassoc hone_mul hmul_one
    letI := coalgebraOfLinearMap Δ ε hcoassoc hrcounit hlcounit
    FrobeniusAlgebra K A ∧ LinearMap.mul' K A = μ ∧ Algebra.linearMap K A = η ∧
      (comul : A →ₗ[K] A ⊗[K] A) = Δ ∧ (counit : A →ₗ[K] K) = ε := by
  refine ⟨ofLinearMap μ η hassoc hone_mul hmul_one Δ ε hcoassoc hrcounit hlcounit hfrob₁ hfrob₂,
    mul'_ofLinearMap μ η hassoc hone_mul hmul_one, ?_, rfl, rfl⟩
  ext
  exact algebraMap_algebraOfLinearMap μ η hassoc hone_mul hmul_one 1

/-! ### Frobenius algebras as triples -/

/-- In a Frobenius algebra over a commutative ring, the counit and the element `Δ 1` form a
Frobenius algebra in the sense of triples `(A, ε, e)`: `Δ 1` is central and is normalised by
the counit. -/
theorem isFrobeniusTriple_counit_comul_one {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Coalgebra k A] [FrobeniusAlgebra k A] :
    Frobenius.IsFrobeniusTriple (counit : A →ₗ[k] k) (comul (1 : A)) where
  central := comul_one_central
  counit_rTensor := by simp
  counit_lTensor := by simp

/-! ### Symmetric Frobenius algebras -/

/-- The ground ring is a symmetric Frobenius algebra. -/
theorem self_isSymmetric (R : Type*) [CommSemiring R] : IsSymmetric R R where
  toFrobeniusAlgebra := self_frobenius R
  counit_mul_comm := by
    intro a b
    simp [mul_comm]

/-- The matrix algebra with the trace as counit is a symmetric Frobenius algebra. -/
theorem matrix_isSymmetric (R n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    ∃ c : Coalgebra R (Matrix n n R), @IsSymmetric R (Matrix n n R) _ _ _ c ∧
      ∀ a : Matrix n n R, c.counit a = Matrix.trace a :=
  ⟨Frobenius.matrixCoalgebra R n,
    @IsSymmetric.mk R (Matrix n n R) _ _ _ (Frobenius.matrixCoalgebra R n)
      (of_copairing _ _ _ _ _ _) fun a b => Matrix.trace_mul_comm a b,
    fun _ => rfl⟩

/-- A symmetric Frobenius algebra need not be commutative: the `2 × 2` integer matrices with
the trace as counit are a symmetric Frobenius algebra, and the matrix units `E 0 1` and `E 1 0`
do not commute. -/
theorem matrix_isSymmetric_int :
    ∃ c : Coalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ),
      @IsSymmetric ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c ∧
      (∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.counit a = Matrix.trace a) ∧
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * Matrix.single (1 : Fin 2) (0 : Fin 2) 1 ≠
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) 1 := by
  obtain ⟨c, h, hc⟩ := matrix_isSymmetric ℤ (Fin 2)
  refine ⟨c, h, hc, fun e => ?_⟩
  have e' := congrFun (congrFun e 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at e'

/-- The group algebra of a finite group with the coefficient of the identity as counit is a
symmetric Frobenius algebra, whether or not the group is commutative. -/
theorem groupAlgebra_isSymmetric (R G : Type*) [CommSemiring R] [Group G] [Fintype G] :
    ∃ c : Coalgebra R (MonoidAlgebra R G), @IsSymmetric R (MonoidAlgebra R G) _ _ _ c ∧
      ∀ a : MonoidAlgebra R G, c.counit a = a.coeff 1 := by
  classical
  refine ⟨Frobenius.groupCoalgebra R G,
    @IsSymmetric.mk R (MonoidAlgebra R G) _ _ _ (Frobenius.groupCoalgebra R G)
      (of_copairing _ _ _ _ _ _) fun a b => ?_, fun _ => rfl⟩
  change (a * b).coeff 1 = (b * a).coeff 1
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => ?_
  rw [mul_comm (a.coeff y), mul_eq_one_comm]

/-- A Frobenius algebra that is not symmetric: no coalgebra structure on the `2 × 2` integer
matrices with counit `a ↦ tr (a * u)`, `u = !![1, 1; 0, 1]`, is a symmetric Frobenius algebra. -/
theorem twisted_not_isSymmetric :
    ∀ c : Coalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ),
      (∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.counit a = Matrix.trace (a * !![1, 1; 0, 1])) →
        ¬ @IsSymmetric ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c := by
  intro c hc h
  have e := @IsSymmetric.counit_mul_comm ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c h
    (Matrix.single 1 0 1) (Matrix.single 0 0 1)
  rw [hc, hc] at e
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at e

/-- The tensor product of two symmetric Frobenius algebras is a symmetric Frobenius algebra. -/
theorem tensorProduct_isSymmetric {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B] [IsSymmetric R A]
    [IsSymmetric R B] : IsSymmetric R (A ⊗[R] B) :=
  isSymmetric_tensorProduct

/-- A commutative Frobenius algebra is symmetric. -/
theorem isSymmetric_of_commutative {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Coalgebra R A] [FrobeniusAlgebra R A] : IsSymmetric R A :=
  isSymmetric_of_comm

/-- A Frobenius algebra is symmetric exactly when `ε ∘ μ = ε ∘ μ ∘ τ`, where `τ` is the flip
of `A ⊗ A`. -/
theorem isSymmetric_iff_comp_comm {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] :
    IsSymmetric R A ↔ FrobeniusAlgebra R A ∧
      (counit : A →ₗ[R] R) ∘ₗ LinearMap.mul' R A =
        (counit : A →ₗ[R] R) ∘ₗ LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap := by
  constructor
  · intro h
    refine ⟨h.toFrobeniusAlgebra, ?_⟩
    ext a b
    simpa using h.counit_mul_comm a b
  · rintro ⟨h, e⟩
    exact { h with counit_mul_comm := fun a b => by simpa using LinearMap.congr_fun e (a ⊗ₜ[R] b) }

/-- In a symmetric Frobenius algebra the element `Δ 1` is invariant under the flip of
`A ⊗ A`. -/
theorem comm_comul_one_eq {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] [IsSymmetric R A] :
    TensorProduct.comm R A A (comul (1 : A)) = comul (1 : A) :=
  comm_comul_one

/-- For the twisted trace on `2 × 2` integer matrices the element `Δ 1` of the Frobenius
structure is not invariant under the flip: it is `∑ i j, (E i j * u⁻¹) ⊗ E j i`. -/
theorem twisted_comul_one :
    ∃ c : Coalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ),
      @FrobeniusAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ c ∧
      (∀ a : Matrix (Fin 2) (Fin 2) ℤ, c.counit a = Matrix.trace (a * !![1, 1; 0, 1])) ∧
      c.comul 1 = ∑ p : Fin 2 × Fin 2,
        (Matrix.single p.1 p.2 (1 : ℤ) * !![1, -1; 0, 1]) ⊗ₜ[ℤ] Matrix.single p.2 p.1 (1 : ℤ) := by
  refine ⟨Frobenius.twistedMatrixCoalgebra ℤ (Fin 2) (Frobenius.MatrixWitness.shear ℤ),
    of_copairing _ _ _ _ _ _, fun _ => rfl, ?_⟩
  refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
  simp only [one_mul]
  rfl

end Sanity

end FrobeniusAlgebra
