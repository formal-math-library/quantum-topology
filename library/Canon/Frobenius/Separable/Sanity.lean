/-
Tests for separable algebras and fully dualizable algebras.
-/
import Canon.Frobenius.Separable
import Canon.Lemmas.Frobenius.SeparableFinite
import Canon.Lemmas.Frobenius.ClassicallySeparable
import Canon.Lemmas.Frobenius.CentralTensor
import Canon.Lemmas.Frobenius.EnvelopingProjective
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.ComplementaryLemmas.SeparableAlgebra.EtaleCentre
import Canon.Frobenius.Witnesses.Examples
import Canon.RingTheory.Frobenius.Separable
import Canon.TensorCat.SeparableAlgebra.Sanity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Tests for separable and fully dualizable algebras

Examples: the ground ring, quotients of the ground ring, `k × k`, matrix algebras. Non-examples:
the dual numbers (finitely generated free, not separable), `ℚ[X]` over `ℚ`, `ZMod n` over `ℤ`
(separable and finitely generated, not projective). Properties: a separable projective algebra
is finitely generated, a separable algebra over a field is semisimple and stays so after field
extensions, and conversely a finite-dimensional algebra over a field with that property is
separable; separability passes to quotient algebras, to finite products and to base changes, a
separability element is an idempotent of the enveloping algebra and splits the multiplication
map as a map of bimodules, separability is projectivity over the enveloping algebra, the
comparison with unramified algebras in the commutative case and with separable extensions of
fields, and a Frobenius algebra whose element `∑ xᵢ yᵢ` is invertible is separable. The separable
`k`-algebras are the separable algebra objects of the monoidal category of `k`-modules
(`TensorCat.IsSeparableAlgebra`), and over a field they are the finite-dimensional semisimple
algebras with an étale centre (`Algebra.IsSeparableAlgebra`).
-/

namespace Frobenius

namespace SeparableSanity

open scoped TensorProduct

open CentralTensor MatrixWitness

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-! ### Separable algebras: examples -/

/-- A commutative ring is separable over itself. -/
theorem isSeparableAlgebra_self (k : Type*) [CommRing k] : IsSeparableAlgebra k k :=
  QuotientWitness.isSeparableAlgebra_self k

/-- Matrix algebras over a commutative ring are separable. -/
theorem isSeparableAlgebra_matrix (k : Type*) [CommRing k] (n : Type*) [Fintype n]
    [DecidableEq n] : IsSeparableAlgebra k (Matrix n n k) :=
  MatrixWitness.isSeparableAlgebra_matrix

/-- `M₂(ℤ)` is a separable `ℤ`-algebra. -/
theorem isSeparableAlgebra_matrix_int : IsSeparableAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  MatrixWitness.isSeparableAlgebra_matrix

/-- The element `∑ᵢ Eᵢ₀ ⊗ E₀ᵢ` is a separability element of `M₂(ℤ)`: it is central and its
product is the identity matrix. -/
theorem sepElement_int_spec :
    IsCentralElement (sepElement ℤ (Fin 2) 0) ∧
      LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (sepElement ℤ (Fin 2) 0) = 1 :=
  ⟨sepElement_isCentralElement 0, mul'_sepElement 0⟩

/-- The product algebra `k × k` is separable, with separability element
`(1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)`. -/
theorem isSeparableAlgebra_prod_self (k : Type*) [CommRing k] : IsSeparableAlgebra k (k × k) := by
  refine ⟨((1, 0) : k × k) ⊗ₜ[k] ((1, 0) : k × k) + ((0, 1) : k × k) ⊗ₜ[k] ((0, 1) : k × k),
    fun w => ?_, ?_⟩
  · have h1 : w * ((1, 0) : k × k) = w.1 • ((1, 0) : k × k) := by ext <;> simp
    have h2 : w * ((0, 1) : k × k) = w.2 • ((0, 1) : k × k) := by ext <;> simp
    have h3 : ((1, 0) : k × k) * w = w.1 • ((1, 0) : k × k) := by ext <;> simp
    have h4 : ((0, 1) : k × k) * w = w.2 • ((0, 1) : k × k) := by ext <;> simp
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, h2, h3, h4, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  · simp

/-- A `k`-algebra whose structure map is surjective is separable. -/
theorem isSeparableAlgebra_of_surjective_algebraMap
    (h : Function.Surjective (algebraMap k A)) : IsSeparableAlgebra k A :=
  QuotientWitness.isSeparableAlgebra_of_surjective h

/-- `ZMod n` is a separable `ℤ`-algebra. -/
theorem isSeparableAlgebra_int_zmod (n : ℕ) : IsSeparableAlgebra ℤ (ZMod n) :=
  QuotientWitness.isSeparableAlgebra_int_zmod n

/-! ### Separable algebras: non-examples -/

/-- The dual numbers over `ℤ` are not separable. -/
theorem not_isSeparableAlgebra_dualNumber_int : ¬ IsSeparableAlgebra ℤ (DualNumber ℤ) :=
  DualNumberWitness.not_isSeparableAlgebra_dualNumber

/-- The dual numbers over a nontrivial ring are not separable. -/
theorem not_isSeparableAlgebra_dualNumber (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsSeparableAlgebra k (DualNumber k) :=
  DualNumberWitness.not_isSeparableAlgebra_dualNumber

/-- The polynomial ring `ℚ[X]` is not a separable `ℚ`-algebra. -/
theorem not_isSeparableAlgebra_polynomial : ¬ IsSeparableAlgebra ℚ (Polynomial ℚ) := by
  intro h
  have := h.finite_of_projective
  exact Polynomial.not_finite this

/-! ### Separable algebras: properties -/

/-- A separable algebra that is projective as a module is finitely generated as a module. -/
theorem isSeparableAlgebra_finite_of_projective (h : IsSeparableAlgebra k A)
    [Module.Projective k A] : Module.Finite k A :=
  h.finite_of_projective

/-- A separable algebra over a field is finite-dimensional. -/
theorem isSeparableAlgebra_finite_of_field {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (h : IsSeparableAlgebra K B) : Module.Finite K B :=
  h.finite_of_projective

/-- A separable algebra over a field is a semisimple ring: averaging a linear retraction against
a separability element makes it linear over the algebra, as in the proof of Maschke's theorem. -/
theorem isSemisimpleRing_of_isSeparableAlgebra {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (h : IsSeparableAlgebra K B) : IsSemisimpleRing B :=
  h.isSemisimpleRing

/-- Separability passes to quotient algebras: the image of a separability element under a
surjective algebra map is a separability element. -/
theorem isSeparableAlgebra_of_surjective {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (h : IsSeparableAlgebra k A) : IsSeparableAlgebra k B :=
  h.of_surjective f hf

/-- A separability element is an idempotent of the enveloping algebra `A ⊗ Aᵐᵒᵖ`. -/
theorem toEnveloping_mul_self_of_central {e : A ⊗[k] A} (hc : IsCentralElement e)
    (he : LinearMap.mul' k A e = 1) :
    toEnveloping k A e * toEnveloping k A e = toEnveloping k A e := by
  have key : ∀ t : A ⊗[k] A, toEnveloping k A t * toEnveloping k A e =
      toEnveloping k A (e * ((1 : A) ⊗ₜ[k] LinearMap.mul' k A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have h1 : toEnveloping k A (x ⊗ₜ[k] y) =
          ((1 : A) ⊗ₜ[k] MulOpposite.op y) * (x ⊗ₜ[k] (1 : Aᵐᵒᵖ)) := by simp
      rw [h1, mul_assoc, tmul_one_mul_toEnveloping, hc x, one_tmul_op_mul_toEnveloping, mul_assoc]
      simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, TensorProduct.tmul_add, mul_add]
  rw [key, he, ← Algebra.TensorProduct.one_def, mul_one]

/-- An algebra is separable exactly when the multiplication map `A ⊗ A → A` has a section that
is a map of `A`-bimodules. -/
theorem isSeparableAlgebra_iff_exists_section :
    IsSeparableAlgebra k A ↔ ∃ s : A →ₗ[k] A ⊗[k] A,
      (∀ a b : A, s (a * b) = (a ⊗ₜ[k] (1 : A)) * s b) ∧
      (∀ a b : A, s (a * b) = s a * ((1 : A) ⊗ₜ[k] b)) ∧
      LinearMap.mul' k A ∘ₗ s = LinearMap.id := by
  constructor
  · rintro ⟨e, hc, he⟩
    refine ⟨comulOf e, fun a b => ?_, fun a b => ?_, ?_⟩
    · rw [comulOf_apply, comulOf_apply, ← mul_assoc, hc a, mul_assoc]
      simp
    · rw [comulOf_apply, comulOf_apply, mul_assoc]
      simp
    · ext a
      have := sandwich_mul_one_tmul (k := k) (1 : A) a e
      rw [sandwich_one, sandwich_one, he, one_mul] at this
      simpa using this
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s 1, fun w => ?_, ?_⟩
    · rw [← h1, ← h2, mul_one, one_mul]
    · simpa using LinearMap.congr_fun h3 1

/-- An algebra is separable exactly when its enveloping algebra `A ⊗ Aᵐᵒᵖ` has an element `u`
that is killed by all `w ⊗ 1 - 1 ⊗ wᵒᵖ` and is sent to `1` by the multiplication map
`a ⊗ bᵒᵖ ↦ a * b`, the value at `1` of the action `a ⊗ bᵒᵖ ↦ (x ↦ a * x * b)`. -/
theorem isSeparableAlgebra_iff_exists_enveloping :
    IsSeparableAlgebra k A ↔ ∃ u : A ⊗[k] Aᵐᵒᵖ,
      (∀ w : A, (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w) * u = 0) ∧
        AlgHom.mulLeftRight k A u 1 = 1 :=
  exists_central_iff_exists_enveloping

/-- An algebra is separable exactly when it is projective as a module over its enveloping algebra
`A ⊗ Aᵐᵒᵖ`, which acts by `(a ⊗ bᵒᵖ) • x = a * x * b`. -/
theorem isSeparableAlgebra_iff_projective_enveloping [Module (A ⊗[k] Aᵐᵒᵖ) A]
    (h : ∀ a b x : A, (a ⊗ₜ[k] MulOpposite.op b : A ⊗[k] Aᵐᵒᵖ) • x = a * x * b) :
    IsSeparableAlgebra k A ↔ Module.Projective (A ⊗[k] Aᵐᵒᵖ) A :=
  exists_central_iff_projective_of_smul h

/-- Separability is stable under base change: the image of a separability element under
`x ⊗ y ↦ (1 ⊗ x) ⊗ (1 ⊗ y)` is a separability element. -/
theorem isSeparableAlgebra_baseChange (K : Type*) [CommRing K] [Algebra k K]
    (h : IsSeparableAlgebra k A) : IsSeparableAlgebra K (K ⊗[k] A) :=
  h.baseChange K

/-- A separable algebra over a field is finite-dimensional and stays semisimple after every
extension of the ground field. -/
theorem isSeparableAlgebra_finite_and_isSemisimpleRing_baseChange {K B : Type*} [Field K]
    [Ring B] [Algebra K B] (h : IsSeparableAlgebra K B) :
    Module.Finite K B ∧ ∀ (L : Type*) [Field L] [Algebra K L], IsSemisimpleRing (L ⊗[K] B) :=
  ⟨h.finite_of_projective, fun L _ _ => (isSeparableAlgebra_baseChange L h).isSemisimpleRing⟩

/-- A finite product of separable algebras is separable. -/
theorem isSeparableAlgebra_pi {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, Ring (B i)]
    [∀ i, Algebra k (B i)] (h : ∀ i, IsSeparableAlgebra k (B i)) :
    IsSeparableAlgebra k (Π i, B i) :=
  IsSeparableAlgebra.pi h

/-- Over an algebraically closed field, the finite-dimensional separable algebras are exactly
the finite-dimensional semisimple algebras. -/
theorem isSeparableAlgebra_iff_isSemisimpleRing_of_isAlgClosed {K B : Type*} [Field K]
    [IsAlgClosed K] [Ring B] [Algebra K B] [FiniteDimensional K B] :
    IsSeparableAlgebra K B ↔ IsSemisimpleRing B :=
  IsSeparableAlgebra.iff_isSemisimpleRing_of_isAlgClosed

universe u v

/-- Over a field, separable means classically separable: the algebra is finite-dimensional and
stays semisimple after extension of scalars to every field extension. -/
theorem isSeparableAlgebra_iff_finite_and_forall_isSemisimpleRing {F : Type u} {R : Type v}
    [Field F] [Ring R] [Algebra F R] :
    IsSeparableAlgebra F R ↔
      Module.Finite F R ∧
        ∀ (K : Type u) [Field K] [Algebra F K], IsSemisimpleRing (K ⊗[F] R) :=
  IsSeparableAlgebra.iff_finite_and_forall_isSemisimpleRing

/-- Over a perfect field, every finite-dimensional semisimple algebra is separable. -/
theorem isSeparableAlgebra_of_isSemisimpleRing_of_perfectField (F R : Type*) [Field F]
    [PerfectField F] [Ring R] [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] :
    IsSeparableAlgebra F R :=
  IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField F R

/-- Over a perfect field, the separable algebras are exactly the finite-dimensional semisimple
algebras. -/
theorem isSeparableAlgebra_iff_finite_and_isSemisimpleRing_of_perfectField {F R : Type*}
    [Field F] [PerfectField F] [Ring R] [Algebra F R] :
    IsSeparableAlgebra F R ↔ Module.Finite F R ∧ IsSemisimpleRing R :=
  IsSeparableAlgebra.iff_finite_and_isSemisimpleRing_of_perfectField

/-- Over a field of characteristic zero, every finite-dimensional semisimple algebra is
separable. -/
theorem isSeparableAlgebra_of_isSemisimpleRing_of_charZero (F R : Type*) [Field F] [CharZero F]
    [Ring R] [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] :
    IsSeparableAlgebra F R :=
  IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField F R

/-- Over a finite field, every finite-dimensional semisimple algebra is separable. -/
theorem isSeparableAlgebra_of_isSemisimpleRing_of_finite (F R : Type*) [Field F] [Finite F]
    [Ring R] [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] :
    IsSeparableAlgebra F R :=
  IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField F R

/-- The dual numbers over `ℤ` carry a symmetric Frobenius structure, given by the functional
reading off the coefficient of `ε` and the element `1 ⊗ ε + ε ⊗ 1`, but they are not separable:
separability is an additional property of a Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_dualNumber_int_not_isSeparableAlgebra :
    IsSymmetricFrobeniusTriple (DualNumberWitness.coeffEps ℤ) (DualNumberWitness.copairing ℤ) ∧
      ¬ IsSeparableAlgebra ℤ (DualNumber ℤ) :=
  ⟨DualNumberWitness.isSymmetricFrobeniusTriple_coeffEps_copairing,
    DualNumberWitness.not_isSeparableAlgebra_dualNumber⟩

/-- For a commutative algebra essentially of finite type, separability is the same as being
unramified in the sense of Mathlib. -/
theorem isSeparableAlgebra_iff_formallyUnramified {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.EssFiniteType k B] : IsSeparableAlgebra k B ↔ Algebra.FormallyUnramified k B := by
  rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
  refine exists_congr fun t => and_congr (forall_congr' fun s => ?_) ?_
  · rw [sub_mul, sub_eq_zero, mul_comm t, eq_comm]
  · rw [← Algebra.TensorProduct.lmul'_toLinearMap]
    rfl

/-- A finite extension of fields is a separable algebra exactly when it is a separable extension
in the sense of field theory. -/
theorem isSeparableAlgebra_iff_isSeparable_of_field (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] : IsSeparableAlgebra K L ↔ Algebra.IsSeparable K L := by
  rw [isSeparableAlgebra_iff_formallyUnramified]
  exact ⟨fun _ => Algebra.FormallyUnramified.isSeparable K L,
    fun _ => Algebra.FormallyUnramified.of_isSeparable K L⟩

/-- The complex numbers are a separable algebra over the real numbers. -/
theorem isSeparableAlgebra_real_complex : IsSeparableAlgebra ℝ ℂ :=
  (isSeparableAlgebra_iff_isSeparable_of_field ℝ ℂ).2 inferInstance

/-- A Frobenius algebra `(A, ε, e)` whose element `∑ xᵢ yᵢ` is invertible is separable. -/
theorem isSeparableAlgebra_of_isFrobeniusTriple_of_isUnit {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (hu : IsUnit (LinearMap.mul' k A e)) :
    IsSeparableAlgebra k A := by
  obtain ⟨u, hu⟩ := hu
  have hcomm : ∀ w : A, w * (u : A) = (u : A) * w := by
    intro w
    rw [hu, ← sandwich_one]
    exact sandwich_comm h.central 1 w
  refine ⟨e * (((u⁻¹ : Aˣ) : A) ⊗ₜ[k] (1 : A)), fun w => ?_, ?_⟩
  · rw [← mul_assoc, h.central w, mul_assoc, mul_assoc]
    simp
  · have key : ∀ t : A ⊗[k] A, LinearMap.mul' k A (t * (((u⁻¹ : Aˣ) : A) ⊗ₜ[k] (1 : A))) =
        sandwich k ((u⁻¹ : Aˣ) : A) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    have hinv : ∀ w : A, w * ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * w := by
      intro w
      have := hcomm (((u⁻¹ : Aˣ) : A) * w * ((u⁻¹ : Aˣ) : A))
      simp only [mul_assoc, Units.inv_mul, mul_one, Units.mul_inv_cancel_left] at this
      exact this.symm
    have key2 : ∀ t : A ⊗[k] A, sandwich k ((u⁻¹ : Aˣ) : A) t =
        ((u⁻¹ : Aˣ) : A) * LinearMap.mul' k A t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hinv x, mul_assoc]
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    rw [key, key2, ← hu, Units.inv_mul]

/-! ### Fully dualizable algebras -/

/-- A commutative ring is fully dualizable over itself. -/
theorem isFullyDualizable_self (k : Type*) [CommRing k] : IsFullyDualizable k k :=
  QuotientWitness.isFullyDualizable_self k

/-- Matrix algebras over a commutative ring are fully dualizable. -/
theorem isFullyDualizable_matrix (k : Type*) [CommRing k] (n : Type*) [Fintype n]
    [DecidableEq n] : IsFullyDualizable k (Matrix n n k) :=
  MatrixWitness.isFullyDualizable_matrix

/-- `M₂(ℤ)` is a fully dualizable `ℤ`-algebra. -/
theorem isFullyDualizable_matrix_int : IsFullyDualizable ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  MatrixWitness.isFullyDualizable_matrix

/-- The product algebra `k × k` is fully dualizable. -/
theorem isFullyDualizable_prod_self (k : Type*) [CommRing k] : IsFullyDualizable k (k × k) where
  separable := isSeparableAlgebra_prod_self k
  projective := inferInstance
  finite := inferInstance

/-- The complex numbers are a fully dualizable algebra over the real numbers. -/
theorem isFullyDualizable_real_complex : IsFullyDualizable ℝ ℂ where
  separable := isSeparableAlgebra_real_complex
  projective := inferInstance
  finite := inferInstance

/-- The dual numbers over `ℤ` are finitely generated and free, but not fully dualizable: they
are not separable. -/
theorem not_isFullyDualizable_dualNumber_int : ¬ IsFullyDualizable ℤ (DualNumber ℤ) :=
  DualNumberWitness.not_isFullyDualizable_dualNumber

/-- Projective modules need not be free: the first factor of `ℤ × ℤ` is a fully dualizable algebra
over `ℤ × ℤ`, and it is not free as a module, because `(0, 1)` acts on it by zero. -/
theorem isFullyDualizable_fst_and_not_free :
    letI := (RingHom.fst ℤ ℤ).toAlgebra
    IsFullyDualizable (ℤ × ℤ) ℤ ∧ ¬ Module.Free (ℤ × ℤ) ℤ := by
  let _ := (RingHom.fst ℤ ℤ).toAlgebra
  have hsmul (c : ℤ × ℤ) (x : ℤ) : c • x = c.1 * x := rfl
  refine ⟨isFullyDualizable_iff.2 ⟨isSeparableAlgebra_of_surjective_algebraMap Prod.fst_surjective,
    Module.Projective.of_split (M := ℤ × ℤ)
      { toFun := fun x => (x, 0)
        map_add' := fun x y => by simp
        map_smul' := fun c x => by ext <;> simp [hsmul] }
      (Algebra.linearMap (ℤ × ℤ) ℤ) (LinearMap.ext fun x => rfl)⟩, fun h => ?_⟩
  have h1 : ((0, 1) : ℤ × ℤ) = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := ℤ) fun x => by
    rw [hsmul, hsmul, Prod.fst_zero]
  exact one_ne_zero (congrArg Prod.snd h1)

/-- `ZMod 2` is a separable and finitely generated `ℤ`-algebra, but not fully dualizable: it is
not a projective `ℤ`-module. -/
theorem not_isFullyDualizable_int_zmod_two : ¬ IsFullyDualizable ℤ (ZMod 2) :=
  QuotientWitness.not_isFullyDualizable_int_zmod (by norm_num)

/-- The polynomial ring `ℚ[X]` is a free `ℚ`-module, but not fully dualizable. -/
theorem not_isFullyDualizable_polynomial : ¬ IsFullyDualizable ℚ (Polynomial ℚ) :=
  fun h => not_isSeparableAlgebra_polynomial h.separable

/-- Finite generation is automatic: an algebra is fully dualizable exactly when it is separable
and projective as a module. -/
theorem isFullyDualizable_iff_separable_projective :
    IsFullyDualizable k A ↔ IsSeparableAlgebra k A ∧ Module.Projective k A :=
  isFullyDualizable_iff

/-- Over a field, fully dualizable algebras are the separable algebras. -/
theorem isFullyDualizable_iff_of_field {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    IsFullyDualizable K B ↔ IsSeparableAlgebra K B :=
  ⟨fun h => h.separable, fun h => isFullyDualizable_iff.2 ⟨h, inferInstance⟩⟩

/-- Over an algebraically closed field, the fully dualizable algebras are exactly the
finite-dimensional semisimple algebras. -/
theorem isFullyDualizable_iff_isSemisimpleRing_of_isAlgClosed {K B : Type*} [Field K]
    [IsAlgClosed K] [Ring B] [Algebra K B] :
    IsFullyDualizable K B ↔ Module.Finite K B ∧ IsSemisimpleRing B := by
  constructor
  · intro h
    exact ⟨h.finite, h.separable.isSemisimpleRing⟩
  · rintro ⟨hf, hs⟩
    exact isFullyDualizable_iff.2
      ⟨IsSeparableAlgebra.of_isSemisimpleRing_of_isAlgClosed K B, inferInstance⟩

/-- The algebra of a Frobenius triple is fully dualizable as soon as it is separable. -/
theorem isFullyDualizable_of_isFrobeniusTriple {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (hs : IsSeparableAlgebra k A) : IsFullyDualizable k A :=
  ⟨hs, h.snakeRelations.projective, h.snakeRelations.finite⟩

/-- A fully dualizable algebra with a functional `ε` whose form `b(x, y) = ε (x * y)` identifies
`A` with its dual carries exactly one Frobenius triple with that functional. -/
theorem existsUnique_isFrobeniusTriple_of_isFullyDualizable (h : IsFullyDualizable k A)
    (ε : A →ₗ[k] k) (hb : Function.Bijective ((LinearMap.mul k A).compr₂ ε)) :
    ∃! e : A ⊗[k] A, IsFrobeniusTriple ε e := by
  have := h.finite
  have := h.projective
  obtain ⟨e, he⟩ := exists_snakeRelations hb
  exact ⟨e, isFrobeniusTriple_of_snakeRelations he,
    fun e' he' => he'.unique (isFrobeniusTriple_of_snakeRelations he)⟩

/-- The `ℤ`-algebra `ℤ` is fully dualizable, the functional `ε = 2` on it is symmetric and its
form `b(x, y) = 2 * x * y` has trivial kernel on both sides, but no element `e` makes
`(ℤ, e, ε)` a symmetric Frobenius algebra: in the comparison of separable symmetric Frobenius
algebras with fully dualizable algebras, non-degeneracy of the trace has to mean that
`x ↦ b(x, ·)` is a bijection onto the dual. -/
theorem not_exists_isSymmetricFrobeniusTriple_two :
    IsFullyDualizable ℤ ℤ ∧
      (∀ x y : ℤ, ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (x * y) =
        ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (y * x)) ∧
      (∀ x : ℤ, (∀ y : ℤ, ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (x * y) = 0) → x = 0) ∧
      (∀ y : ℤ, (∀ x : ℤ, ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (x * y) = 0) → y = 0) ∧
      ¬ ∃ e : ℤ ⊗[ℤ] ℤ, IsSymmetricFrobeniusTriple ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) e := by
  refine ⟨isFullyDualizable_self ℤ, fun x y => by rw [mul_comm], fun x hx => ?_, fun y hy => ?_,
    ?_⟩
  · have := hx 1
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one] at this
    omega
  · have := hy 1
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, one_mul] at this
    omega
  · rintro ⟨e, he⟩
    obtain ⟨x, hx⟩ := he.frobenius.snakeRelations.bijective.2 LinearMap.id
    have := LinearMap.congr_fun hx 1
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_one, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul] at this
    omega

/-! ### The two forms of the definitions -/

/-- Separable algebras are the algebras with a separability idempotent. -/
theorem isSeparableAlgebra_iff_hasSeparabilityIdempotent {k A : Type*} [CommRing k] [Ring A]
    [Algebra k A] : IsSeparableAlgebra k A ↔ Algebra.HasSeparabilityIdempotent k A :=
  Iff.rfl

/-- A `k`-algebra `A` is separable exactly when it is separable as an algebra object of the
monoidal category of `k`-modules: the multiplication `A ⊗ A ⟶ A` has a section there that
commutes with the left and the right action of `A`. -/
theorem isSeparableAlgebra_iff_isSeparableAlgebra_moduleCat {k A : Type u} [CommRing k] [Ring A]
    [Algebra k A] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    IsSeparableAlgebra k A ↔ TensorCat.IsSeparableAlgebra (ModuleCat.of k A) :=
  TensorCat.isSeparableAlgebra_moduleCat_iff.symm

/-- Over a field the separable algebras are those of `Algebra.IsSeparableAlgebra`, the
finite-dimensional semisimple algebras with an étale centre. -/
theorem isSeparableAlgebra_iff_algebra_isSeparableAlgebra {K B : Type*} [Field K] [Ring B]
    [Algebra K B] : IsSeparableAlgebra K B ↔ Algebra.IsSeparableAlgebra K B :=
  ComplementaryLemmas.SeparableAlgebra.isSeparableAlgebra_iff_etale_center

/-- Fully dualizable algebras here and among the Frobenius algebras are the same algebras. -/
theorem isFullyDualizable_iff_algebra_isFullyDualizable {k A : Type*} [CommRing k] [Ring A]
    [Algebra k A] : IsFullyDualizable k A ↔ Algebra.IsFullyDualizable k A :=
  ⟨fun h => ⟨h.separable, h.projective, h.finite⟩,
    fun h => ⟨h.hasSeparabilityIdempotent, h.projective, h.finite⟩⟩

end SeparableSanity

end Frobenius
