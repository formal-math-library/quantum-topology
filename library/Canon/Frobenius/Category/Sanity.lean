/-
Tests for the category of commutative Frobenius algebras.
-/
import Canon.Frobenius.Category
import Canon.Frobenius.Hom
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.IsStructure
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.CategoryTheory.Groupoid
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the category of commutative Frobenius algebras

Objects.  Examples: the group algebra of a finite commutative group with the coefficient of the
identity, the dual numbers, the ground ring, the functions on a finite set with arbitrary
invertible weights, the centre of a matrix algebra with the trace, the first factor of a product
of two rings (whose module is not free), tensor products.
Non-examples: a polynomial ring, and the algebra `K[x, y] / (x, y)²`, which is commutative and
finite-dimensional.  Properties: the product is commutative and the coproduct cocommutative, the
Frobenius law, the product is a homomorphism of algebras with `Δ (μ x) = x * Δ 1`, the pairing
`(a, b) ↦ ε (a * b)` is non-degenerate and symmetric, the underlying module is finitely generated
and projective.

Morphisms.  A morphism is a linear map preserving product, unit, coproduct and counit, and every
such map is one (`FrobeniusAlgebra.IsHom`); composition is composition of maps; every morphism is
an isomorphism; an algebra isomorphism that preserves the counit is a morphism.  Examples: the
swap of the two factors of `ℚ × ℚ` with equal weights.  Non-examples: the swap for unequal
weights; there is no morphism at all from the ground field to a two-dimensional algebra, although
there is an injective homomorphism of algebras that preserves the pairings.
-/

namespace CommFrobAlgCat

namespace Sanity

open CategoryTheory

open scoped TensorProduct

universe u v w

/-! ### Examples of objects -/

/-- The group algebra of a finite commutative group is a commutative Frobenius algebra, the
counit being the coefficient of the identity and the coproduct `a ↦ ∑ g, (a * g) ⊗ g⁻¹`. -/
theorem exists_groupAlgebra (R : Type u) (G : Type w) [CommRing R] [CommGroup G] [Fintype G]
    [DecidableEq G] :
    ∃ (A : CommFrobAlgCat.{u, max u w} R) (e : A ≃ₐ[R] MonoidAlgebra R G),
      (∀ a : A, (Coalgebra.counit a : R) = (e a).coeff 1) ∧
      ∀ a : A, TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul a) =
        ∑ g : G, (e a * MonoidAlgebra.single g (1 : R)) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R) := by
  let _ := Frobenius.groupCoalgebra R G
  have : FrobeniusAlgebra R (MonoidAlgebra R G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine ⟨CommFrobAlgCat.of R (MonoidAlgebra R G), AlgEquiv.refl, fun a => rfl, fun a => ?_⟩
  have hid : (AlgEquiv.refl : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G).toLinearMap =
      LinearMap.id := rfl
  rw [hid, TensorProduct.map_id, LinearMap.id_apply]
  exact Frobenius.copairingComul_apply _ _ _ a

/-- The dual numbers `R[ε]` are a commutative Frobenius algebra: the counit is the coefficient of
`ε`, and the coproduct sends `1` to `1 ⊗ ε + ε ⊗ 1`. -/
theorem exists_dualNumber (R : Type u) [CommRing R] :
    ∃ (A : CommFrobAlgCat.{u, u} R) (e : A ≃ₐ[R] DualNumber R),
      (∀ a : A, (Coalgebra.counit a : R) = (e a).snd) ∧
      TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (1 : A)) =
        (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] 1 := by
  let _ := Frobenius.dualNumberCoalgebra R
  have : FrobeniusAlgebra R (DualNumber R) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine ⟨CommFrobAlgCat.of R (DualNumber R), AlgEquiv.refl, fun a => rfl, ?_⟩
  have hid : (AlgEquiv.refl : DualNumber R ≃ₐ[R] DualNumber R).toLinearMap = LinearMap.id := rfl
  rw [hid, TensorProduct.map_id, LinearMap.id_apply]
  refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
  simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]

/-- The ground ring, with the identity as counit, is a commutative Frobenius algebra. -/
theorem exists_self (R : Type u) [CommRing R] :
    ∃ (A : CommFrobAlgCat.{u, u} R) (e : A ≃ₐ[R] R), ∀ a : A, (Coalgebra.counit a : R) = e a := by
  have : FrobeniusAlgebra R R := FrobeniusAlgebra.self R
  exact ⟨CommFrobAlgCat.of R R, AlgEquiv.refl, fun a => rfl⟩

/-- The functions on a finite set, with pointwise operations, are a commutative Frobenius
algebra for every family of invertible weights: the counit is the weighted sum of the values. -/
theorem exists_diagonal (R : Type u) (ι : Type w) [CommRing R] [Fintype ι] [DecidableEq ι]
    (c : ι → Rˣ) :
    ∃ (A : CommFrobAlgCat.{u, max u w} R) (e : A ≃ₐ[R] (ι → R)),
      ∀ a : A, (Coalgebra.counit a : R) = ∑ i, (c i : R) * e a i := by
  let _ := Frobenius.Diagonal.coalgebra c
  have : FrobeniusAlgebra R (ι → R) := Frobenius.Diagonal.frobeniusAlgebra c
  exact ⟨CommFrobAlgCat.of R (ι → R), AlgEquiv.refl, fun a => Frobenius.Diagonal.counit_apply c a⟩

/-- The first factor of a product `S × T` of two commutative rings, as an algebra over `S × T`
through the projection, is a commutative Frobenius algebra with counit `s ↦ (s, 0)`. -/
theorem exists_fst (S T : Type u) [CommRing S] [CommRing T] :
    ∃ (A : CommFrobAlgCat.{u, u} (S × T)) (e : A ≃+* S),
      (∀ r : S × T, e (algebraMap (S × T) A r) = r.1) ∧
      ∀ a : A, (Coalgebra.counit a : S × T) = (e a, 0) := by
  let _ : Algebra (S × T) S := (RingHom.fst S T).toAlgebra
  let ε : S →ₗ[S × T] S × T :=
    { toFun := fun s => (s, 0)
      map_add' := fun s t => by simp
      map_smul' := fun r s => Prod.ext rfl (mul_zero r.2).symm }
  have h (a : S) : ∑ _i ∈ {()}, ε (a * 1) • (1 : S) = a := by
    rw [Finset.sum_singleton, mul_one]
    exact mul_one a
  have h' (a : S) : ∑ _i ∈ {()}, ε (1 * a) • (1 : S) = a := by
    rw [Finset.sum_singleton, one_mul]
    exact mul_one a
  let _ : Coalgebra (S × T) S := Frobenius.coalgebraOfCopairing ε _ _ _ h h'
  have : FrobeniusAlgebra (S × T) S := FrobeniusAlgebra.of_copairing ε _ _ _ h h'
  exact ⟨CommFrobAlgCat.of (S × T) S, RingEquiv.refl S, fun r => rfl, fun a => rfl⟩

/-- The module underlying a commutative Frobenius algebra need not be free: the first factor of
`ℚ × ℚ` is not zero, and `(0, 1)` kills it. -/
theorem exists_not_free : ∃ A : CommFrobAlgCat.{0, 0} (ℚ × ℚ), ¬ Module.Free (ℚ × ℚ) A := by
  obtain ⟨A, e, he, -⟩ := exists_fst ℚ ℚ
  refine ⟨A, fun _ => ?_⟩
  have : Nontrivial A := e.toEquiv.nontrivial
  have h : algebraMap (ℚ × ℚ) A (0, 1) = algebraMap (ℚ × ℚ) A 0 :=
    e.injective (by rw [he, he]; rfl)
  exact one_ne_zero (congrArg Prod.snd (FaithfulSMul.algebraMap_injective (ℚ × ℚ) A h))

/-- The tensor product of two commutative Frobenius algebras is a commutative Frobenius algebra,
with counit `a ⊗ b ↦ ε a * ε b`. -/
theorem exists_tensorProduct {R : Type u} [CommRing R] (A B : CommFrobAlgCat.{u, v} R) :
    ∃ (C : CommFrobAlgCat.{u, v} R) (e : C ≃ₐ[R] A ⊗[R] B), ∀ (a : A) (b : B),
      (Coalgebra.counit (e.symm (a ⊗ₜ[R] b)) : R) = Coalgebra.counit a * Coalgebra.counit b := by
  have : FrobeniusAlgebra R (A ⊗[R] B) := FrobeniusAlgebra.tensorProduct
  refine ⟨CommFrobAlgCat.of R (A ⊗[R] B), AlgEquiv.refl, fun a b => ?_⟩
  exact (TensorProduct.counit_tmul (R := R) a b).trans (by rw [smul_eq_mul, mul_comm])

/-- Over a field, a finite-dimensional commutative algebra with a linear form `ε` such that
`(a, b) ↦ ε (a * b)` is non-degenerate is a commutative Frobenius algebra with counit `ε`. -/
theorem exists_of_form (K : Type u) (B : Type v) [Field K] [CommRing B] [Algebra K B]
    [FiniteDimensional K B] (ε : B →ₗ[K] K) (hε : ∀ a : B, (∀ b : B, ε (a * b) = 0) → a = 0) :
    ∃ (A : CommFrobAlgCat.{u, v} K) (e : A ≃ₐ[K] B),
      ∀ a : A, (Coalgebra.counit a : K) = ε (e a) := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_form ε
    fun a h => hε a fun b => by rw [mul_comm]; exact h b
  exact ⟨@CommFrobAlgCat.mk K _ B _ _ c hF, AlgEquiv.refl, fun a => LinearMap.congr_fun hc a⟩

/-- The centre of the algebra of `n × n` matrices over a field in which `n` is not zero, with
the trace of matrices as counit, is a commutative Frobenius algebra. -/
theorem exists_center_matrix (K : Type u) (n : Type w) [Field K] [Fintype n] [DecidableEq n]
    (hn : (Fintype.card n : K) ≠ 0) :
    ∃ (A : CommFrobAlgCat.{u, max u w} K) (e : A ≃ₐ[K] Subalgebra.center K (Matrix n n K)),
      ∀ a : A, (Coalgebra.counit a : K) = Matrix.trace (e a : Matrix n n K) := by
  refine exists_of_form K (Subalgebra.center K (Matrix n n K))
    (Matrix.traceLinearMap n K K ∘ₗ (Subalgebra.center K (Matrix n n K)).val.toLinearMap)
    fun a h => ?_
  have ha : (a : Matrix n n K) ∈ Set.center (Matrix n n K) := a.2
  rw [Matrix.center_eq_range] at ha
  obtain ⟨r, hr⟩ := ha
  have h1 := h 1
  rw [mul_one] at h1
  change Matrix.trace (a : Matrix n n K) = 0 at h1
  rw [← hr] at h1
  have hr0 : r = 0 := by
    simpa [Matrix.trace, Matrix.scalar_apply, Finset.card_univ, hn] using h1
  apply Subtype.ext
  rw [← hr, hr0]
  simp

/-! ### Non-examples of objects -/

/-- No commutative Frobenius algebra over a field has a polynomial ring as its algebra. -/
theorem not_exists_polynomial (K : Type u) [Field K] :
    ¬ ∃ A : CommFrobAlgCat.{u, u} K, Nonempty (A ≃ₐ[K] Polynomial K) := by
  rintro ⟨A, ⟨e⟩⟩
  have := FrobeniusAlgebra.moduleFinite K A
  exact Polynomial.not_finite (Module.Finite.equiv e.toLinearEquiv)

/-- The commutative algebra `R[x, y] / (x, y)²`, that is `R ⊕ R x ⊕ R y` with
`x * x = x * y = y * y = 0`, is the algebra of no commutative Frobenius algebra, whatever the
coproduct and the counit: its two-dimensional ideal `(x, y)` is killed by itself. -/
theorem not_exists_trivSqZeroExt (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ A : CommFrobAlgCat.{u, u} R, Nonempty (A ≃ₐ[R] TrivSqZeroExt R (R × R)) := by
  rintro ⟨A, ⟨e⟩⟩
  have key : ∀ (m : R × R) (b : A),
      e.symm (TrivSqZeroExt.inr m) * b = (e b).fst • e.symm (TrivSqZeroExt.inr m) := by
    intro m b
    apply e.injective
    rw [map_mul, map_smul, e.apply_symm_apply]
    ext <;> simp [mul_comm]
  have zero : ∀ m : R × R,
      (Coalgebra.counit (e.symm (TrivSqZeroExt.inr m)) : R) = 0 → m = 0 := by
    intro m hm
    have h0 : e.symm (TrivSqZeroExt.inr m) = 0 :=
      FrobeniusAlgebra.eq_of_counit_mul_left (R := R) fun b => by
        rw [key, map_smul, hm, smul_zero, zero_mul, map_zero]
    have h1 : (TrivSqZeroExt.inr m : TrivSqZeroExt R (R × R)) = TrivSqZeroExt.inr 0 := by
      simpa using congrArg e h0
    exact TrivSqZeroExt.inr_injective h1
  let l : R × R →ₗ[R] R :=
    Coalgebra.counit ∘ₗ e.symm.toLinearMap ∘ₗ (TrivSqZeroExt.inrHom R (R × R))
  have hl : ∀ m : R × R, l m = Coalgebra.counit (e.symm (TrivSqZeroExt.inr m)) := fun m => rfl
  have hlin : ∀ r t : R, l (r, t) = r * l (1, 0) + t * l (0, 1) := fun r t => by
    have : ((r, t) : R × R) = r • ((1, 0) : R × R) + t • ((0, 1) : R × R) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0 := zero (l (0, 1), -l (1, 0)) (by rw [← hl, hlin]; ring)
  have h1 : l (1, 0) = 0 := by simpa using congrArg Prod.snd h0
  have h2 := zero (1, 0) (by rw [← hl, h1])
  exact one_ne_zero (congrArg Prod.fst h2)

/-! ### Properties of objects -/

section Objects

variable {R : Type u} [CommRing R] (A : CommFrobAlgCat.{u, v} R)

/-- The product of a commutative Frobenius algebra is unchanged by the flip `a ⊗ b ↦ b ⊗ a`. -/
theorem mul_comp_comm :
    LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap = LinearMap.mul' R A := by
  ext a b
  simp [mul_comm]

/-- The coproduct of a commutative Frobenius algebra is unchanged by the flip. -/
theorem comm_comp_comul :
    (TensorProduct.comm R A A).toLinearMap ∘ₗ Coalgebra.comul =
      (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) :=
  have := FrobeniusAlgebra.isCocomm (R := R) (A := A)
  Coalgebra.comm_comp_comul R A

/-- The Frobenius law `Δ ∘ μ = (μ ⊗ id) ∘ (id ⊗ Δ) = (id ⊗ μ) ∘ (Δ ⊗ id)` holds in every
object. -/
theorem frobenius_law :
    Coalgebra.comul ∘ₗ LinearMap.mul' R A =
        (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          (Coalgebra.comul : A →ₗ[R] A ⊗[R] A).lTensor A ∧
      Coalgebra.comul ∘ₗ LinearMap.mul' R A =
        (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (Coalgebra.comul : A →ₗ[R] A ⊗[R] A).rTensor A :=
  ⟨FrobeniusAlgebra.comul_comp_mul_eq_rTensor, FrobeniusAlgebra.comul_comp_mul_eq_lTensor⟩

/-- On elements: `Δ (a * b) = (a ⊗ 1) * Δ b = Δ a * (1 ⊗ b)`. -/
theorem comul_mul (a b : A) :
    (Coalgebra.comul (a * b) : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * Coalgebra.comul b ∧
      (Coalgebra.comul (a * b) : A ⊗[R] A) = Coalgebra.comul a * ((1 : A) ⊗ₜ[R] b) :=
  ⟨FrobeniusAlgebra.comul_mul_eq_tmul_one_mul a b, FrobeniusAlgebra.comul_mul_eq_mul_one_tmul a b⟩

/-- The product of a commutative Frobenius algebra is a homomorphism of algebras
`μ : A ⊗ A → A`, as it is for commutative algebras only, and `Δ ∘ μ` is the multiplication by
`Δ 1` in `A ⊗ A`: `Δ (μ x) = x * Δ 1`. -/
theorem comul_lmul' (x : A ⊗[R] A) :
    (Coalgebra.comul (Algebra.TensorProduct.lmul' R x) : A ⊗[R] A) =
      x * Coalgebra.comul (1 : A) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 := (comul_mul A a b).1
    have h2 := (comul_mul A 1 b).2
    rw [one_mul] at h2
    have h3 : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Algebra.TensorProduct.lmul'_apply_tmul, h1, h2, h3]
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]

/-- The pairing `(a, b) ↦ ε (a * b)` of an object is non-degenerate. -/
theorem pairing_nondegenerate (a : A) (h : ∀ b : A, (Coalgebra.counit (a * b) : R) = 0) :
    a = 0 :=
  FrobeniusAlgebra.eq_of_counit_mul_left (R := R) fun b => by rw [h b, zero_mul, map_zero]

/-- The underlying module of an object is finitely generated and projective. -/
theorem finite_projective : Module.Finite R A ∧ Module.Projective R A :=
  ⟨FrobeniusAlgebra.moduleFinite R A, FrobeniusAlgebra.moduleProjective R A⟩

/-- Every object is a symmetric Frobenius algebra. -/
theorem isSymmetric : FrobeniusAlgebra.IsSymmetric R A :=
  FrobeniusAlgebra.isSymmetric_of_comm

end Objects

/-- The pairing of a commutative Frobenius algebra over `ℚ` is non-degenerate. -/
theorem pairing_nondegenerate_rat :
    ∀ (A : CommFrobAlgCat.{0, 0} ℚ) (a : A),
      (∀ b : A, (Coalgebra.counit (a * b) : ℚ) = 0) → a = 0 :=
  fun A a h => pairing_nondegenerate A a h

/-! ### Morphisms -/

section Morphisms

variable {R : Type u} [CommRing R] {A B C : CommFrobAlgCat.{u, v} R}

/-- The morphisms from `A` to `B` are the maps `A →ₐc[R] B`. -/
theorem hom_eq (A B : CommFrobAlgCat.{u, v} R) : (A ⟶ B) = (A →ₐc[R] B) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply (A : CommFrobAlgCat.{u, v} R) (a : A) : (𝟙 A : A ⟶ A) a = a :=
  rfl

/-- The composite `f ≫ g` is the map `g` after `f`. -/
theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (a : A) : (f ≫ g) a = g (f a) :=
  rfl

/-- A morphism is a linear map `ψ` that satisfies (3.35): `ψ ∘ μ = μ' ∘ (ψ ⊗ ψ)`, `ψ ∘ η = η'`,
`Δ' ∘ ψ = (ψ ⊗ ψ) ∘ Δ` and `ε' ∘ ψ = ε`. -/
theorem hom_laws (f : A ⟶ B) :
    ∃ ψ : A →ₗ[R] B, (∀ a : A, ψ a = f a) ∧
      ψ ∘ₗ LinearMap.mul' R A = LinearMap.mul' R B ∘ₗ TensorProduct.map ψ ψ ∧
      ψ ∘ₗ Algebra.linearMap R A = Algebra.linearMap R B ∧
      Coalgebra.comul ∘ₗ ψ = TensorProduct.map ψ ψ ∘ₗ Coalgebra.comul ∧
      Coalgebra.counit ∘ₗ ψ = Coalgebra.counit := by
  let g : A →ₐc[R] B := f
  refine ⟨g.toCoalgHom.toLinearMap, fun a => rfl, ?_, ?_, g.toCoalgHom.map_comp_comul.symm,
    g.toCoalgHom.counit_comp⟩
  · ext a b
    exact map_mul g a b
  · refine LinearMap.ext fun r => ?_
    exact AlgHomClass.commutes g r

/-- Conversely every linear map that satisfies (3.35) is a morphism. -/
theorem exists_hom_of_linearMap (ψ : A →ₗ[R] B)
    (h₁ : ψ ∘ₗ LinearMap.mul' R A = LinearMap.mul' R B ∘ₗ TensorProduct.map ψ ψ)
    (h₂ : ψ ∘ₗ Algebra.linearMap R A = Algebra.linearMap R B)
    (h₃ : Coalgebra.comul ∘ₗ ψ = TensorProduct.map ψ ψ ∘ₗ Coalgebra.comul)
    (h₄ : Coalgebra.counit ∘ₗ ψ = Coalgebra.counit) : ∃ f : A ⟶ B, ∀ a : A, f a = ψ a := by
  let g : A →ₐc[R] B :=
    { toLinearMap := ψ
      counit_comp := h₄
      map_comp_comul := h₃.symm
      map_one' := by simpa using LinearMap.congr_fun h₂ 1
      map_mul' := fun a b => by simpa using LinearMap.congr_fun h₁ (a ⊗ₜ[R] b) }
  exact ⟨g, fun a => rfl⟩

/-- The morphisms are the linear maps that are homomorphisms of Frobenius algebras for the
four structure maps of the two objects (`FrobeniusAlgebra.IsHom`). -/
theorem isHom_iff_exists_hom (ψ : A →ₗ[R] B) :
    FrobeniusAlgebra.IsHom (LinearMap.mul' R A) (Algebra.linearMap R A) Coalgebra.comul
        Coalgebra.counit (LinearMap.mul' R B) (Algebra.linearMap R B) Coalgebra.comul
        Coalgebra.counit ψ ↔
      ∃ f : A ⟶ B, ∀ a : A, f a = ψ a := by
  constructor
  · rintro ⟨-, -, h₁, h₂, h₃, h₄⟩
    exact exists_hom_of_linearMap ψ h₁ h₂ h₃ h₄
  · rintro ⟨f, hf⟩
    obtain ⟨χ, hχ, h₁, h₂, h₃, h₄⟩ := hom_laws f
    have : χ = ψ := LinearMap.ext fun a => (hχ a).trans (hf a)
    subst this
    exact ⟨FrobeniusAlgebra.isStructure R A, FrobeniusAlgebra.isStructure R B, h₁, h₂, h₃, h₄⟩

/-- Every morphism is a bijection. -/
theorem hom_bijective (f : A ⟶ B) : Function.Bijective f :=
  FrobeniusAlgebra.bialgHom_bijective (R := R) (A := A) (B := B) f

/-- Every morphism is an isomorphism. -/
theorem isIso (f : A ⟶ B) : IsIso f := by
  obtain ⟨g, hg₁, hg₂⟩ := FrobeniusAlgebra.exists_bialgHom_inverse (R := R) (A := A) (B := B) f
  exact ⟨g, hg₁, hg₂⟩

/-- The category of commutative Frobenius algebras is a groupoid. -/
theorem isGroupoid : IsGroupoid (CommFrobAlgCat.{u, v} R) :=
  ⟨fun f => isIso f⟩

/-- An isomorphism of algebras that preserves the counit is a morphism: the coproduct is then
preserved as well. -/
theorem exists_hom_of_algEquiv (e : A ≃ₐ[R] B)
    (h : ∀ a : A, (Coalgebra.counit (e a) : R) = Coalgebra.counit a) :
    ∃ f : A ⟶ B, ∀ a : A, f a = e a :=
  FrobeniusAlgebra.exists_bialgHom_of_algEquiv e h

/-- The only endomorphism of an object whose algebra is the ground ring is the identity. -/
theorem eq_id_of_algEquiv_self (A : CommFrobAlgCat.{u, u} R) (e : A ≃ₐ[R] R) (f : A ⟶ A) :
    f = 𝟙 A := by
  have h : ∀ a : A, a = e a • (1 : A) := fun a => by
    apply e.injective
    rw [map_smul, map_one, smul_eq_mul, mul_one]
  let g : A →ₐc[R] A := f
  refine BialgHom.ext fun a => ?_
  change g a = a
  rw [h a, map_smul, map_one]

end Morphisms

/-- Every morphism between commutative Frobenius algebras over `ℚ` is an isomorphism. -/
theorem isIso_rat : ∀ (A B : CommFrobAlgCat.{0, 0} ℚ) (f : A ⟶ B), IsIso f :=
  fun _ _ f => isIso f

/-! ### Examples and non-examples of morphisms -/

/-- On the functions on two points with two equal weights, exchanging the two points is a
morphism. -/
theorem exists_swap (A : CommFrobAlgCat.{0, 0} ℚ) (e : A ≃ₐ[ℚ] (Fin 2 → ℚ)) (c : ℚ)
    (h : ∀ a : A, (Coalgebra.counit a : ℚ) = c * e a 0 + c * e a 1) :
    ∃ f : A ⟶ A, ∀ (a : A) (i : Fin 2), e (f a) i = e a (Equiv.swap 0 1 i) := by
  let σ : (Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ) :=
    AlgEquiv.piCongrLeft ℚ (fun _ : Fin 2 => ℚ) (Equiv.swap (0 : Fin 2) 1)
  have hσ : ∀ (x : Fin 2 → ℚ) (i : Fin 2), σ x i = x (Equiv.swap 0 1 i) := fun x i => by
    fin_cases i <;> rfl
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv (R := ℚ)
    ((e.trans σ).trans e.symm) fun a => by
      rw [h, h]
      simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, hσ]
      simp [add_comm]
  refine ⟨f, fun a i => ?_⟩
  change e ((f : A →ₐc[ℚ] A) a) i = _
  rw [hf]
  simp [hσ]

/-- With the weights `1` and `2`, exchanging the two points preserves the product and the unit,
and is no morphism. -/
theorem not_exists_swap (A : CommFrobAlgCat.{0, 0} ℚ) (e : A ≃ₐ[ℚ] (Fin 2 → ℚ))
    (h : ∀ a : A, (Coalgebra.counit a : ℚ) = e a 0 + 2 * e a 1) :
    ¬ ∃ f : A ⟶ A, ∀ (a : A) (i : Fin 2), e (f a) i = e a (Equiv.swap 0 1 i) := by
  rintro ⟨f, hf⟩
  let g : A →ₐc[ℚ] A := f
  have h1 : (Coalgebra.counit (g (e.symm ![1, 0])) : ℚ) = Coalgebra.counit (e.symm ![1, 0]) :=
    LinearMap.congr_fun g.toCoalgHom.counit_comp _
  rw [h, h] at h1
  have h2 := hf (e.symm ![1, 0])
  change ∀ i, e (g (e.symm ![1, 0])) i = _ at h2
  rw [h2 0, h2 1] at h1
  simp at h1

/-- There is no morphism from an object whose algebra is `ℚ` to an object whose algebra is
`ℚ × ℚ`, although there is a homomorphism of algebras. -/
theorem isEmpty_hom (A B : CommFrobAlgCat.{0, 0} ℚ) (eA : A ≃ₐ[ℚ] ℚ)
    (eB : B ≃ₐ[ℚ] (Fin 2 → ℚ)) : IsEmpty (A ⟶ B) := by
  refine ⟨fun f => ?_⟩
  let g : A →ₐc[ℚ] B := f
  have hsurj : Function.Surjective g := (hom_bijective f).2
  have hA : ∀ a : A, a = eA a • (1 : A) := fun a => by
    apply eA.injective
    rw [map_smul, map_one, smul_eq_mul, mul_one]
  obtain ⟨a, ha⟩ := hsurj (eB.symm ![1, 0])
  rw [hA a, map_smul, map_one] at ha
  have h0 : eA a = 1 := by simpa using congrArg (fun b => eB b (0 : Fin 2)) ha
  have h1 : eA a = 0 := by simpa using congrArg (fun b => eB b (1 : Fin 2)) ha
  exact one_ne_zero (h0.symm.trans h1)

/-- A homomorphism of algebras that preserves the pairings `(a, b) ↦ ε (a * b)` need not be a
morphism: the diagonal map from `ℚ` to the functions on two points, both with weight `1 / 2`,
preserves the pairing and is injective and not surjective, and there is no morphism at all
between these two objects. -/
theorem exists_algHom_not_hom :
    ∃ (A B : CommFrobAlgCat.{0, 0} ℚ) (φ : A →ₐ[ℚ] B),
      (∀ a b : A, (Coalgebra.counit (φ a * φ b) : ℚ) = Coalgebra.counit (a * b)) ∧
        Function.Injective φ ∧ ¬ Function.Surjective φ ∧ IsEmpty (A ⟶ B) := by
  have hA : FrobeniusAlgebra ℚ ℚ := FrobeniusAlgebra.self ℚ
  let c : Coalgebra ℚ (Fin 2 → ℚ) :=
    Frobenius.Diagonal.coalgebra fun _ => Units.mk0 (2⁻¹ : ℚ) (by norm_num)
  have hB : FrobeniusAlgebra ℚ (Fin 2 → ℚ) := Frobenius.Diagonal.frobeniusAlgebra _
  refine ⟨CommFrobAlgCat.of ℚ ℚ, CommFrobAlgCat.of ℚ (Fin 2 → ℚ), Algebra.ofId ℚ (Fin 2 → ℚ),
    fun a b => ?_, fun a b h => ?_, fun h => ?_,
    isEmpty_hom _ _ AlgEquiv.refl AlgEquiv.refl⟩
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

end Sanity

end CommFrobAlgCat
