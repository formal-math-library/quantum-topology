/-
Commutative Frobenius algebras given by four linear maps.
-/
import Canon.Frobenius.Category
import Canon.Lemmas.Frobenius.IsStructure
import Mathlib.CategoryTheory.EqToHom

/-!
# The category of commutative Frobenius algebras in terms of linear maps

Carqueville–Runkel (Definition 3.7) describe a commutative Frobenius algebra over `k` as a vector
space `A` with linear maps `μ : A ⊗ A → A`, `η : k → A`, `Δ : A → A ⊗ A` and `ε : A → k`, subject to
the laws of an algebra, of a coalgebra and the Frobenius law, and the morphisms as the linear maps
that preserve the four maps.  The category `CommFrobAlgCat` is built on rings instead.

## Main definitions and results

* `Checks.LinearFrobenius R`: the commutative Frobenius algebras given by four linear maps, with
  their category structure.
* `Checks.LinearFrobenius.functor`: the structure maps of an object of `CommFrobAlgCat R`.
* `Checks.LinearFrobenius.isEquivalence_functor`: this is an equivalence of categories.
-/

open CategoryTheory TensorProduct

universe u v

namespace Checks

/-- A commutative Frobenius algebra over `R` given by linear maps: a module `A` with a product
`μ : A ⊗ A → A`, a unit `η : R → A`, a coproduct `Δ : A → A ⊗ A` and a counit `ε : A → R` that
satisfy the laws of a Frobenius algebra, the product being unchanged by the flip of `A ⊗ A`. -/
structure LinearFrobenius (R : Type u) [CommRing R] where
  /-- The underlying type. -/
  carrier : Type v
  /-- The addition. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The multiplication by scalars. -/
  [module : Module R carrier]
  /-- The product. -/
  mul : carrier ⊗[R] carrier →ₗ[R] carrier
  /-- The unit. -/
  unit : R →ₗ[R] carrier
  /-- The coproduct. -/
  comul : carrier →ₗ[R] carrier ⊗[R] carrier
  /-- The counit. -/
  counit : carrier →ₗ[R] R
  /-- The laws of a Frobenius algebra. -/
  isStructure : FrobeniusAlgebra.IsStructure mul unit comul counit
  /-- The product is commutative. -/
  mul_comm : mul ∘ₗ (TensorProduct.comm R carrier carrier).toLinearMap = mul

namespace LinearFrobenius

variable {R : Type u} [CommRing R]

instance (A : LinearFrobenius.{u, v} R) : AddCommGroup A.carrier := A.addCommGroup

instance (A : LinearFrobenius.{u, v} R) : Module R A.carrier := A.module

/-- The morphisms are the linear maps that preserve the four structure maps. -/
instance category : Category.{v} (LinearFrobenius.{u, v} R) where
  Hom A B := {ψ : A.carrier →ₗ[R] B.carrier //
    FrobeniusAlgebra.IsHom A.mul A.unit A.comul A.counit B.mul B.unit B.comul B.counit ψ}
  id A := ⟨LinearMap.id, A.isStructure, A.isStructure, by simp, by simp, by simp, by simp⟩
  comp f g := ⟨g.1 ∘ₗ f.1, f.2.isStructure_source, g.2.isStructure_target, by
      rw [LinearMap.comp_assoc, f.2.map_mul, ← LinearMap.comp_assoc, g.2.map_mul,
        LinearMap.comp_assoc, ← TensorProduct.map_comp],
    by rw [LinearMap.comp_assoc, f.2.map_unit, g.2.map_unit],
    by rw [← LinearMap.comp_assoc, g.2.map_comul, LinearMap.comp_assoc, f.2.map_comul,
        ← LinearMap.comp_assoc, ← TensorProduct.map_comp],
    by rw [← LinearMap.comp_assoc, g.2.map_counit, f.2.map_counit]⟩

/-- The functor that sends a commutative Frobenius algebra to its module with the four structure
maps. -/
def functor (R : Type u) [CommRing R] :
    CommFrobAlgCat.{u, v} R ⥤ LinearFrobenius.{u, v} R where
  obj A :=
    { carrier := A
      mul := LinearMap.mul' R A
      unit := Algebra.linearMap R A
      comul := Coalgebra.comul
      counit := Coalgebra.counit
      isStructure := FrobeniusAlgebra.isStructure R A
      mul_comm := by ext a b; simp [_root_.mul_comm] }
  map {A B} f :=
    let g : A →ₐc[R] B := f
    ⟨g.toCoalgHom.toLinearMap, FrobeniusAlgebra.isStructure R A, FrobeniusAlgebra.isStructure R B,
      by ext a b; exact map_mul g a b, LinearMap.ext fun r => AlgHomClass.commutes g r,
      g.toCoalgHom.map_comp_comul.symm, g.toCoalgHom.counit_comp⟩

/-- The ring structure of a commutative Frobenius algebra given by linear maps. -/
abbrev commRing (A : LinearFrobenius.{u, v} R) : CommRing A.carrier :=
  { A.addCommGroup with
    mul := fun a b => A.mul (a ⊗ₜ b)
    one := A.unit 1
    left_distrib := fun a b c => by
      change A.mul (a ⊗ₜ (b + c)) = A.mul (a ⊗ₜ b) + A.mul (a ⊗ₜ c)
      rw [tmul_add, map_add]
    right_distrib := fun a b c => by
      change A.mul ((a + b) ⊗ₜ c) = A.mul (a ⊗ₜ c) + A.mul (b ⊗ₜ c)
      rw [add_tmul, map_add]
    zero_mul := fun a => by
      change A.mul (0 ⊗ₜ a) = 0
      rw [zero_tmul, map_zero]
    mul_zero := fun a => by
      change A.mul (a ⊗ₜ 0) = 0
      rw [tmul_zero, map_zero]
    mul_assoc := fun a b c => by
      have : A.mul (A.mul (a ⊗ₜ b) ⊗ₜ c) = A.mul (a ⊗ₜ A.mul (b ⊗ₜ c)) := by
        simpa using LinearMap.congr_fun A.isStructure.mul_assoc (a ⊗ₜ b ⊗ₜ c)
      exact this
    one_mul := fun a => by
      have : A.mul (A.unit 1 ⊗ₜ a) = a := by
        simpa using LinearMap.congr_fun A.isStructure.one_mul (1 ⊗ₜ a)
      exact this
    mul_one := fun a => by
      have : A.mul (a ⊗ₜ A.unit 1) = a := by
        simpa using LinearMap.congr_fun A.isStructure.mul_one (a ⊗ₜ 1)
      exact this
    mul_comm := fun a b => by
      have : A.mul (a ⊗ₜ b) = A.mul (b ⊗ₜ a) := by
        simpa using LinearMap.congr_fun A.mul_comm (b ⊗ₜ a)
      exact this }

/-- The algebra structure of a commutative Frobenius algebra given by linear maps. -/
abbrev algebra (A : LinearFrobenius.{u, v} R) :
    @Algebra R A.carrier _ A.commRing.toCommSemiring.toSemiring :=
  letI := A.commRing
  @Algebra.ofModule R A.carrier _ _ A.module
    (fun r a b => by
      have : A.mul ((r • a) ⊗ₜ b) = r • A.mul (a ⊗ₜ b) := by
        rw [← smul_tmul', map_smul]
      exact this)
    (fun r a b => by
      have : A.mul (a ⊗ₜ (r • b)) = r • A.mul (a ⊗ₜ b) := by
        rw [tmul_smul, map_smul]
      exact this)

/-- The object of `CommFrobAlgCat R` of a commutative Frobenius algebra given by linear maps. -/
def toCommFrobAlgCat (A : LinearFrobenius.{u, v} R) : CommFrobAlgCat.{u, v} R :=
  letI := A.commRing
  letI := A.algebra
  letI : Coalgebra R A.carrier :=
    { comul := A.comul
      counit := A.counit
      coassoc := A.isStructure.comul_coassoc
      rTensor_counit_comp_comul := A.isStructure.counit_comul
      lTensor_counit_comp_comul := A.isStructure.comul_counit }
  have hmul : LinearMap.mul' R A.carrier = A.mul := by
    ext a b
    rfl
  { carrier := A.carrier
    frobenius :=
      { comul_comp_mul_eq_rTensor := by
          rw [hmul]
          exact A.isStructure.comul_comp_mul_eq_rTensor
        comul_comp_mul_eq_lTensor := by
          rw [hmul]
          exact A.isStructure.comul_comp_mul_eq_lTensor } }

/-- The structure maps of the object of `CommFrobAlgCat R` built from four linear maps are these
maps. -/
theorem functor_obj_toCommFrobAlgCat (A : LinearFrobenius.{u, v} R) :
    (functor R).obj A.toCommFrobAlgCat = A := by
  obtain ⟨A, μ, η, Δ, ε, h, hc⟩ := A
  have key : ∀ (μ' : A ⊗[R] A →ₗ[R] A) (η' : R →ₗ[R] A)
      (h' : FrobeniusAlgebra.IsStructure μ' η' Δ ε)
      (hc' : μ' ∘ₗ (TensorProduct.comm R A A).toLinearMap = μ'), μ' = μ → η' = η →
        (⟨A, μ', η', Δ, ε, h', hc'⟩ : LinearFrobenius R) = ⟨A, μ, η, Δ, ε, h, hc⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  refine key _ _ _ _ (TensorProduct.ext' fun a b => rfl) (LinearMap.ext fun r => ?_)
  change r • η 1 = η r
  rw [← map_smul, smul_eq_mul, _root_.mul_one]

/-- **The two categories of commutative Frobenius algebras are equivalent.** -/
theorem isEquivalence_functor (R : Type u) [CommRing R] :
    (functor R : CommFrobAlgCat.{u, v} R ⥤ LinearFrobenius.{u, v} R).IsEquivalence where
  faithful := ⟨fun {A B f g} h => DFunLike.ext (F := A →ₐc[R] B) _ _
    fun a => LinearMap.congr_fun (congrArg Subtype.val h) a⟩
  full := ⟨fun {A B} ψ => by
    obtain ⟨ψ, hψ⟩ := ψ
    let g : A →ₐc[R] B :=
      { toLinearMap := ψ
        counit_comp := hψ.map_counit
        map_comp_comul := hψ.map_comul.symm
        map_one' := by
          have h1 : ψ (algebraMap R A 1) = algebraMap R B 1 := LinearMap.congr_fun hψ.map_unit 1
          rwa [map_one, map_one] at h1
        map_mul' := fun a b => LinearMap.congr_fun hψ.map_mul (a ⊗ₜ[R] b) }
    exact ⟨g, Subtype.ext (LinearMap.ext fun a => rfl)⟩⟩
  essSurj := ⟨fun A => ⟨A.toCommFrobAlgCat, ⟨eqToIso (functor_obj_toCommFrobAlgCat A)⟩⟩⟩

end LinearFrobenius

end Checks
