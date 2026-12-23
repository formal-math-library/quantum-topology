/-
The functor from two-dimensional topological quantum field theories to commutative Frobenius
algebras, and the assembly of the classification.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Frobenius.Category
import Canon.Frobenius.Hom
import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.CategoryTheory.InducedAlgebra
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.OfLinearMaps
import Canon.Lemmas.TensorCat.Coordinate
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-!
# The value of a two-dimensional theory on the circle, as a functor

The relations between the disc, the pair of pants and their reverses in the bordism category
make the value `Z(S¹)` of a two-dimensional theory `Z` a commutative Frobenius algebra, and the
component at the circle of a morphism of theories a homomorphism
(`Canon/Lemmas/Bordism/CircleLaws.lean`).  This file builds the functor
`Z ↦ Z(S¹)` and reduces the classification of two-dimensional theories to two inputs: the
fullness of the functor, and the existence of a theory for every commutative Frobenius algebra.

## Main definitions and results

* `BordismB.TQFT.circleAlgebra`, `BordismB.TQFT.circleAlgebraFunctor`: the commutative Frobenius
  algebra `Z(S¹)` and the functor `Z ↦ Z(S¹)`.
* `BordismB.TQFT.hom_ext_of_app_circle`: a morphism of theories is determined by its component
  at the circle, so the functor is faithful.
* `BordismB.TQFT.exists_equivalence_of`: the functor is an equivalence of groupoids, given the
  two inputs.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

section CircleAlgebra

variable {k : Type u} [CommRing k]

/-- The commutative Frobenius algebra `Z(S¹)` of a two-dimensional theory `Z`: the module
`Z(S¹)` with the product, unit, coproduct and counit that `Z` induces. -/
def circleAlgebra (Z : TQFT 1 (ModuleCat.{u} k)) : CommFrobAlgCat.{u, u} k :=
  letI : CommRing (Z.obj circle) :=
    FrobeniusAlgebra.commRingOfLinearMap Z.circleMul Z.circleUnit Z.circleMul_assoc
      Z.circleMul_comp_rTensor_circleUnit Z.circleMul_comp_lTensor_circleUnit
      Z.circleMul_comp_comm
  letI : Algebra k (Z.obj circle) :=
    FrobeniusAlgebra.algebraOfLinearMap Z.circleMul Z.circleUnit Z.circleMul_assoc
      Z.circleMul_comp_rTensor_circleUnit Z.circleMul_comp_lTensor_circleUnit
  letI : Coalgebra k (Z.obj circle) :=
    FrobeniusAlgebra.coalgebraOfLinearMap Z.circleComul Z.circleCounit Z.circleComul_coassoc
      Z.rTensor_circleCounit_comp_circleComul Z.lTensor_circleCounit_comp_circleComul
  haveI : FrobeniusAlgebra k (Z.obj circle) :=
    FrobeniusAlgebra.ofLinearMap Z.circleMul Z.circleUnit Z.circleMul_assoc
      Z.circleMul_comp_rTensor_circleUnit Z.circleMul_comp_lTensor_circleUnit
      Z.circleComul Z.circleCounit Z.circleComul_coassoc
      Z.rTensor_circleCounit_comp_circleComul Z.lTensor_circleCounit_comp_circleComul
      Z.circleComul_comp_circleMul_eq_rTensor
      Z.circleComul_comp_circleMul_eq_lTensor
  CommFrobAlgCat.of k (Z.obj circle)

/-- The identity of `Z(S¹)`, as a linear isomorphism onto the Frobenius algebra `Z(S¹)`. -/
def circleAlgebraEquiv (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.obj circle ≃ₗ[k] circleAlgebra Z :=
  LinearEquiv.refl k (Z.obj circle)

/-- The product of the Frobenius algebra `Z(S¹)` is the product induced by `Z`. -/
theorem mul'_circleAlgebra (Z : TQFT 1 (ModuleCat.{u} k)) :
    LinearMap.mul' k (circleAlgebra Z) = Z.circleMul := by
  ext a b
  rfl

/-- The unit map of the Frobenius algebra `Z(S¹)` is the unit induced by `Z`. -/
theorem linearMap_circleAlgebra (Z : TQFT 1 (ModuleCat.{u} k)) :
    Algebra.linearMap k (circleAlgebra Z) = Z.circleUnit := by
  ext
  exact FrobeniusAlgebra.algebraMap_algebraOfLinearMap Z.circleMul Z.circleUnit
    Z.circleMul_assoc Z.circleMul_comp_rTensor_circleUnit Z.circleMul_comp_lTensor_circleUnit 1

/-- The coproduct of the Frobenius algebra `Z(S¹)` is the coproduct induced by `Z`. -/
theorem comul_circleAlgebra (Z : TQFT 1 (ModuleCat.{u} k)) :
    (Coalgebra.comul : circleAlgebra Z →ₗ[k] _) = Z.circleComul :=
  rfl

/-- The counit of the Frobenius algebra `Z(S¹)` is the counit induced by `Z`. -/
theorem counit_circleAlgebra (Z : TQFT 1 (ModuleCat.{u} k)) :
    (Coalgebra.counit : circleAlgebra Z →ₗ[k] k) = Z.circleCounit :=
  rfl

/-- The identity of `Z(S¹)` carries the structure maps induced by `Z` to those of the Frobenius
algebra `Z(S¹)`. -/
theorem isHom_circleAlgebraEquiv (Z : TQFT 1 (ModuleCat.{u} k)) :
    FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
      (LinearMap.mul' k (circleAlgebra Z)) (Algebra.linearMap k (circleAlgebra Z))
      Coalgebra.comul Coalgebra.counit (circleAlgebraEquiv Z).toLinearMap := by
  rw [mul'_circleAlgebra, linearMap_circleAlgebra, comul_circleAlgebra, counit_circleAlgebra]
  refine ⟨isStructure_circle Z, isStructure_circle Z, ?_, ?_, ?_, ?_⟩
  · ext a b
    rfl
  · ext
    rfl
  · change Z.circleComul ∘ₗ LinearMap.id =
      TensorProduct.map LinearMap.id LinearMap.id ∘ₗ Z.circleComul
    rw [TensorProduct.map_id]
    rfl
  · rfl

/-- The homomorphism of Frobenius algebras `Z(S¹) → Z'(S¹)` given by a morphism of theories:
its component at the circle. -/
def circleAlgebraMap {Z Z' : TQFT 1 (ModuleCat.{u} k)} (η : Z ⟶ Z') :
    circleAlgebra Z ⟶ circleAlgebra Z' :=
  FrobeniusAlgebra.bialgHomOfLinearMap Z.circleMul Z.circleUnit Z.circleMul_assoc
    Z.circleMul_comp_rTensor_circleUnit Z.circleMul_comp_lTensor_circleUnit
    Z.circleComul Z.circleCounit Z.circleComul_coassoc
    Z.rTensor_circleCounit_comp_circleComul Z.lTensor_circleCounit_comp_circleComul
    Z'.circleMul Z'.circleUnit Z'.circleMul_assoc
    Z'.circleMul_comp_rTensor_circleUnit Z'.circleMul_comp_lTensor_circleUnit
    Z'.circleComul Z'.circleCounit Z'.circleComul_coassoc
    Z'.rTensor_circleCounit_comp_circleComul Z'.lTensor_circleCounit_comp_circleComul
    (η.hom.hom.app circle).hom (isHom_app_circle Z Z' η).map_mul
    (isHom_app_circle Z Z' η).map_unit (isHom_app_circle Z Z' η).map_comul
    (isHom_app_circle Z Z' η).map_counit

/-- The functor `Z ↦ Z(S¹)` from two-dimensional theories to commutative Frobenius algebras. -/
def circleAlgebraFunctor : TQFT 1 (ModuleCat.{u} k) ⥤ CommFrobAlgCat.{u, u} k where
  obj := circleAlgebra
  map := circleAlgebraMap
  map_id Z := by
    apply BialgHom.ext
    intro a
    rfl
  map_comp f g := by
    apply BialgHom.ext
    intro a
    rfl

/-- A morphism of two-dimensional theories is determined by its component at the circle. -/
theorem hom_ext_of_app_circle {Z Z' : TQFT 1 (ModuleCat.{u} k)} {η₁ η₂ : Z ⟶ Z'}
    (h : (η₁.hom.hom.app circle).hom = (η₂.hom.hom.app circle).hom) : η₁ = η₂ := by
  apply InducedCategory.hom_ext
  apply LaxMonoidalFunctor.hom_ext
  ext M a
  obtain ⟨n, φ, -⟩ := exists_isGeometric_labeling M
  let τ₁ : Z.toFunctor ⟶ Z'.toFunctor := η₁.hom.hom
  let τ₂ : Z.toFunctor ⟶ Z'.toFunctor := η₂.hom.hom
  have _ : NatTrans.IsMonoidal τ₁ := η₁.hom.isMonoidal
  have _ : NatTrans.IsMonoidal τ₂ := η₂.hom.isMonoidal
  apply (TensorCat.coordinate Z'.toFunctor φ).injective
  have h₁ := TensorCat.coordinate_naturality τ₁ φ a
  have h₂ := TensorCat.coordinate_naturality τ₂ φ a
  have h' : (τ₁.app circle).hom = (τ₂.app circle).hom := h
  rw [h'] at h₁
  exact h₁.trans h₂.symm

/-- The functor `Z ↦ Z(S¹)` is faithful. -/
theorem faithful_circleAlgebraFunctor : (circleAlgebraFunctor (k := k)).Faithful where
  map_injective {Z Z'} η₁ η₂ h := by
    apply hom_ext_of_app_circle
    ext a
    exact congrArg (fun f : circleAlgebra Z →ₐc[k] circleAlgebra Z' => f a) h

/-- The category of commutative Frobenius algebras is a groupoid. -/
theorem isGroupoid_commFrobAlgCat : IsGroupoid (CommFrobAlgCat.{u, u} k) :=
  ⟨fun {A B} f => by
    obtain ⟨g, hg₁, hg₂⟩ := FrobeniusAlgebra.exists_bialgHom_inverse (R := k) (A := A) (B := B) f
    exact ⟨g, hg₁, hg₂⟩⟩

/-- The functor `Z ↦ Z(S¹)` is full, as soon as every homomorphism between the values on the
circle of two theories is the component of a morphism of theories. -/
theorem full_circleAlgebraFunctor
    (hfull : ∀ (F G : TQFT 1 (ModuleCat.{u} k)) (h : F.obj circle →ₗ[k] G.obj circle),
      FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
        G.circleMul G.circleUnit G.circleComul G.circleCounit h →
      ∃ η : F ⟶ G, (η.hom.hom.app circle).hom = h) :
    (circleAlgebraFunctor (k := k)).Full where
  map_surjective {Z Z'} f := by
    let f' : circleAlgebra Z →ₐc[k] circleAlgebra Z' := f
    let h : Z.obj circle →ₗ[k] Z'.obj circle := f'.toCoalgHom.toLinearMap
    have hh : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
        Z'.circleMul Z'.circleUnit Z'.circleComul Z'.circleCounit h := by
      refine ⟨isStructure_circle Z, isStructure_circle Z', ?_, ?_, f'.map_comp_comul.symm,
        f'.counit_comp⟩
      · ext a b
        exact (map_mul f' : ∀ x y : circleAlgebra Z, f' (x * y) = f' x * f' y) a b
      · ext
        exact map_one f'
    obtain ⟨η, hη⟩ := hfull Z Z' h hh
    exact ⟨η, BialgHom.ext fun a => LinearMap.congr_fun hη a⟩

/-- The functor `Z ↦ Z(S¹)` is essentially surjective, as soon as every commutative Frobenius
algebra is the value on the circle of a theory. -/
theorem essSurj_circleAlgebraFunctor
    (hE : ∀ (A : Type u) [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A],
      ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] A),
        FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
          (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
          φ.toLinearMap) :
    (circleAlgebraFunctor (k := k)).EssSurj where
  mem_essImage A := by
    obtain ⟨Z, φ, hφ⟩ := hE A
    let f : circleAlgebra Z →ₐc[k] A :=
      { (φ.toLinearMap : circleAlgebra Z →ₗ[k] A) with
        counit_comp := hφ.map_counit
        map_comp_comul := hφ.map_comul.symm
        map_one' := (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap k A))
        map_mul' := fun a b => LinearMap.congr_fun hφ.map_mul (a ⊗ₜ b) }
    obtain ⟨g, hg₁, hg₂⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
    exact ⟨Z, ⟨(⟨f, g, hg₁, hg₂⟩ : circleAlgebra Z ≅ A)⟩⟩

/-- **The classification of two-dimensional theories, assembled.**  Given the fullness of
`Z ↦ Z(S¹)` and a theory for every commutative Frobenius algebra, the theories and the
commutative Frobenius algebras form equivalent groupoids, the equivalence being `Z ↦ Z(S¹)`. -/
theorem exists_equivalence_of
    (hfull : ∀ (F G : TQFT 1 (ModuleCat.{u} k)) (h : F.obj circle →ₗ[k] G.obj circle),
      FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
        G.circleMul G.circleUnit G.circleComul G.circleCounit h →
      ∃ η : F ⟶ G, (η.hom.hom.app circle).hom = h)
    (hE : ∀ (A : Type u) [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A],
      ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] A),
        FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
          (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
          φ.toLinearMap) :
    IsGroupoid (TQFT 1 (ModuleCat.{u} k)) ∧ IsGroupoid (CommFrobAlgCat.{u, u} k) ∧
      ∃ e : TQFT 1 (ModuleCat.{u} k) ≌ CommFrobAlgCat.{u, u} k,
        ∀ Z : TQFT 1 (ModuleCat.{u} k), ∃ φ : Z.obj circle ≃ₗ[k] e.functor.obj Z,
          FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
            (LinearMap.mul' k (e.functor.obj Z)) (Algebra.linearMap k (e.functor.obj Z))
            Coalgebra.comul Coalgebra.counit φ.toLinearMap := by
  have h₀ := faithful_circleAlgebraFunctor (k := k)
  have h₁ := full_circleAlgebraFunctor hfull
  have h₂ := essSurj_circleAlgebraFunctor hE
  have h₃ : (circleAlgebraFunctor (k := k)).IsEquivalence := {}
  exact ⟨inferInstance, isGroupoid_commFrobAlgCat,
    (circleAlgebraFunctor (k := k)).asEquivalence,
    fun Z => ⟨circleAlgebraEquiv Z, isHom_circleAlgebraEquiv Z⟩⟩

end CircleAlgebra

end TQFT

end BordismB
