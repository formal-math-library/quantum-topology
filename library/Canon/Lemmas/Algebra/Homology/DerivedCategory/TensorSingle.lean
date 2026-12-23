import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorDual
import Canon.Lemmas.Algebra.Homology.MapBifunctorSingle

/-!
# Tensor products with objects in degree zero

The tensor product of a complex with an object in degree zero is formed in each degree. So the
derived functor of an exact functor `- ⊗ N` is the tensor product with `N` in the derived category.
On bounded below complexes, it has a right adjoint, given by the internal Homs.

## Main definitions

* `DerivedTensor.tensorSingleIso`: the tensor products with `N` in the derived category.
* `DerivedTensor.tensorSingleAdj`: the adjunction for bounded below complexes.
-/

universe t w v u

open CategoryTheory Limits MonoidalCategory DerivedCategory HomologicalComplex

noncomputable section

namespace DerivedTensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [(quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]

attribute [local instance] complexMonoidal complexSymmetric monoidalCategory symmetricCategory
  braidedQ

/-- The tensor product of complexes with an object in degree zero is formed in each degree. -/
def complexTensorSingleIso (N : C) : (tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ) ≅
    tensorRight ((single C (ComplexShape.up ℤ) 0).obj N) :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ _ (isIso_mapBifunctorSingleRight (curriedTensor C) N K))
    fun φ ↦ mapBifunctorSingleRight_naturality (curriedTensor C) N φ

variable (N : C) [PreservesFiniteLimits (tensorRight N)] [PreservesFiniteColimits (tensorRight N)]

/-- The derived functor of the tensor products with an object is the tensor product with this object
in degree zero. -/
def tensorSingleIso :
    (tensorRight N).mapDerivedCategory ≅ tensorRight ((singleFunctor C 0).obj N) :=
  let F := (tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)
  letI : Localization.Lifting Q (quasiIso C (ComplexShape.up ℤ)) (F ⋙ Q)
      (tensorRight ((singleFunctor C 0).obj N)) :=
    ⟨Functor.Monoidal.commTensorRight Q _ ≪≫
      Functor.isoWhiskerRight (complexTensorSingleIso N).symm Q⟩
  Localization.liftNatIso Q (quasiIso C (ComplexShape.up ℤ)) (F ⋙ Q) (F ⋙ Q) _ _ (Iso.refl _)

variable [IsGrothendieckAbelian.{t} C] [∀ X : C, PreservesColimitsOfSize.{t, t} (tensorRight X)]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms]

attribute [local instance] complexClosed monoidalClosed

omit [PreservesFiniteLimits (tensorRight N)] [PreservesFiniteColimits (tensorRight N)] in
/-- The internal Homs from an object in degree zero to bounded below complexes. -/
def singleInternalHom : Plus C ⥤ Plus C :=
  ObjectProperty.lift _ (Plus.ι ⋙ ihom ((singleFunctor C 0).obj N)) fun K ↦
    have ⟨n, _⟩ := K.property
    ⟨n - 0, isGE_ihom.{t} _ K.obj 0 n⟩

omit [PreservesFiniteLimits (tensorRight N)] [PreservesFiniteColimits (tensorRight N)] in
/-- The cohomology of these internal Homs. -/
theorem homology_singleInternalHom (L : Plus C) (n : ℤ) :
    (Plus.homologyFunctor C n).obj ((singleInternalHom.{t} N).obj L) =
      (homologyFunctor C n).obj ((ihom ((singleFunctor C 0).obj N)).obj L.obj) := rfl

/-- The internal Homs are right adjoint to the tensor products. -/
def tensorSingleAdj : (tensorRight N).mapDerivedPlus ⊣ singleInternalHom.{t} N :=
  (ihom.adjunction ((singleFunctor C 0).obj N)).restrictFullyFaithful
    (.ofFullyFaithful Plus.ι) (.ofFullyFaithful Plus.ι)
    (Functor.isoWhiskerLeft Plus.ι (BraidedCategory.tensorLeftIsoTensorRight _ ≪≫
      (tensorSingleIso N).symm)) (Iso.refl _)

end DerivedTensor
