import Canon.DerivedGeometry.ClosedSupport
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.DG.LineConnection
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.Localization
import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.UnitTransformation
import Canon.RingTheory.WeylAlgebra.PrincipalParts
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# D-modules supported on a closed subscheme

The step of geometric Langlands that computes the left adjoint of restriction of D-modules to a
closed subscheme, with the delta module at the origin of the affine line as its example.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

open Prestack

/-- D-modules with closed support.  Let `k` be a field of characteristic zero.  For a closed
immersion `i : Z ⟶ X` of separated schemes of finite type with open complement `j : W ⟶ X`, the
pullback `i^*` of D-modules has a fully faithful left adjoint, whose essential image is the full
subcategory of the D-modules that `j^*` kills.  For the origin `o` of the affine line, the line's
D-modules being identified with complexes of left modules over the Weyl algebra compatibly with
the tensor products and the forgetful functor to `k[x]`-modules, every such adjoint sends the
unit `k` to the delta module `k[x, x⁻¹]/k[x]` in cohomological degree one, that is in homological
degree `-1`.

Catalogue: qt-thm-w-gl-closed-support-for-crystals
First proved or stated (we believe): Kashiwara (1970), Algebraic study of systems of partial differential equations [master's thesis]; Gaitsgory, Rozenblyum (2014), Crystals and D-modules. -/
theorem dmodules_supported_on_closed (k : Type u) [Field k] [CharZero k] :
    let ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
      ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let A₀ := (toAnimated k).app _ (algebraVertex ground)
    let A₁ := (toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))
    let line : Prestack k := Spec A₁
    let δ := lineDerivation k
    let W := WeylAlgebra k (Fin 1)
    (∀ (X Z U : Prestack k) (i : Z ⟶ X) (j : U ⟶ X), IsClosedImmersionWithComplement i j →
      ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
        IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
          essentialImage L = dmodKilledBy j) ∧
    ∃ ε : (polynomialDGAlgebra k 1).1 ⟶ ground.1,
      (∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p) ∧
      (∃ (o : Spec A₀ ⟶ line) (L : (DMod (Spec A₀) : SSet.{u + 1}) ⟶ DMod line),
        IsMapOfAlgebraEdge ((algebraEdge ε).map (toAnimated k)) o ∧
          IsLeftAdjoint L (underlyingPullback (deRhamMap o))) ∧
      (∃ (v : (DMod (Spec A₀) : SSet.{u + 1}) _⦋0⦌) (h : _),
        SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham (Spec A₀)), h⟩ v) ∧
      ∃ q, IsToDeRham (Y := line) q ∧
        ∃ (Λ : nerve (ConnectionTuples δ) ⟶ DModTensor line)
          (F : nerve (ChainComplex (ModuleCat.{u} W) ℤ) ⟶ DMod line)
          (E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line),
          Λ ≫ qcohProj (deRham line) = ConnectionTuples.toNFin δ ∧
          IsLocalization Λ (ConnectionTuples.quasiIsos δ) ∧
          AreNaturallyEquivalentOver (modProj _)
            (Λ ≫ Prestack.pullback q ≫
              evaluation line (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
            (nerveMap (ConnectionTuples.forget δ) ≫ constantForms (polynomialDGAlgebra k 1)) ∧
          IsLocalization F
            {e | QuasiIso (show ComposableArrows (ChainComplex (ModuleCat.{u} W) ℤ) 1 from e).hom} ∧
          AreNaturallyEquivalentOver (qcohProj (deRham line))
            (nerveMap (toWeylComplex k) ≫ F ≫ (DMod line).ι)
            (nerveMap (ConnectionModule.single δ) ≫ Λ) ∧
          InfinityCat.IsEquivalence E ∧
          AreNaturallyEquivalentOver (qcohProj (deRham line))
            (derivedOfFibrant (ModuleCat.{u} W) ≫ E ≫ (DMod line).ι)
            (nerveMap (IsFibrantComplex (ModuleCat.{u} W)).ι ≫ F ≫ (DMod line).ι) ∧
          ∀ (o : Spec A₀ ⟶ line) (L : (DMod (Spec A₀) : SSet.{u + 1}) ⟶ DMod line),
            IsMapOfAlgebraEdge ((algebraEdge ε).map (toAnimated k)) o →
            IsLeftAdjoint L (underlyingPullback (deRhamMap o)) →
            ∀ v : (DMod (Spec A₀) : SSet.{u + 1}) _⦋0⦌,
              (∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
                ⟨_, qcohProj (deRham (Spec A₀)), h⟩ v) →
              ∃ e : SSet.Edge (L.app _ v) (F.app _ (ComposableArrows.mk₀
                  ((HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj
                    (WeylAlgebra.principalParts k)))),
                SSet.IsInvertibleEdge _ e.edge := by
  sorry

end DerivedGeometry
