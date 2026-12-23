import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.SchemeStack
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.Localization

/-!
# Classical schemes as derived stacks

The step of geometric Langlands that embeds ordinary schemes in derived stacks.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

/-- Ordinary schemes are derived stacks.  Over a field `k` of characteristic zero there is a
functor `F` from `k`-schemes to prestacks with values in derived stacks, and natural maps `η` to
it from the functors of points on ordinary algebras, each universal among maps to derived stacks,
so that `F X` is the étale sheafification of the left Kan extension of the points of `X`.  The
functor is fully faithful; it takes the spectrum of an algebra `R` to the prestack corepresented
by `R`; on ordinary algebras `η` is an equivalence, so the points of `F X` over an algebra `R`
form the discrete set `Hom(Spec R, X)`.  On quasi-compact separated schemes the derived
categories of quasi-coherent sheaves, with derived tensor product and pullback, are those of the
stacks: for each `X` a symmetric monoidal equivalence with `QCoh (F X)`, carrying derived pullback
to pullback up to an equivalence of symmetric monoidal functors.

Catalogue: qt-thm-w-gl-classical-schemes-embed
First proved or stated (we believe): Lurie (2004), Derived algebraic geometry (thesis); Toën–Vezzosi (2008), Homotopical algebraic geometry II. -/
theorem classical_schemes_embed (k : Type u) [Field k] [CharZero k] :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
      IsFullyFaithfulToPrestacks F ∧
      (∀ R : CommAlgCat.{u} k,
        ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
            (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
            F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
          InfinityCat.IsEquivalence θ.hom.left ∧
            θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
              (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
                (specIdentityPoint R)) ∧
      (∀ X, InfinityCat.IsEquivalence (schemeToClassicalPoints (η.app X))) ∧
      ∃ (E : SSet.{u + 1})
        (L : nerve (Scheme.KFlatTuple
          (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
        (q : E ⟶ Scheme.operatorBase
          (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))))
        (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
          (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1})),
        Scheme.IsDerivedQCohFamily _ L q ∧ IsCoCartesianFibration q ∧
        (∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
          IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
          InfinityCat.IsEquivalence (Φ X)) ∧
        (∀ X : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
          ∃ j : nerve (Scheme.isQuasicoherentComplex X.obj.left).FullSubcategory ⟶
            underlying (Scheme.schemeFibreProj q X),
          InfinityCat.IsLocalization j
            {e | ((HomologicalComplex.quasiIso X.obj.left.Modules _).inverseImage
              (ObjectProperty.ι _)) (e : ComposableArrows _ 1).hom} ∧
          AreNaturallyEquivalentOver q
            (nerveMap (ObjectProperty.ιOfLE (Scheme.isKFlatQuasicoherent_le X.obj.left)) ≫ j ≫
              (underlying (Scheme.schemeFibreProj q X)).ι ≫ (Scheme.schemeFibre q X).ι)
            (nerveMap (Scheme.KFlatTuple.single X) ≫ L)) ∧
        (∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
          ∀ G, Scheme.IsSymMonPullback q f G →
            AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
              (Φ X ≫ Prestack.pullback (F.map f.hom))) := sorry

end DerivedGeometry
