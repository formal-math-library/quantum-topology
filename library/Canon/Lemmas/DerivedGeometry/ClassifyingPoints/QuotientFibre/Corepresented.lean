import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# Fibres of quotient stacks of corepresented functors

When the functor acted on is corepresented by an algebra, the fibre of its quotient stack over
the trivial torsor is the affine prestack of that algebra.

## Main result

* `DerivedGeometry.exists_isEquivalenceOver_spec_quotientFibre`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S W : Over (animatedAlgebras k)} {A : ActedFunctor (affineGroupFunctor k H)}

/-- **The fibre of the quotient of a corepresented functor is affine**: it is `Spec` of the algebra
of the initial point, by an equivalence that sends a point of the functor to its identity
trivialisation. -/
theorem exists_isEquivalenceOver_spec_quotientFibre (η : classifyingPoints k H ⟶ S)
    (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W) (φ : W ⟶ S)
    (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left) (hS : IsDerivedStack S)
    (hη' : IsUniversalMapTo IsDerivedStack η') (hφ : leftFibrations φ.left)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η).app _ (universalPair R)))
    {a : A.space.Elements} (ha : IsInitial a)
    (hspec : IsDerivedStack (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a.1))).obj) :
    ∃ (ηc : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶
        (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ a.1))).obj)
      (e : (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ a.1))).obj ⟶
        Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
          sliceEnd (torsorVertex H η) ≫ S.hom)),
      ηc.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = Prestack.Spec.identityPoint _ ∧
        IsEquivalenceOver (Prestack.Spec _).obj.hom
          (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ S.hom) e.left ∧
        AreNaturallyEquivalentOver
          (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ S.hom)
          (ηc ≫ e).left (quotientFibreMap η η' φ hfac).left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ηc, hc, hu⟩ := ClassicalPrestack.exists_isUniversalMapTo_spec
    (ClassicalPrestack.ofFunctor A.space) (a := a) ha IsDerivedStack hspec
  obtain ⟨e, he, hcomp⟩ := hu.exists_isEquivalenceOver
    (isUniversalMapTo_quotientFibreMap η φ hfac hS hη' hφ hk hM hloop)
  exact ⟨ηc, e, hc, he, hcomp⟩

end DerivedGeometry
