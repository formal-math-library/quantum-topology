import Canon.DerivedGeometry.AlgebraInComplexes
import Canon.DerivedGeometry.AlgebrasAgree
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.SiftedColimitPreservation

/-!
# Animated algebras are connective commutative dg algebras

The step of geometric Langlands that identifies animated algebras with the commutative algebra
objects of connective complexes over a field of characteristic zero.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Animated algebras are connective commutative dg algebras.  Let `k` be a field of
characteristic zero.  Commutative algebras give commutative algebra objects of connective
complexes, fully faithfully, with the discrete ones as essential image.  There is a functor from
animated `k`-algebras to these algebra objects that preserves sifted colimits and extends the
inclusion of polynomial algebras; it is unique and is an equivalence, it carries the ordinary
algebras to themselves and the discrete objects to the discrete ones.  Ordinary algebras are
exactly the discrete animated algebras, and their inclusion is right adjoint to `π₀`.

Catalogue: qt-thm-w-gl-animated-and-dg-algebras-agree
First proved or stated (we believe): Quillen (1969), Rational homotopy theory. -/
theorem animatedAlgebras_agree_with_dgAlgebras (k : Type u) [Field k] [CharZero k] :
    (∃ j : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        commutativeAlgebras (connectiveVectProj k),
      j ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι = algebraDiagram k ∧
      InfinityCat.IsFullyFaithful j ∧
      essentialImage j = InfinityCat.fullSubcomplex _
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ ⁻¹'
          discreteConnectiveComplexes k) ∧
      ∃ Φ : animatedAlgebras k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
        PreservesSiftedColimits.{u} Φ ∧
        InfinityCat.AreEquivalentFunctors
          (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ)
          (polynomialIncl k ≫ j) ∧
        IsEquivalence Φ ∧
        (∀ Φ', PreservesSiftedColimits.{u} Φ' →
          InfinityCat.AreEquivalentFunctors
            (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ')
            (polynomialIncl k ≫ j) → InfinityCat.AreEquivalentFunctors Φ Φ') ∧
        InfinityCat.AreEquivalentFunctors (animatedAlgebras.ofAlgebraFunctor k ≫ Φ) j ∧
        ∀ A, A ∈ discreteAnimatedObjects k ↔
          (commutativeAlgebraForget (connectiveVectProj k)).app _ (Φ.app _ A) ∈
            discreteConnectiveComplexes k) ∧
    InfinityCat.IsFullyFaithful (animatedAlgebras.ofAlgebraFunctor k) ∧
    essentialImage (animatedAlgebras.ofAlgebraFunctor k) =
      InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k) ∧
    ∃ (hA : Quasicategory (animatedAlgebras k))
      (hB : Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1})),
      Nonempty (InfinityCat.Adjunction (C := ⟨animatedAlgebras k, hA⟩)
        (D := ⟨nerve (CommAlgCat.{u} k), hB⟩)
          (InducedCategory.homMk (animatedAlgebras.piZero k))
          (InducedCategory.homMk (animatedAlgebras.ofAlgebraFunctor k))) := sorry

end DerivedGeometry
