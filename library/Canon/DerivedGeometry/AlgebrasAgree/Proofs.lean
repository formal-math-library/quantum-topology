import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Comparison
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.MapsProductPreserving
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.OneVariable
import Canon.Bridge.Proofs.DerivedGeometry.FreePolynomialAlgebras
import Canon.DerivedGeometry.AlgebrasAgree.Statements
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses

/-!
# Animated algebras are connective commutative dg algebras: proof

The maps out of polynomial algebra objects give an equivalence from the commutative algebra
objects of connective complexes to animated algebras; its inverse is the functor of the theorem.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main result

* `DerivedGeometry.animatedAlgebras_agree_with_dgAlgebras_proved`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Animated algebras are connective commutative dg algebras, proved.

Route: Lurie, Higher algebra, before Proposition 7.1.4.20, and Spectral algebraic geometry,
Proposition 25.1.2.2. Algebras give algebra objects by the strict diagram of their tensor powers
(`toAlgebraObjects`). Polynomial algebra objects are free on their variables (Higher algebra,
Proposition 3.1.3.13, in this case is `isUniversalArrow_variablesEdge`), so maps out of them give a
functor to animated algebras (`isProductPreservingAlgebra_polynomialMaps`). It is conservative,
since maps out of the free module on one variable are (`exists_isUniversalArrow_oneVariable`), and
preserves sifted colimits of polynomial algebras, since maps out of finite free modules do
(`exists_isColimitCocone_comp_variablesModule`), which is Higher algebra, Corollary 7.1.4.17; the
universal property of animated algebras as the sifted cocompletion of polynomial algebras gives its
inverse (`exists_equivalence_algebraObjects`), in place of Higher topos theory, Proposition
5.5.8.25. The ordinary algebras (Higher algebra, Proposition 7.1.3.18) are compared through
discreteness of their mapping spaces (`isFullyFaithful_ofAlgebraFunctor`,
`essentialImage_ofAlgebraFunctor`), and `π₀` (Spectral algebraic geometry, Remark 25.1.1.3) through
its adjunction on presheaves of sets (`exists_adjunction_piZero`). Departures: no model structure on
dg algebras and no rectification is used, and the symmetric powers are retracts of tensor powers in
characteristic zero. -/
theorem animatedAlgebras_agree_with_dgAlgebras_proved (k : Type u) [Field k] [CharZero k] :
    (∃ j : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        commutativeAlgebras (connectiveVectProj k),
      j ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι = algebraDiagram k ∧
      InfinityCat.IsFullyFaithful j ∧
      essentialImage j = InfinityCat.fullSubcomplex _
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ ⁻¹'
          discreteConnectiveComplexes k) ∧
      ∃ Φ : animatedAlgebras k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
        InfinityCat.PreservesSiftedColimits.{u} Φ ∧
        InfinityCat.AreEquivalentFunctors
          (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ)
          (polynomialIncl k ≫ j) ∧
        IsEquivalence Φ ∧
        (∀ Φ', InfinityCat.PreservesSiftedColimits.{u} Φ' →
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
          (InducedCategory.homMk (animatedAlgebras.ofAlgebraFunctor k))) := by
  have : Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_connectiveComplexes k
  have hsm := isSymmetricMonoidal_connectiveVectProj k
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  refine ⟨⟨toAlgebraObjects k, toAlgebraObjects_ι (k := k), ?_⟩,
    isFullyFaithful_ofAlgebraFunctor k, essentialImage_ofAlgebraFunctor k,
    exists_adjunction_piZero k⟩
  obtain ⟨Y, hY⟩ := InfinityFoundations.exists_isYonedaEmbedding_of_hasSmallSimplices
    (hasSmallSimplices_algebraObjects k)
  have hfree := isUniversalArrow_variablesEdge hsm (isPresentablySymmetricMonoidal_connectiveVect k)
  let G : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    SSet.Subcomplex.lift (polynomialMaps Y) (range_le_fullSubcomplex _ fun x =>
      isProductPreservingAlgebra_polynomialMaps hY hfree x)
  obtain ⟨g, θ, hθ, -, hd⟩ := exists_isUniversalArrow_oneVariable k
  exact exists_equivalence_algebraObjects k hY (G := G) (SSet.Subcomplex.lift_ι _ _) hfree
    ⟨g, θ, hθ, hd⟩ exists_isColimitCocone_comp_variablesModule

end DerivedGeometry
