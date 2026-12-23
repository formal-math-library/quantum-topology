import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Conservative
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.MapsComparison
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.MapsProperties
import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.SmallAlgebras

/-!
# Animated algebras and commutative algebra objects of connective complexes

Let `Y` be a Yoneda embedding of the commutative algebra objects of connective complexes and `G`
their map to animated algebras whose values are the maps out of polynomial algebra objects.  When
these objects are free on their variables and maps out of finite free modules see discreteness and
sifted colimits of modules, `G` is an equivalence: its inverse extends the algebra objects of
polynomial algebras, and it matches ordinary algebras with the discrete objects on both sides.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.exists_equivalence_algebraObjects`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k]

/-- The module on one variable is one-dimensional. -/
def variableModuleEquiv : variablesModule (⟨1⟩ : PolynomialAlgebraCat k) ≃ₗ[k] k :=
  LinearEquiv.funUnique (Fin 1) k k

/-- **Animated algebras are the commutative algebra objects of connective complexes**, given
that polynomial algebra objects are free and maps out of free modules see discreteness and
sifted colimits. -/
theorem exists_equivalence_algebraObjects
    [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
    [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
    {Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
    (hY : InfinityFoundations.IsYonedaEmbedding Y)
    {G : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hGY : G ≫ animatedAlgebras.ι k = polynomialMaps Y)
    (hfree : ∀ R : PolynomialAlgebraCat k,
      IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
    (hdisc : ∃ (g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
        SSet.kanComplexNerve.{u})
      (θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
        (nerveEquiv.symm (variablesModule (⟨1⟩ : PolynomialAlgebraCat k)))))),
      IsUniversalArrow g θ ∧ ∀ M, SSet.infinityCategoryOfSpaces.IsDiscrete (g.app _ M) ↔
        M ∈ discreteConnectiveComplexes k)
    (hcol : ∀ R : PolynomialAlgebraCat k,
      ∃ (g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
          SSet.kanComplexNerve.{u})
        (θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
          (nerveEquiv.symm (variablesModule R))))),
        IsUniversalArrow g θ ∧ ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
          InfinityCat.IsSifted K → ∀ (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
            (h : K ⊗ Δ[1] ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) z,
            ι₀ ≫ h =
              q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k →
              IsColimitCocone h z → IsColimitCocone (h ≫ g) (g.app _ z)) :
    InfinityCat.IsFullyFaithful (toAlgebraObjects k) ∧
      essentialImage (toAlgebraObjects k) = InfinityCat.fullSubcomplex _
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ ⁻¹'
          discreteConnectiveComplexes k) ∧
      ∃ Φ : animatedAlgebras k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
        InfinityCat.PreservesSiftedColimits.{u} Φ ∧
        SSet.NatEquiv (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ)
          (polynomialIncl k ≫ toAlgebraObjects k) ∧
        IsEquivalence Φ ∧
        (∀ Φ', InfinityCat.PreservesSiftedColimits.{u} Φ' →
          SSet.NatEquiv (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ')
            (polynomialIncl k ≫ toAlgebraObjects k) → SSet.NatEquiv Φ Φ') ∧
        SSet.NatEquiv (animatedAlgebras.ofAlgebraFunctor k ≫ Φ) (toAlgebraObjects k) ∧
        ∀ A, A ∈ discreteAnimatedObjects k ↔
          (commutativeAlgebraForget (connectiveVectProj k)).app _ (Φ.app _ A) ∈
            discreteConnectiveComplexes k := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := animatedAlgebras.quasicategory k
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨connectiveVect k, connectiveVectProj k, isSymmetricMonoidal_connectiveVectProj k⟩
  have hB : InfinityCat.HasSiftedColimits.{u}
      (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    hasSiftedColimits_commutativeAlgebras (C := C)
      (isPresentablySymmetricMonoidal_connectiveVect k)
  have hX := hasSmallSimplices_algebraObjects k
  obtain ⟨g, θ, hθ, hdisc⟩ := hdisc
  exact exists_equivalence_extending k hB
    (isConservative_polynomialMaps hX hY hGY hfree hθ
      (isConservative_of_isUniversalArrow (variableModuleEquiv k) hθ))
    (mapsToColimit_polynomialMaps hX hY hGY hfree hcol)
    (isHomotopyEquivalence_mapSpaceMap_polynomial hY hfree hGY)
    (areNaturallyEquivalent_toAlgebraObjects_comp hY hfree hGY)
    (mem_discreteAnimatedObjects_polynomialMaps_iff hX hY hGY hfree hθ hdisc)

end DerivedGeometry

end
