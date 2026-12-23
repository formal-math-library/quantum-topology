import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.Perfect
import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TStructure
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations

/-!
# Compact generation with prescribed singular support: statement
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

/-- Ind-coherent sheaves with prescribed singular support on the affine derived scheme `Z` of an
animated algebra `A` over a field `k` of characteristic zero, written over the semifree models `R`
of `A`, which exist.  Let `A` have finitely generated `π₀` and perfect cotangent complex of
cohomological Tor amplitude `-1` to `0`, so that `Z` is quasi-smooth.  The Yoneda embedding
`j : Coh(Z) ⟶ IndCoh(Z)` exists and is an Ind-completion, and has a colimit-preserving extension `Ψ` of the inclusion of `Coh(Z)` in
the modules; the compact objects are the coherent ones.  For a conic closed `N`: the objects supported in `N` are the Ind-completion of the coherent ones
supported in `N` along `j`, that is, the natural functor from `Ind(Coh_N(Z))` is an equivalence,
and their inclusion has a colimit-preserving right adjoint.  If `N` contains the zero section, the objects of
`IndCoh_N(Z)` with connective image under `Ψ` are the connective part of a t-structure and `Ψ`
is an equivalence on its objects of cohomological degrees at least zero; if `N` is the zero
section, `Ψ` is an equivalence.

First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture.
See more: arinkin-gaitsgory-singular-support p.35
Convention: modules over A are those over a semifree model R, the cotangent complex is the module of differentials of R, and the coconnective part of a t-structure is the right orthogonal of the connective one.
Catalogue: qt-thm-w-gl-ind-coherent-with-prescribed-support -/
theorem indCoherentModules_with_prescribed_support (k : Type u) [Field k] [CharZero k]
    (A : (animatedAlgebras k) _⦋0⦌) :
    (∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) A,
        SSet.IsInvertibleEdge _ e.edge) ∧
    ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) A,
        SSet.IsInvertibleEdge _ e.edge) →
      Algebra.FiniteType k (CommDGAlgCat.zeroHomology R.1) →
      (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1 →
      (∃ (j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1}))
          (Ψ : (indCoherentModules R : SSet.{u + 1}) ⟶ moduleCategory R),
        InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι) ∧
          InfinityCat.IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          InfinityCat.IsFilteredExtension.{u} j (coherentModulesIncl R) Ψ) ∧
      ∀ (j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1}))
        (hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι)),
        InfinityCat.IsIndCompletion.{u} j ∧
        (∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
          ∃ c, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) c) ≅ SSet.hoObj x)) ∧
        ∀ N : Set (PrimeSpectrum (DG.SingularityRing R.1)), DG.IsConicClosed N →
          haveI : Fact (IsSemifree R.1) := ⟨R.2⟩
          let IC : SSet.{u + 1} := indCoherentModules R
          let sup := InfinityCat.fullSubcomplex IC (supportedObjects j hy N)
          let coh :=
            InfinityCat.fullSubcomplex (coherentModules R) (supportedCoherentObjects j hy N)
          (∃ i : (coh : SSet.{u + 1}) ⟶ sup,
            i ≫ sup.ι = coh.ι ≫ j ∧ InfinityCat.IsIndCompletion.{u} i) ∧
          (∃ (hN : SSet.Quasicategory (sup : SSet.{u + 1})) (hC : SSet.Quasicategory IC)
              (G : IC ⟶ sup),
            Nonempty (InfinityCat.Adjunction (C := ⟨sup, hN⟩) (D := ⟨IC, hC⟩)
              (InducedCategory.homMk sup.ι) (InducedCategory.homMk G)) ∧
            SSet.PreservesSmallColimits.{u} G) ∧
          ∀ Ψ : IC ⟶ moduleCategory R, SSet.PreservesSmallColimits.{u} Ψ →
            InfinityCat.IsFilteredExtension.{u} j (coherentModulesIncl R) Ψ →
            (DG.zeroSectionLocus R.1 ⊆ N →
              let P := {x : (sup : SSet.{u + 1}) _⦋0⦌ |
                (sup.ι ≫ Ψ).app _ x ∈ connectiveModuleObjects R}
              let Q := InfinityCat.rightOrthogonal (sup : SSet.{u + 1}) P
              InfinityCat.IsTStructure (sup : SSet.{u + 1}) P Q ∧
                InfinityCat.IsEquivalenceBetween (sup.ι ≫ Ψ) Q (coconnectiveModuleObjects R)) ∧
            (N = DG.zeroSectionLocus R.1 → InfinityCat.IsEquivalence (sup.ι ≫ Ψ)) :=
  sorry

end DerivedGeometry
