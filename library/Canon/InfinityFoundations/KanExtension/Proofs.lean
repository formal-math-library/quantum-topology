import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.LeftAdjoint
import Canon.InfinityFoundations.KanExtension.Statements

/-!
# Left Kan extensions and the cofinality criterion, proved

Restriction along `f` has a left adjoint whose unit gives pointwise left Kan extensions, invertible
for fully faithful `f`; cofinality for colimits is weak contractibility of the slices
`C ×_D D_{d/}`.

## Main results

* `InfinityFoundations.kanExtensions_and_cofinality_proved`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open InfinityCat.KanExtensions

namespace InfinityFoundations

/-- Restriction along a functor of small ∞-categories has the left adjoint given by pointwise left
Kan extensions; the unit is invertible for a fully faithful functor; and a map into an ∞-category is
cofinal for colimits exactly when its comma objects under all objects are weakly contractible.

Route: Higher topos theory. Existence of pointwise extensions (Proposition 4.3.2.15) is
`InfinityCat.KanExtensions.exists_extension` on the collage; Proposition 4.3.2.17, their
universality, is `InfinityCat.KanExtensions.exists_counit`; Proposition 4.3.3.7 is
`InfinityCat.KanExtensions.exists_leftAdjoint`, carried to every left adjoint by
`InfinityCat.KanExtensions.exists_invertible_comp_unit`; invertibility of the unit (Proposition
4.3.3.5) is `InfinityCat.KanExtensions.isEquivalence_unit_of_isFullyFaithful`; Theorem 4.1.3.1 and
Proposition 4.1.1.8 are
`InfinityCat.KanExtensions.isCofinalForColimits_of_isContractible_underSlices` and
`InfinityCat.KanExtensions.isContractible_underSlices_of_isCofinalForColimits`. Departures: the
retraction of the collage onto `D` gives an adjunction by an explicit homotopy, in place of
Corollary 2.4.7.12 and Propositions 5.2.2.6 and 5.2.4.3; in Theorem 4.1.3.1 the right fibration of a
factorisation of `f` has weakly contractible fibres and so a right anodyne section
(`InfinityCat.KanExtensions.isCofinal_of_isContractible_underSlices`), in place of the Cartesian
fibration of Lemma 4.1.3.2; the converse is shown on the fibres of that right fibration by left Kan
extensions along a vertex into small quasicategories of spaces, in place of classifying maps
(Corollary 3.3.2.8), of smooth maps (Proposition 4.1.2.15) and of Proposition 4.1.1.3. Proposition
2.1.2.11 is `SSet.rightAnodyne_of_deformation`; Corollary 4.1.1.10 and Propositions 3.3.1.3 and
4.2.1.5 are not needed, since `C` may be any simplicial set and the slices are taken as they are. -/
theorem kanExtensions_and_cofinality_proved {C D : SSet.{max u (w + 1)}} [D.Quasicategory]
    (f : C ⟶ D) :
    (∀ [C.Quasicategory], (∀ n, Small.{w} (C.obj n)) → (∀ n, Small.{w} (D.obj n)) →
      ∀ (E : SSet.{max u (w + 1)}) [E.Quasicategory],
      InfinityCat.HasSmallColimits.{w} E →
      letI R : (⟨SSet.Fun D E, inferInstance⟩ : SSet.QCat) ⟶ ⟨SSet.Fun C E, inferInstance⟩ :=
        ObjectProperty.homMk ((MonoidalClosed.pre f).app E)
      (∃ L, Nonempty (InfinityCat.Adjunction L R)) ∧
        ∀ L (adj : InfinityCat.Adjunction L R) (F : C ⟶ E) (G : D ⟶ E),
          (SSet.Fun D E).unitHomEquiv (MonoidalClosed.curry' G) =
            L.hom.app _ ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)) →
          IsPointwiseLeftKanExtension f F G (MonoidalClosed.uncurry
              (lift (SSet.const ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)))
                (𝟙 Δ[1]) ≫ adj.unit)) ∧
            (InfinityCat.IsFullyFaithful f →
              (SSet.Edge.mk' (SSet.yonedaEquiv
                (lift (SSet.const ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)))
                  (𝟙 Δ[1]) ≫ adj.unit))).IsEquivalence)) ∧
      (IsCofinalForColimits f ↔
        ∀ d : D _⦋0⦌, SSet.IsContractible (pullback f (sliceUnderVertexForget d))) :=
  ⟨fun {_} hC hD E _ hE ↦ ⟨exists_adjunction_restriction f hC hD hE, fun L adj F G hG ↦ by
      rw [unitHomEquiv_curry', unitHomEquiv_curry'] at hG
      rw [unitHomEquiv_curry']
      have h := isPointwiseLeftKanExtension_unit f hC hD hE adj hG
      exact ⟨h, isEquivalence_unit_of_isFullyFaithful _ h⟩⟩,
    ⟨fun h d ↦ isContractible_underSlices_of_isCofinalForColimits h d,
      isCofinalForColimits_of_isContractible_underSlices f⟩⟩

end InfinityFoundations
