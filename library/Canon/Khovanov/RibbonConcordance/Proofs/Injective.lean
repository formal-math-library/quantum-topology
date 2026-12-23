/-
Ribbon concordances and Khovanov homology: injectivity.
-/
import Canon.Khovanov.RibbonConcordance.Proofs

/-!
# Ribbon concordance maps are injective

A map with a left inverse up to sign is injective, so the left inverse that the reversed ribbon
concordance gives shows that the map of a ribbon concordance is injective and splits.

## Main results

* `KhovanovB.homologyMap_injective_of_isRibbonConcordance_proved`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct

-- the instance that the statements find, ahead of one that the lemmas import
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace KhovanovB

/-- Ribbon concordance maps are injective on Khovanov homology.

Route: as in the source, the map of the reversed concordance is a left inverse up to sign
(`KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved`).  That lemma uses the
functoriality which the source cites (`Canon.LinkCobordism.IsDisorientedValue.eq`) and the local
relations of dotted cobordisms
(`Canon.LinkHomology.deathChains_comp_pointDot_comp_birthChains`,
`Canon.LinkHomology.saddleChains_roundTrip`).  Departure from the source: the description of the
concordance followed by its reverse as a product with spheres tubed on is not used; instead, dots
are pulled back through the births and saddles of a movie (`Knot.isMovieClosed_isPruned`). -/
theorem homologyMap_injective_of_isRibbonConcordance_proved
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    (C : Knot.LinkCobordism L₀ L₁) (hC : C.IsRibbonConcordance) :
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₀) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₁) ∧
    ∀ (D₀ : ClarkMorrisonWalker.DiagramChoice L₀) (D₁ : ClarkMorrisonWalker.DiagramChoice L₁),
    (∃ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m) ∧
      ∀ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m →
        let f := fun i : ℤ =>
          m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
        (∀ m', ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m' →
          (∀ i : ℤ, m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
              f i) ∨
            ∀ i : ℤ, m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
              -f i) ∧
        (∀ i : ℤ, Function.Injective (f i).hom) ∧
        ∀ i j : ℤ, ∃ W,
          Disjoint ((khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j).map
              (f i).hom) W ∧
            (khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j).map
                (f i).hom ⊔ W =
              khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) i j := by
  obtain ⟨huniq, h₀, h₁, h⟩ := reverse_leftInverse_of_isRibbonConcordance_proved so C
    ⟨C, Knot.LinkCobordism.IsotopicB.refl C, hC⟩
  refine ⟨h₀, h₁, fun D₀ D₁ => ?_⟩
  obtain ⟨hex, ⟨m', hm'⟩, _, _, _, _, hall⟩ := h D₀ D₁
  refine ⟨hex, fun m hm => ?_⟩
  obtain ⟨-, -, hinj, hsummand, -⟩ := hall m m' hm hm'
  exact ⟨fun m₂ hm₂ => (huniq C D₀ D₁ m₂ m hm₂ hm).1, hinj, hsummand⟩

end KhovanovB
