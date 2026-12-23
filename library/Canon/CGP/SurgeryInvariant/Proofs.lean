import Canon.CGP.SurgeryInvariant.Statements
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.SurgeryValueUnique
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.RelativeModular.UnrolledStabilisation

/-!
# The surgery invariant of a compatible triple is well defined: the proof

Renormalised values of the closed expressions of a diagram are values of its graph in space:
a word of slices is drawn by a graph which is moved to the picture of the expression of the word.
So values exist for computable presentations, by cutting at an edge of projective colour, and
agree for two presentations of one triple, as the values of graphs in space do.
-/

universe u

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-- The surgery invariant is well defined, is an invariant of triples up to orientation-preserving
diffeomorphism, and its two constants are not zero.

Route: the published proof (Costantino, Geer and Patureau-Mirand, Theorem 4.7) uses the invariant
of graphs, Kirby's theorem (handle slides and blow-ups join two presentations), the handle-slide
and blow-up lemmas and, where a presentation on the way is not computable, the theorem for
`T`-admissible triples on two added meridians. Here values of expressions are values of graphs in
space (`CGP.figuresHaveValues_of_wordsAreDrawn`, `CGP.wordsAreDrawn`), which isotopies keep
(`Canon.SpaceRibbonGraph.value_eq_of_isIsotopic`) and which do not depend on the edge that is cut
(`Canon.RenormalizedInvariant.isLevelValue_unique`). The blow-up lemma is
`Canon.SpaceRibbonGraph.valueWithLoops_blowUp`, the choice of the Kirby colours
`Canon.SpaceRibbonGraph.valueWithLoops_eq_of_isKirbyColour`. Departure: handle slides, the fusion
lemma behind them and Kirby's theorem for manifolds with graphs are not used. Kirby's theorem is
used for surgeries of the sphere onto itself only (`Canon.SphereSurgery.induction_on_steps`), with
isotopies and twists along unit circles as moves (`Canon.SphereSurgery.compares_of_isIsotopyStep`,
`Canon.SphereSurgery.exists_compares_of_isUnitCircleStep`, giving `Canon.SphereSurgery.hasFormula`),
and two presentations are compared by the dual surgery of the first beside a linking knot in place
of the two meridians (`Canon.ColouredTriple.sum_value_eq_of_dualSurgery`,
`Canon.ColouredTriple.normalizedValue_eq_of_isReadBy`), carried here by
`CGP.IsSurgeryValue.eq_of_hasValue`. Values exist by cutting a word at an edge of projective colour
(`CGP.exists_isRenormalizedValue`); diffeomorphisms of triples carry presentations
(`CGP.IsTripleDiffeomorphism.isSurgeryValue_iff`); `Δ₊` and `Δ₋` are nonzero by their Gauss sums
(`CGP.deltaPlus_ne_zero_of_not_four_dvd`, `CGP.deltaMinus_ne_zero_of_not_four_dvd`). -/
theorem existsUnique_isSurgeryValue_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : IsCompatible r T w) :
    (∀ {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
        (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsComputablePresentation T w Tb φ Λ κ g →
        (∀ α : Fin n → ℂ, (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) →
          ∃ v : ℂ, IsKirbyColouredValue r Λ κ α v) ∧
        ∃! x : ℂ, IsSurgeryValue r T w x) ∧
      (∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
        (T' : RibbonGraphB.InManifold (WeightModuleB r) o')
        (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
        (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'), IsTripleDiffeomorphism f T w T' w' →
        ∀ x : ℂ, IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x) ∧
      deltaPlus r ≠ 0 ∧ deltaMinus r ≠ 0 := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hA := wordsAreDrawn r
  refine ⟨fun {n L} Tb φ Λ κ g h =>
    ⟨fun α hα => exists_isRenormalizedValue hA hr h α hα, ?_⟩,
    fun T' w' f hf x => hf.isSurgeryValue_iff x, deltaPlus_ne_zero_of_not_four_dvd h4,
    deltaMinus_ne_zero_of_not_four_dvd h4⟩
  choose α hα using fun i => QuotientAddGroup.mk_surjective (g (κ i))
  obtain ⟨v, hv⟩ := exists_isRenormalizedValue hA hr h α hα
  exact ⟨_, ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hα, hv, rfl⟩,
    fun y hy => hy.eq_of_hasValue (figuresHaveValues_of_wordsAreDrawn hA)
      ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hα, hv, rfl⟩⟩

end CGP
