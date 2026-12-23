/-
The torsion distance is at most the ribbon distance.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.MinusComparison
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonBound
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonEnds
import Canon.KnotFloer.TorsionCobordism.Statements

/-!
# The torsion distance and the ribbon distance

* `KnotFloer.torsionDistance_le_ribbonDistance_proved`: proof of
  `KnotFloer.torsionDistance_le_ribbonDistance`.

The imports of this file contain the field `ZMod 2`, those of the statement only the commutative
ring.  The priorities of instances before the theorem give both the same terms.
-/

open scoped Manifold

namespace KnotFloer

attribute [local instance high] CommRing.toCommSemiring CommRing.toRing AddMonoidAlgebra.ring in
/-- Proof of `KnotFloer.torsionDistance_le_ribbonDistance`.

Route: the source's reduction to one ribbon concordance with `k` saddles and two maps that invert
each other on `v ^ k • HFK⁻` is `torsionDistance_le_ribbonDistance_of_forall`, resting on the
ultrametric inequality `torsionDistance_triangle`.  In place of the cobordism maps of link Floer
homology and their behaviour under tubing and turning a concordance around, which the source
cites, the two maps are built combinatorially: a ribbon concordance gives a movie of plane
diagrams without deaths (`Knot.IsRibbonConcordanceWith.exists_planeMovie`), each birth and saddle
acts on collapsed grid homology of presentations of the levels
(`Grid.Diagram.IsBraidBirth.levelState`, `Grid.Diagram.IsBraidSaddle.levelState`), and
`exists_maps_of_ribbonMovie` with `torsionDistance_le_of_forall_movie` gives the bound.  The
consequence for different torsion orders is `max_torsionOrder_le_torsionDistance`.

The numbers are those of knot Floer homology by `MixedLemmas.KnotFloer.isMinusHomology_iff`: the
homology of `CFK⁻` is minus grid homology.  The filtered complex of a diagram is quasi-isomorphic to
the grid complex
(`HeegaardFloer.gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved`), and
`CFK⁻` is its associated graded complex (`MixedLemmas.KnotFloer.isGradedPart_minusDifferential`); the
source cites the invariance of `HFK⁻`, which is a consequence here. -/
theorem torsionDistance_le_ribbonDistance_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' ≤ Knot.ribbonDistance K K' ∧
      (torsionOrder K ≠ torsionOrder K' →
        max (torsionOrder K) (torsionOrder K') ≤ Knot.ribbonDistance K K') ∧
      (∃ H, MixedLemmas.KnotFloer.IsMinusHomology K H) ∧
      ∀ H H' : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2)),
        MixedLemmas.KnotFloer.IsMinusHomology K H → MixedLemmas.KnotFloer.IsMinusHomology K' H' →
          torsionOrder K =
              Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H ∧
            torsionDistance K K' =
              Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H H' := by
  obtain ⟨hle, hne⟩ := torsionDistance_le_ribbonDistance_of_forall (fun _ _ _ _ h =>
    torsionDistance_le_of_forall_movie
      (fun M _ _ _ _ _ _ _ _ _ _ h0 h1 hD₀ hD₁ heuler hdeath hG hG' =>
        exists_maps_of_ribbonMovie M hdeath heuler h0 h1 hD₀ hD₁ hG hG') h) K K'
  exact ⟨hle, hne, MixedLemmas.KnotFloer.exists_isMinusHomology K, fun _ _ h h' =>
    ⟨MixedLemmas.KnotFloer.torsionOrder_eq_of_isMinusHomology h,
      MixedLemmas.KnotFloer.torsionDistance_eq_of_isMinusHomology h h'⟩⟩

end KnotFloer
