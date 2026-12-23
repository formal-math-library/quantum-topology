/-
The induced map on the class of a finite chain.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass

/-!
# The class of the image of a chain

Continuous maps of pairs carry the relative class of a finite chain to that of the pushed chain.

## Main results

* `AlgebraicTopology.map_relChainClass`
-/

open CategoryTheory Limits Set

noncomputable section

namespace AlgebraicTopology

/-- The map induced by a continuous map sends the class of a chain to the class of its image. -/
theorem map_relChainClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
    {T : Set Y} (f : C(X, Y)) (hf : MapsTo f S T) {n : ℕ} {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) :
    (relativeHomology.map ℤ f (subset_univ S) (subset_univ T) (mapsTo_univ f univ) hf n).hom
        (relChainClass S n z) = relChainClass T n (singularChainPush n f z) := by
  have h1 := relativeHomology.map_cycleClass ℤ (subset_univ S) n f (subset_univ T)
    (mapsTo_univ f univ) hf
    (((singularChainMap ℤ (toUniv X)).f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm z))
    (isCycle_toRelativeChain hz)
  refine h1.trans (congrArg (cycleClass ℤ (relativeChainComplex ℤ univ T (subset_univ T)) n) ?_)
  rw [toRelativeChain_apply]
  congr 1
  have h2 : (singularChainLinearEquivFinsupp ℤ Y n).symm (singularChainPush n f z) =
      ((singularChainMap ℤ f).f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm z) :=
    singularChainLinearEquivFinsupp_symm_lmapDomain f n z
  rw [h2]
  have h3 : singularChainMap ℤ (toUniv X) ≫
      singularChainMap ℤ (restrictPair f (mapsTo_univ f univ)) =
        singularChainMap ℤ f ≫ singularChainMap ℤ (toUniv Y) := by
    rw [← singularChainMap_comp, ← singularChainMap_comp]
    rfl
  exact congrArg (fun g => (g.f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm z)) h3

end AlgebraicTopology
