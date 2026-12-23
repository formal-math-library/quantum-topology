/-
The torsion distance of two knots is at most their ribbon distance: statement.
-/
import Canon.Knot.RibbonDistance
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology
import Canon.KnotFloer.TorsionOrder

/-!
# The torsion distance and the ribbon distance

* `FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance`: `d_t(K, K') ≤ d_r(K, K')` for
  all knots of the 3-sphere.
-/

open scoped Manifold

namespace FurtherTheorems.TorsionDistance

open KnotFloer MixedLemmas.KnotFloer

/-- **The torsion distance bounds the ribbon distance.**  Let `K` and `K'` be knots of the
3-sphere.

* There is a module `HFK⁻(K)` over `F₂[v]`, the minus knot Floer homology counted by holomorphic
  disks, and whichever modules `H` and `H'` are taken for `HFK⁻(K)` and `HFK⁻(K')`, the torsion
  distance `d_t(K, K')` is the least `d` for which `v ^ d • H` and `v ^ d • H'` are isomorphic.
* Such a `d` exists: `d_t(K, K')` is finite.
* It is at most Sarkar's ribbon distance: `d_t(K, K') ≤ d_r(K, K')`.

Catalogue: qt-thm-w-part-knot-floer-torsion-bridge-index-1
First proved or stated (we believe): Juhász, Miller, Zemke (2019), Knot cobordisms, bridge index, and torsion in Floer homology. -/
theorem torsionDistance_le_ribbonDistance
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ H, IsMinusHomology K H) ∧
      (∀ H H' : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2)),
        IsMinusHomology K H → IsMinusHomology K' H' →
          torsionDistance K K' =
            Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H H') ∧
      torsionDistance K K' ≠ ⊤ ∧ torsionDistance K K' ≤ Knot.ribbonDistance K K' :=
  sorry

end FurtherTheorems.TorsionDistance
