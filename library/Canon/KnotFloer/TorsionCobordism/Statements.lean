/-
The torsion order under knot cobordisms and the ribbon distance: statements.
-/
import Canon.Knot.RibbonDistance
import Canon.Knot.SphereCobordism
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology
import Canon.KnotFloer.TorsionOrder

/-!
# The torsion order, knot cobordisms and ribbon distance

* `KnotFloer.torsionOrder_le_max_maxima_add_two_mul_genus`: the bound
  `Ord_v(K) ≤ max (M, Ord_v(K')) + 2 g` for a connected cobordism with `M` maxima.
* `KnotFloer.torsionDistance_le_ribbonDistance`: `d_t(K, K') ≤ d_r(K, K')`, and the bound on the
  torsion orders that follows when they differ; the numbers are those of the minus knot Floer
  homology counted by holomorphic disks.
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion order under knot cobordisms.**  The torsion order of every knot of the 3-sphere
is finite, and if there is a connected oriented knot cobordism of genus `g` from `K` to `K'`
whose height is a Morse function with `M` local maxima, then
`Ord_v(K) ≤ max (M, Ord_v(K')) + 2 g`.

Catalogue: qt-thm-w-torsion-order-of-minus-knot-floer-homology-under
Convention: minus knot Floer homology is minus grid homology modulo two, as in `KnotFloer.torsionOrder`; connected of genus `g` is `Knot.SphereCobordism.HasGenus`, and the maxima are the interior ones, finitely many for a Morse height.
First proved or stated (we believe): Juhász, Miller, Zemke (2019), Knot cobordisms, bridge index, and torsion in Floer homology. -/
theorem torsionOrder_le_max_maxima_add_two_mul_genus :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      torsionOrder K ≠ ⊤) ∧
    ∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (C : Knot.SphereCobordism K K') (g : ℕ), C.HasGenus g → C.IsMorse →
      torsionOrder K ≤ max C.maxima.encard (torsionOrder K') + 2 * (g : ℕ∞) :=
  sorry

/-- **The torsion distance is at most Sarkar's ribbon distance.**  For any two knots of the
3-sphere `d_t(K, K') ≤ d_r(K, K')`; in particular, if their torsion orders differ, the ribbon
distance is at least the larger of the two.

The torsion order and the torsion distance are read from grid homology.  The last two clauses say
that they are those of knot Floer homology, so that both bounds hold for it: there is a module
`HFK⁻(K)` over `F₂[v]`, counted by holomorphic disks, and for every `H` that is `HFK⁻(K)` and every
`H'` that is `HFK⁻(K')` the torsion order of `K` is that of `H`, and `d_t(K, K')` is the least `d`
with `v ^ d • H` isomorphic to `v ^ d • H'`.

Catalogue: qt-thm-w-knot-floer-torsion-order-bounds-sarkar-s-ribbon
Convention: minus knot Floer homology is minus grid homology modulo two, as in `KnotFloer.torsionOrder`, and the last two clauses prove that this gives the numbers of `MixedLemmas.KnotFloer.IsMinusHomology`; ribbon concordances are parametrized and collared, as in `Knot.IsRibbonConcordanceWith`.
First proved or stated (we believe): Juhász, Miller, Zemke (2019), Knot cobordisms, bridge index, and torsion in Floer homology; Ozsváth, Szabó (2004), Holomorphic disks and knot invariants [knot Floer homology]; Rasmussen (2003), Floer homology and knot complements [knot Floer homology, independently]. -/
theorem torsionDistance_le_ribbonDistance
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
              Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H H' :=
  sorry

end KnotFloer
