import Canon.Kontsevich.LoopExpansion.Proofs.NullType.AnyShape
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Lemmas.StatementNotions.SphereLogIntegral.Representatives

/-!
# Proof: the null-move behaviour of the loop parts

The logarithm is additive under connected sum.  Disjoint null claspers split into null Y-graphs.
The knot and the cores of the states of these form framed links of the sphere whose marked values in
the maps `ι_n` are, by the surgery formula, non-zero multiples of the integrals of the knots after
the surgeries, and whose alternating sums over the states lie deep in the Euler filtration.

## Main results

* `Kontsevich.loopPart_additive_nullType_proved`
-/

open scoped Manifold
open Metric Jacobi

noncomputable section

namespace Kontsevich

-- As in the statement, the ring is that of open diagrams; the product of diagrams on any skeleton
-- comes last.
attribute [local instance 10] Jacobi.TangleSpace.stackRing in
/-- **Null-move behaviour of the loop parts**, proved.

Route: the results behind the published corollary are these.
(1) The logarithm of the normalised integral is additive under connected sum in the sphere:
`StatementNotions.sphereLogIntegral_eq_add_of_isSphereConnectedSum`, from the same fact in `ℝ³`,
`Kontsevich.openLogIntegral_add_of_isConnectedSum`.
(2) Surgery on null claspers is surgery on groups of null Y-graphs, one group for each clasper:
`FurtherNotions.NullFission.exists_yGraphs`.  Surgery on these is surgery on links of six components
each, with a linking matrix of non-zero determinant and without linking with the knot:
`SkeinStructure.NullType.exists_stateLinks`.
(3) The integral of the knot after the surgery from that of the link:
`SkeinStructure.NullType.exists_scalar_isSphereValue`.
(4) The alternating sum over the states of `m` Y-graphs has Euler degree at least `m`:
`SkeinStructure.NullType.sum_stateValues_mem_eulerFiltration`; so has the one over the unions of `m`
groups of them, `FurtherNotions.NullFission.sum_biUnion_mem`.  The scalars are removed by
`SkeinStructure.NullType.sum_finalFramedIntegral_mem_eulerFiltration`.
(5) The parts with `n + 1` loops of the logarithms then have alternating sum zero, as connected
graphs with `n + 1` loops have Euler degree `2 n`:
`SkeinStructure.LoopExpansion.sum_loopPart_openLogIntegral_eq_zero`.
The knots after the surgeries are read on Morse knots of `ℝ³`
(`StatementNotions.exists_isMorse_sphereLogIntegral_eq`).
Departures: in (3) the maps `ι_n` with the knot kept replace the Århus integral of the link, and
their invariance under band slides of the knot replaces Kirby calculus for the knot; that the
scalar of the cores is non-zero is taken from `Aarhus.isOmega_integral`; in (4) the trivial states
of the claspers differ from the active ones in windows of crossings, so the alternation runs over
the claspers instead of their arms and no hairy struts are needed.
Catalogue: qt-thm-w-null-move-behaviour-of-the-loop-parts-of-the-kon -/
theorem loopPart_additive_nullType_proved (n : ℕ) :
    (∀ K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsSphereConnectedSum K₁ K₂ K →
        loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K) =
          loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K₁) +
            loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K₂)) ∧
      FurtherNotions.IsLoopFiniteType (fun _ => Manifold.sphereOrientation 3)
        (fun K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 => K) (2 * n)
        fun K => loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K) := by
  choose k hM hk hv using StatementNotions.exists_isMorse_sphereLogIntegral_eq
  refine ⟨fun K₁ K₂ K h => by
    rw [StatementNotions.sphereLogIntegral_eq_add_of_isSphereConnectedSum h, map_add],
    fun K G y hG hd hy => ?_⟩
  simp only [hv, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine SkeinStructure.NullType.sum_loopPart_eq_zero_of_isNullClasper (fun i => (hG i).2) hd
    (fun I => hM (y I)) fun I => ?_
  obtain ⟨U, κ, f, ν, K₁, h₁, h₂, h₃, h₄, h₅⟩ := hy I
  exact ⟨U, κ, f, ν, K₁, h₁, h₂, h₃, h₄, h₅.trans (hk (y I))⟩

end Kontsevich

end
