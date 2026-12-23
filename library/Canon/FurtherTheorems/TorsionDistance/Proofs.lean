/-
The torsion distance of two knots is at most their ribbon distance: proof.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.Finite
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonDistance
import Canon.Lemmas.KnotFloer.TorsionDistanceUnknot
import Canon.FurtherTheorems.TorsionDistance.Statements

/-!
# The torsion distance and the ribbon distance

* `FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance_proved`: proof of
  `FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance`.

The imports of this file contain the field `ZMod 2`, those of the statement only the commutative
ring.  The priorities of instances before the theorem give both the same terms.
-/

open scoped Manifold

namespace FurtherTheorems.TorsionDistance

open KnotFloer MixedLemmas.KnotFloer

/-- **The torsion distance of two knots is at most the larger of their torsion orders**, which are
their distances from the unknot. -/
theorem torsionDistance_le_max
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' ≤ max (torsionOrder K) (torsionOrder K') := by
  refine (torsionDistance_triangle K Knot.unknot.toSphere K').trans_eq ?_
  rw [torsionDistance_comm Knot.unknot.toSphere, torsionDistance_unknot_eq_torsionOrder,
    torsionDistance_unknot_eq_torsionOrder]

/-- The torsion distance of two knots is finite, as their torsion orders are. -/
theorem torsionDistance_ne_top
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' ≠ ⊤ :=
  ne_top_of_le_ne_top (max_ne_top (torsionOrder_ne_top K) (torsionOrder_ne_top K'))
    (torsionDistance_le_max K K')

attribute [local instance high] CommRing.toCommSemiring CommRing.toRing AddMonoidAlgebra.ring in
/-- Proof of `FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance`.

Route: the bound and the comparison with the module counted by holomorphic disks are clauses of
`KnotFloer.torsionDistance_le_ribbonDistance_proved`, whose docstring names the lemma for each
step of the source's proof: the reduction to one ribbon concordance and the two maps that invert
each other on `v ^ k • HFK⁻`, built from a movie of plane diagrams in place of the cobordism maps
of link Floer homology.  That the distance is finite is `torsionDistance_ne_top`. -/
theorem torsionDistance_le_ribbonDistance_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ H, IsMinusHomology K H) ∧
      (∀ H H' : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2)),
        IsMinusHomology K H → IsMinusHomology K' H' →
          torsionDistance K K' =
            Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H H') ∧
      torsionDistance K K' ≠ ⊤ ∧ torsionDistance K K' ≤ Knot.ribbonDistance K K' :=
  have ⟨hle, _, hex, h⟩ := KnotFloer.torsionDistance_le_ribbonDistance_proved K K'
  ⟨hex, fun H H' hH hH' => (h H H' hH hH').2, torsionDistance_ne_top K K', hle⟩

end FurtherTheorems.TorsionDistance
