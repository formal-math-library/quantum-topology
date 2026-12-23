/-
Knots of the three-sphere of genus zero.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Other.Proofs.Lemmas.Knot.GenusZero

/-!
# Knots of genus zero

## Main results

* `Knot.isotopicB_unknot_toSphere_of_genus_eq_zero`: a knot of the three-sphere of genus zero is
  the unknot.
-/

noncomputable section

open Metric
open scoped Manifold

namespace Knot

/-- A knot of the 3-sphere of genus zero is the unknot. -/
theorem isotopicB_unknot_toSphere_of_genus_eq_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : genus K = 0) :
    K.IsotopicB unknot.toSphere := by
  obtain ⟨k, hk, -⟩ := K.exists_knot_areAmbientIsotopic_carrier
  exact hk.trans (Link.isUnknot_toPeriodOne_iff.1
    ((Canon.Knot.hasSeifertGenus_zero_iff k.toPeriodOneKnot).1
      ((Link.hasSeifertGenus_iff_genus_of_isotopicB hk).2 h.symm))).toSphere

end Knot
