import Canon.CobordismSingularities.Datum

/-!
# The points of the strata of links

A link is recorded as a cylinder over one of its slices, a manifold with singularities in
`ℝ^∞`.  This file names the strata of that manifold, as sets of labelled points.

## Main definitions

* `CobordismSingularities.SingularityDatum.linkPoints X i x j`: the stratum of codimension `j` of
  the link at the label `x` of codimension `i + 1`, with the labels of its points.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n k : ℕ}

/-- The points of the stratum of codimension `j` of the link `E_x` at a label `x` of codimension
`i + 1`, with their labels: the places in `ℝ^∞` of the points of that stratum of the cylinder
over `E_x`, each with the label of the point.

See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: the link is a cylinder over E_x in the times that are not looped and lies at 1/2 in the looped ones, so a point of E_x is a place in ℝ^∞; the coordinates are those of length i. -/
def SingularityDatum.linkPoints (X : SingularityDatum n k) (i : Fin k) (x : X.Label i.succ)
    (j : Fin ((i : ℕ) + 1)) :
    Set ((ℕ → ℝ) × X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))) :=
  (fun z => (z.1.1.1, z.2.proj.ofTopology)) '' X.link i x j

end CobordismSingularities
