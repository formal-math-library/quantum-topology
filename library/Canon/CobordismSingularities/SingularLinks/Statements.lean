import Canon.CobordismSingularities.LinkPoints

/-!
# Data whose links are themselves singular

In length two a link is a one-dimensional manifold that may have points of codimension one, each
with a link of its own.  There are such data with any positive number of these points.
-/

namespace CobordismSingularities

/-- **A datum whose link is itself singular.**  In every dimension `n + 2 ≥ 2` and for every
`r ≥ 1` there is a framed singularity datum of length two with a label `x` of codimension two
whose link, a one-dimensional manifold with singularities of the shorter datum, has a non-empty
stratum of codimension zero and exactly `r` points of codimension one, at each of which the link
of its label is non-empty.  The case `r = 1` gives in particular one whose link has both strata
non-empty.

Catalogue: qt-thm-w-test-singular-links-exist

See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: the source's n ≥ 2 is n + 2; the points of the strata of a link are `SingularityDatum.linkPoints`, each with its label. -/
theorem exists_singular_link (n r : ℕ) (hr : 1 ≤ r) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2)),
      (X.linkPoints (1 : Fin 2) x (0 : Fin 2)).Nonempty ∧
      (X.linkPoints (1 : Fin 2) x (1 : Fin 2)).encard = r ∧
      ∀ p ∈ X.linkPoints (1 : Fin 2) x (1 : Fin 2),
        (X.linkPoints (0 : Fin 2) p.2 (0 : Fin 1)).Nonempty :=
  sorry

end CobordismSingularities
