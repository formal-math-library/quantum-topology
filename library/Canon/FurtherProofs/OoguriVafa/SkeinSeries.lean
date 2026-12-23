/-
Formal series with coefficients in the completed skein of the solid torus.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding

/-!
# Formal series over the skein of the solid torus

The skein-valued counts of curves with boundary on a solid torus make one formal series: the degree
of a curve is the exponent of a variable `Q`, and its boundary gives an element of the skein.

## Main definition

* `FurtherProofs.OoguriVafa.skeinSeries`: the space of these series.
-/

open SkeinCount

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The **space of formal series** `∑ Q ^ d Z d` with coefficients in the skein of a solid torus `L`,
to which the partition function of `L` belongs.  Here `d ≥ 0` is the degree of the curves with
boundary on `L`, the class in `H₂(X) = ℤ` that a splitting of `H₂(X, L)` gives them.  A coefficient
is listed by its parts: `Z d k` lies in the part of winding number `k` of the completed skein, and
comes from the curves whose boundary winds `k` times around `L`.

See more: ekholm-shende-skeins-branes p.15
See more: ekholm-shende-skeins-branes p.16
See more: standard textbooks
Convention: only for a solid torus `L` and `H₂(X) = ℤ`, as on p.16; p.15 has any brane, and a variable for each class in `H₂(X, L)`. The skein is completed: a coefficient is a Laurent series in `z`, and may have parts of all winding numbers. -/
def skeinSeries : Set (ℤ → ℤ → CompletedSkein Homfly.Annulus.region) :=
  {Z | ∀ d k, Z d k ∈ windingPart k ∧ (d < 0 → Z d k = 0)}

end FurtherProofs.OoguriVafa
