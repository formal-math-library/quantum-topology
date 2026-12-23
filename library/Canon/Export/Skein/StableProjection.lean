/-
The canonical projections of stable Temperley–Lieb tangles.
-/
import Canon.Export.Skein.StableTangle
import Canon.QuantumGroup.QNumber

/-!
# Projections of stable tangles

Wenzl's recursion, run inside the algebra of stable tangles with the shifted turnbacks, gives a
sequence of projections.

## Main definitions

* `Export.stableProjection k q`: the sequence of projections, at the loop value `-[2]`.
-/

open TemperleyLiebB

noncomputable section

namespace Export

universe u

variable (k : Type u) [CommRing k]

/-- The **canonical projections** `p 0, p 1, …` of stable tangles for the parameter `q`, built
recursively from the strand shift: `p 0 = 1` and
`p (n + 1) = p n + [n] / [n + 1] • (p n * sh ^ (n - 1) e * p n)`, where `sh` is the shift, `e` the
turnback on the first two strands and `[n]` the quantum integer at `q`.  So `p 1 = 1`, and `e` is
shifted to the last two of `n + 1` strands.  The loop value is fixed by `q`: the tangles are those
of loop value `-[2] = -(q + q⁻¹)`.

See more: costantino-le-stated-skein p.26
Convention: the figure's recursion among stable tangles, so no strand is added on the right; `p 0 = 1`, below the source's range; `q` is the source's `q²`, so its loop value is minus the quantum integer 2; the quotient is `0` when the quantum integer `n + 1` is no unit, excluded by localising. -/
def stableProjection (q : kˣ) : ℕ → StableTangle k (-QuantumGroup.qInt q 2)
  | 0 => 1
  | n + 1 => stableProjection q n +
      (QuantumGroup.qInt q n * Ring.inverse (QuantumGroup.qInt q (n + 1 : ℕ))) •
        (stableProjection q n *
          (StableTangle.shift k (-QuantumGroup.qInt q 2))^[n - 1]
            (StableTangle.of k (-QuantumGroup.qInt q 2) 2
              (TL.gen k (-QuantumGroup.qInt q 2) 0 (Nat.lt_succ_self 1))) *
          stableProjection q n)

end Export
