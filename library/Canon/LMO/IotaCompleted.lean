import Canon.LMO.Iota
import Canon.Lemmas.LMO.Iota
import Canon.Jacobi.Truncation
import Canon.ChordDiagram.CompletedSpace

/-!
# The map `ι_n` on formal series of chord diagrams

The map `ι_n` of Le, Murakami and Ohtsuki replaces every circle of a chord diagram by the element
`T_m^n`, where `m` is the number of feet of chords on the circle. It is homogeneous: a chord
diagram with `d` chords on `k` circles goes to a combination of trivalent graphs with `2d - 2nk`
trivalent vertices, and to zero when `d < nk`. So it extends, term by term, to the formal series:
the source uses the same symbol `ι_n` for the map from the completed space of chord diagrams on
`k` circles to the completed algebra of trivalent graphs.

## Main definitions

* `LMO.iotaCompleted n k`: the map `ι_n` on the formal series of chord diagrams on `k` circles.
-/

noncomputable section

namespace LMO

open Jacobi

/-- The map `ι_n` of Le, Murakami and Ohtsuki on the degree completions: the linear map from the
formal series of chord diagrams on `k` oriented circles to the formal series of trivalent graphs,
both with complex coefficients, that extends the map `ι_n` on chord diagrams. On a chord diagram
`ι_n` replaces each circle, with `m` feet of chords on it, by the element `T_m^n`, whose legs
are joined to the chords at these feet in the order of the circle.

The map `ι_n` sends a chord diagram with `d` chords on `k` circles to a combination of graphs
with `2d - 2nk` trivalent vertices, and to zero when `d < nk`, a circle with fewer than `2n` feet
being replaced by zero. So the image of a series `z = z₀ + z₁ + z₂ + ⋯`, where `z_d` is the term
with `d` chords, is the series of graphs whose term of degree `e`, the term with `2e` trivalent
vertices, is `ι_n (z_{nk + e})`. On a series with finitely many terms this is `ι_n` of their sum,
and each term of the image depends on one term of the series: the extension is the continuous
one.

See more: le-murakami-ohtsuki p.19
See more: le-murakami-ohtsuki p.19
Convention: `n = 0`, outside the source, is allowed (same formula); as in `LMO.iota`, a trivial dashed circle that arises (the source's diagrams have none) is removed by the relation `O_n`, dashed circle = `-2n` (p.23); the image's term of degree `e` (`2e` vertices) is `ι_n` of the term with `nk + e` chords. -/
def iotaCompleted (n k : ℕ) : ChordDiagram.Space.Completed ℂ k →ₗ[ℂ] Space.Completed ℂ where
  toFun z :=
    ⟨PowerSeries.mk fun e => iota ℂ n k (z (n * k + e)), fun e => by
      rw [PowerSeries.coeff_mk]
      have he := iota_mem_trivalentPart ℂ (-2 * (n : ℂ)) n k (z (n * k + e)).2
      have h2 : 2 * (n * k + e) - 2 * n * k = 2 * e := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_sub_cancel_left]
      rwa [h2] at he⟩
  map_add' z z' := Subtype.ext <| PowerSeries.ext fun e => by
    simp only [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk]
    exact map_add _ _ _
  map_smul' r z := Subtype.ext <| PowerSeries.ext fun e => by
    simp only [Subalgebra.coe_smul, PowerSeries.coeff_mk, RingHom.id_apply,
      PowerSeries.coeff_smul]
    exact map_smul _ _ _

end LMO

end
