import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra

/-!
# The times of the direction of a link

The times of a vector over a cone with radial component `b` and components `v` in the stratum are
those filled by the frame vector with first coordinates `v` and last coordinate `b`.

## Main results

* `CobordismSingularities.Collar.linkDirection_eq_slots`: the two agree.
-/

noncomputable section

namespace CobordismSingularities.Collar

/-- The times of a vector over a cone, written with the frame of a product. -/
theorem linkDirection_eq_slots (n c : ℕ) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (c + 1)))) :
    linkDirection n c b v = slots c (withLast v b) := by
  funext d
  have hd := d.isLt
  simp only [linkDirection, slots]
  by_cases h : c < (d : ℕ)
  · rw [dif_pos h, if_neg (by omega), dif_pos ⟨h, by omega⟩]
    exact (withLast_castSucc v b _).symm
  · rw [dif_neg h]
    by_cases h' : (d : ℕ) = c
    · rw [if_pos h', if_pos h', withLast_last]
    · rw [if_neg h', if_neg h', dif_neg (by omega)]

end CobordismSingularities.Collar
