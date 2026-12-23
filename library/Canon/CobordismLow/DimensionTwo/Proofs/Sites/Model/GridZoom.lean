import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.MovingGrid

/-!
# Moving intervals zoomed about moving times

Intervals moving with a parameter are zoomed about a time in each direction by a positive factor,
both moving with a parameter over the first.

## Main definitions

* `CobordismLow.MovingGrid.zoom`: the zoomed intervals.

## Main results

* `CobordismLow.MovingGrid.mem_Icc_zoom_iff`, `zoom_span_bounds`.
-/

open Set

namespace CobordismLow.MovingGrid

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {n : ℕ} {k : Fin n → ℕ}
  (D : MovingGrid P k) (π : C(Q, P)) (c Λ : Fin n → C(Q, ℝ)) (hΛ : ∀ r q, 0 < Λ r q)

/-- The intervals zoomed about the times `c` by the factors `Λ`. -/
def zoom : MovingGrid Q k where
  lo r j := ⟨fun q ↦ c r q + Λ r q * (D.lo r j (π q) - c r q), by fun_prop⟩
  hi r j := ⟨fun q ↦ c r q + Λ r q * (D.hi r j (π q) - c r q), by fun_prop⟩
  lo_lt_hi r j q := add_lt_add_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (D.lo_lt_hi r j (π q)) _) (hΛ r q)) _
  monotone_lo r q _ _ h := add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (D.monotone_lo r (π q) h) _) (hΛ r q).le) _
  monotone_hi r q _ _ h := add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (D.monotone_hi r (π q) h) _) (hΛ r q).le) _

variable {D π c Λ hΛ}

/-- A time is in a zoomed interval when the time zoomed back is in the interval. -/
theorem mem_Icc_zoom_iff {r : Fin n} {j : Fin (k r + 1)} {q : Q} {z : ℝ} :
    z ∈ Icc ((D.zoom π c Λ hΛ).lo r j q) ((D.zoom π c Λ hΛ).hi r j q) ↔
      c r q + (z - c r q) / Λ r q ∈ Icc (D.lo r j (π q)) (D.hi r j (π q)) := by
  simp only [zoom, ContinuousMap.coe_mk, mem_Icc, ← sub_le_iff_le_add', ← le_sub_iff_add_le',
    le_div_iff₀ (hΛ r q), div_le_iff₀ (hΛ r q), mul_comm _ (Λ r q)]

/-- A factor at most one keeps the zoomed outer ends inside the outer ends, when the time is
between these. -/
theorem zoom_span_bounds {r : Fin n} {q : Q}
    (hc : c r q ∈ Icc (D.lo r 0 (π q)) (D.hi r (Fin.last _) (π q))) (hle : Λ r q ≤ 1) :
    D.lo r 0 (π q) ≤ (D.zoom π c Λ hΛ).lo r 0 q ∧
      (D.zoom π c Λ hΛ).hi r (Fin.last _) q ≤ D.hi r (Fin.last _) (π q) := by
  simp only [zoom, ContinuousMap.coe_mk]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hc.1)]
  · nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hc.2)]

end CobordismLow.MovingGrid
