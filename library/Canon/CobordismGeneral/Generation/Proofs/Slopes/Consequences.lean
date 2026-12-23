import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists

/-!
# What the slope condition at a birth gives

At a birth with the slope condition the last row rises along the kernel as the cubic term does, and
the Hessian is positive where the rows and the untimed framing rows vanish.

## Main results

* `CobordismGeneral.CriticalData.IsBirthSlope.rising`, `hessian_pos_of_timed`.
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.CriticalData

open Generation

variable {n j k : ℕ} {J : CriticalData (n + 1)} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {u v : Coord (n + 1)}

namespace IsBirthSlope

variable (h : J.IsBirthSlope j) (hj : j ≤ n) (hn : 0 < n)
  (hP : IsNegativeProjection J.hessianMatrix (j + 1) P) (hPv : P *ᵥ v = v) (hv : v ⬝ᵥ v = 1)
  (hker : ∀ w, J.hessian v w = 0)
include h hj hn hP hPv hv hker

/-- The last row rises along the kernel as the cubic term does. -/
theorem rising : 0 < J.slope v (rowDir (Fin.last j)) * J.cubic v :=
  (h hj hn P v hP hPv hv hker).2

/-- Where the rows and the untimed framing rows vanish the Hessian is positive. -/
theorem hessian_pos_of_timed (hu : u ≠ 0)
    (h0 : ∀ i : Fin (j + 1), j + 1 ≤ n + i → J.slope u (rowDir i) = 0)
    (ht : J.IsTimed hj P u) : 0 < J.hessian u u := by
  by_contra hle
  refine ((h hj hn P v hP hPv hv hker).1 u hu (not_lt.1 hle) ht).ne' ?_
  simp only [birthPairing]
  rw [h0 (Fin.last j) (by simp only [Fin.val_last]; omega), zero_mul, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : j + 1 ≤ n + i
  · rw [h0 i.castSucc (by simpa using hi), zero_mul]
  · have h1 : P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u = 0 := by
      simpa using ht i.castSucc (by simpa using not_le.1 hi)
    rw [h1, mul_zero]

end IsBirthSlope

end CobordismGeneral.CriticalData
