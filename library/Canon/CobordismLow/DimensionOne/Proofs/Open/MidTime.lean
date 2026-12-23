import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# The middle times of a family of intervals

The middle of an interval which moves with a parameter is continuous in the parameter, lies inside
the interval and grows with its number.

## Main definitions

* `Canon.Bordism.IntervalFamily.midTime`: the middle of an interval.
-/

open Set

namespace Canon.Bordism.IntervalFamily

variable {k l : ℕ} (I : IntervalFamily k l)

/-- The middle of an interval of a family. -/
noncomputable def midTime (i : Fin (k + 1)) (s : TopologicalSimplex l) : ℝ :=
  (I.lo i s + I.hi i s) / 2

theorem continuous_midTime (i : Fin (k + 1)) : Continuous (I.midTime i) := by
  have h₁ := I.continuous_lo i
  have h₂ := I.continuous_hi i
  unfold midTime
  fun_prop

theorem monotone_midTime (s : TopologicalSimplex l) : Monotone fun i ↦ I.midTime i s :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (add_le_add (I.monotone_lo s h) (I.monotone_hi s h))
    zero_le_two

theorem midTime_mem_Ioo (i : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.midTime i s ∈ Ioo (I.lo i s) (I.hi i s) :=
  ⟨left_lt_add_div_two.2 (I.lo_lt_hi i s), add_div_two_lt_right.2 (I.lo_lt_hi i s)⟩

end Canon.Bordism.IntervalFamily
