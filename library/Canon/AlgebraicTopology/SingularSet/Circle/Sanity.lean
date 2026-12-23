import Canon.AlgebraicTopology.SingularSet.Circle

open CategoryTheory Simplicial

noncomputable section

namespace CircleSanity

/-- The half point `1/2 ∈ [0, 1]`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point with barycentric coordinates `(1 - t, t)` goes to `t`, so the path along the edge runs
once round the circle in the positive direction. -/
theorem fundamentalSimplex_apply (p : stdSimplex ℝ (Fin 2)) :
    UnitAddCircle.fundamentalSimplex p = ((p 1 : ℝ) : UnitAddCircle) :=
  rfl

/-- The fundamental simplex is a loop: its two vertices go to the same point of `S¹`. -/
theorem fundamentalSimplex_vertices :
    UnitAddCircle.fundamentalSimplex (stdSimplexHomeomorphUnitInterval.symm 0) =
      UnitAddCircle.fundamentalSimplex (stdSimplexHomeomorphUnitInterval.symm 1) := by
  simp [UnitAddCircle.fundamentalSimplex, AddCircle.coe_period]

/-- The fundamental simplex winds once: its midpoint is not the base point. -/
theorem fundamentalSimplex_half_ne :
    UnitAddCircle.fundamentalSimplex (stdSimplexHomeomorphUnitInterval.symm half) ≠
      UnitAddCircle.fundamentalSimplex (stdSimplexHomeomorphUnitInterval.symm 0) := by
  intro h
  have h' : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa [UnitAddCircle.fundamentalSimplex, half] using h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h'
  have : (2 * k : ℝ) = 1 := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  norm_cast at this
  omega

/-- The fundamental cycle is the singular simplex of the fundamental loop, not a constant one. -/
theorem fundamentalCycle_apply_ne :
    TopCat.toSSetObjEquiv _ _ UnitAddCircle.fundamentalCycle
        (stdSimplexHomeomorphUnitInterval.symm half) ≠
      TopCat.toSSetObjEquiv _ _ UnitAddCircle.fundamentalCycle
        (stdSimplexHomeomorphUnitInterval.symm 0) := by
  simpa [UnitAddCircle.fundamentalCycle] using fundamentalSimplex_half_ne

end CircleSanity
