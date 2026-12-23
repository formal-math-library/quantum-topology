import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil

noncomputable section

namespace ComplexStructureDiscontinuous

/-- `ℂ` is a real plane. -/
local instance factFinrankComplex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- The orientation of the constant family `ℂ` over `ℝ` that is the standard one at `x ≥ 0` and
its opposite at `x < 0`. -/
def flipOrientation (x : ℝ) : Orientation ℝ ℂ (Fin 2) :=
  if 0 ≤ x then Complex.orientation else -Complex.orientation

/-- The instance: the rotation `J` of the family with the jumping orientation sends `1` to `i`
at `x ≥ 0` and to `-i` at `x < 0`. -/
theorem rightAngleRotation_flip_one (x : ℝ) :
    Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation x 1 =
      if 0 ≤ x then Complex.I else -Complex.I := by
  unfold Bundle.rightAngleRotation flipOrientation
  split_ifs
  · rw [Complex.rightAngleRotation, mul_one]
  · rw [Orientation.rightAngleRotation_neg_orientation, Complex.rightAngleRotation, mul_one]

/-- The instance, for the complex structure: at `x = -1`, where the orientation is the opposite
of the standard one, `i • 1 = -i`. -/
theorem complexStructure_flip_I_smul_one :
    @HSMul.hSMul ℂ ℂ ℂ (@instHSMul ℂ ℂ (Bundle.complexStructure (V := fun _ : ℝ => ℂ)
      flipOrientation (-1)).toSMul) Complex.I 1 = -Complex.I := by
  change Complex.I.re • (1 : ℂ) + Complex.I.im •
    Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation (-1) 1 = -Complex.I
  rw [rightAngleRotation_flip_one]
  norm_num

/-- At `x = 1`, where the orientation is the standard one, the complex structure of the same family
has `i • 1 = i`, the value of the printed construction on that fibre. -/
theorem complexStructure_flip_I_smul_one_pos :
    @HSMul.hSMul ℂ ℂ ℂ (@instHSMul ℂ ℂ (Bundle.complexStructure (V := fun _ : ℝ => ℂ)
      flipOrientation 1).toSMul) Complex.I 1 = Complex.I := by
  change Complex.I.re • (1 : ℂ) + Complex.I.im •
    Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation 1 1 = Complex.I
  rw [rightAngleRotation_flip_one]
  norm_num

/-- The source's assumption fails at that family: the orientation is not locally constant at
`0` (on the trivial family a continuous orientation is locally constant). -/
theorem not_eventually_flipOrientation_eq :
    ¬ ∀ᶠ y in nhds (0 : ℝ), flipOrientation y = flipOrientation 0 := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hy := hball (y := -(ε / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have hneg : ¬ (0 : ℝ) ≤ -(ε / 2) := not_le.mpr (by linarith)
  rw [flipOrientation, flipOrientation, if_neg hneg, if_pos le_rfl] at hy
  exact Module.Ray.ne_neg_self _ hy.symm

/-- The source's assumption fails at that family, read on `J`: the map `x ↦ J_x 1` from `ℝ` to
`ℂ` is not continuous (its imaginary part takes the values `-1` and `1` and never `0`). -/
theorem not_continuous_rightAngleRotation_flip_one :
    ¬ Continuous (fun x : ℝ =>
      Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation x 1) := by
  intro hc
  have hf : Continuous (fun x : ℝ =>
      (Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation x 1).im) :=
    Complex.continuous_im.comp hc
  have hivt := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hf.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc
      (Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation (-1) 1).im
      (Bundle.rightAngleRotation (V := fun _ : ℝ => ℂ) flipOrientation 0 1).im := by
    rw [rightAngleRotation_flip_one, rightAngleRotation_flip_one]
    norm_num
  obtain ⟨c, -, hc0⟩ := hivt h0
  simp only [rightAngleRotation_flip_one] at hc0
  split_ifs at hc0 <;> simp at hc0

end ComplexStructureDiscontinuous
