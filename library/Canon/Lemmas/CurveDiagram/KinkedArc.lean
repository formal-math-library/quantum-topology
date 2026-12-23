/-
The kinked arc in the plane with one marked point.
-/
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# The kinked arc

The plane `ℂ` with the marked point `2`. The kinked curve `s ↦ exp (2πis) + exp (2πis) ^ 2` of
`Canon.Lemmas.CurveDiagram.PuncturedPlane`, a limaçon, leaves the point `2` at `s = 0` and is
back there at `s = 1`. In between it avoids `2` and passes twice through `-1`, at `s = 1 / 3`
and at `s = 2 / 3`.

* `CurveDiagram.kinkedArc` : the kinked curve run over `[0, 1]`, a curve diagram with one arc,
  both ends at the marked point.
* `CurveDiagram.cross_kinkedArc` : its one crossing is `-1`.
* `CurveDiagram.path_kinkedArc_eq_neg_one_iff` : the arc lies over the crossing at the
  parameters `1 / 3` and `2 / 3` only.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- Two points with the same parameter of the parameter space of a diagram with one arc and no
loop are equal. -/
theorem eq_of_snd_eq_of_arc (a b : (Fin 1 ⊕ Fin 0) × ℝ) (h : a.2 = b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  swap
  · exact j.elim0
  obtain rfl := Subsingleton.elim i j
  change s = t at h
  rw [h]

/-- The interior parameters of a diagram with one arc and no loop lie in `(0, 1)`. -/
theorem mem_Ioo_of_mem_openDom_of_arc (a : (Fin 1 ⊕ Fin 0) × ℝ) (h : a.2 ∈ openDom a.1) :
    a.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨i | i, s⟩ := a
  · exact h
  · exact i.elim0

/-- The kinked curve starts at `2`. -/
theorem kinkedCurve_curve_zero : kinkedCurve.curve 0 = 2 := by
  simp only [kinkedCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow]
  norm_num

/-- The kinked curve is back at `2` after one period. -/
theorem kinkedCurve_curve_one : kinkedCurve.curve 1 = 2 := by
  have h := kinkedCurve.periodic 0
  rw [zero_add] at h
  rw [h, kinkedCurve_curve_zero]

/-- Inside one period the kinked curve passes through `2` at the parameter `0` only. -/
theorem eq_zero_of_kinkedCurve_curve_eq_two {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : kinkedCurve.curve s = 2) : s = 0 := by
  have h0 : (Complex.exp (2 * Real.pi * Complex.I * s) - 1) *
      (Complex.exp (2 * Real.pi * Complex.I * s) + 2) = 0 := by
    have h' : Complex.exp (2 * Real.pi * Complex.I * s) +
        Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 = 2 := h
    linear_combination h'
  rcases mul_eq_zero.1 h0 with h1 | h1
  · refine exp_two_pi_I_mul_injOn_Ico hs ⟨le_rfl, zero_lt_one⟩ ?_
    rw [sub_eq_zero.1 h1]
    simp
  · have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 2 := by
      rw [eq_neg_of_add_eq_zero_left h1]
      simp
    rw [norm_exp_two_pi_I_mul] at h2
    norm_num at h2

/-- Inside one period the kinked curve passes through `-1` at the parameters `1 / 3` and
`2 / 3` only. -/
theorem kinkedCurve_curve_eq_neg_one_iff {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    kinkedCurve.curve s = -1 ↔ s = 1 / 3 ∨ s = 2 / 3 := by
  constructor
  · intro h
    have h' : Complex.exp (2 * Real.pi * Complex.I * s) +
        Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 = -1 := h
    by_cases h3 : s = 1 / 3
    · exact Or.inl h3
    refine Or.inr ?_
    have h13 : (1 / 3 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h23 : (2 / 3 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 := exp_add_exp_eq_neg_one hs h13 h3 (h'.trans exp_add_exp_sq_one_third.symm)
    have e2 := exp_add_exp_eq_neg_one h23 h13 (by norm_num)
      (exp_add_exp_sq_two_thirds.trans exp_add_exp_sq_one_third.symm)
    exact exp_two_pi_I_mul_injOn_Ico hs h23 (by linear_combination e1 - e2)
  · rintro (rfl | rfl)
    · exact exp_add_exp_sq_one_third
    · exact exp_add_exp_sq_two_thirds

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The kinked arc: the kinked curve `s ↦ exp (2πis) + exp (2πis) ^ 2` run over `[0, 1]`, from
the marked point `2` round the limaçon and back to `2`. A curve diagram with one arc on the
plane with the marked point `2`. -/
noncomputable def kinkedArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({2} : Finset ℂ) where
  nA := 1
  nL := 0
  path _ := kinkedCurve.curve
  contMDiffOn _ := kinkedCurve.contDiff.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) kinkedCurve.curve s :=
      kinkedCurve.contDiff.contMDiff.mdifferentiableAt (by simp)
    have h1 := kinkedCurve.mfderiv_curve s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) kinkedCurve.curve (Icc 0 1) s = 0 at h
    rw [h] at h1
    exact kinkedCurve.velocity_ne_zero s h1.symm
  periodic j := j.elim0
  end_mem _ := by
    rw [kinkedCurve_curve_zero, kinkedCurve_curve_one]
    exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
  notMem c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union, Finset.coe_singleton,
      mem_singleton_iff]
    exact fun h ↦ hs'.1.ne' (eq_zero_of_kinkedCurve_curve_eq_two ⟨hs'.1.le, hs'.2⟩ h)
  simple a b d ha hb hd hab had := by
    rcases kinkedCurve.simple a.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha)) b.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb)) d.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc d hd)) hab had with h | h | h
    · exact Or.inl (eq_of_snd_eq_of_arc a b h)
    · exact Or.inr (Or.inl (eq_of_snd_eq_of_arc a d h))
    · exact Or.inr (Or.inr (eq_of_snd_eq_of_arc b d h))
  transverse a b ha hb hne hab := by
    rw [PlaneLoop.mfderiv_curve, PlaneLoop.mfderiv_curve]
    exact kinkedCurve.transverse a.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha))
      b.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb))
      (fun h ↦ hne (eq_of_snd_eq_of_arc a b h)) hab
  doublePoints_finite := kinkedCurve.finite.subset fun x ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    ⟨a.2, Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha), b.2,
      Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb),
      fun h ↦ hne (eq_of_snd_eq_of_arc a b h), hxa, hxb⟩

/-- The kinked arc is the curve `s ↦ exp (2πis) + exp (2πis) ^ 2`. -/
theorem path_kinkedArc (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) (s : ℝ) :
    kinkedArc.path c s = Complex.exp (2 * Real.pi * Complex.I * s) +
      Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 :=
  rfl

/-- The kinked arc has one crossing, at `-1`. -/
theorem cross_kinkedArc : kinkedArc.cross = {(-1 : ℂ)} := by
  ext x
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨a, b, hne, ha, hb, hxa, hxb⟩
    have ha' := Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha)
    have hb' := Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb)
    have hab : a.2 ≠ b.2 := fun h ↦ hne (eq_of_snd_eq_of_arc a b h)
    have e := exp_add_exp_eq_neg_one ha' hb' hab (hxa.trans hxb.symm)
    rw [← hxa]
    exact add_sq_eq_neg_one (norm_exp_two_pi_I_mul _) (norm_exp_two_pi_I_mul _) e
  · rintro rfl
    refine ⟨(.inl (0 : Fin 1), 1 / 3), (.inl (0 : Fin 1), 2 / 3), ?_, ?_, ?_,
      exp_add_exp_sq_one_third,
      exp_add_exp_sq_two_thirds⟩
    · intro h
      have := congrArg Prod.snd h
      norm_num at this
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩

/-- The kinked arc lies over its crossing at the parameters `1 / 3` and `2 / 3` only. -/
theorem path_kinkedArc_eq_neg_one_iff (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : kinkedArc.path c s = -1 ↔ s = 1 / 3 ∨ s = 2 / 3 := by
  rcases hs.2.lt_or_eq with h1 | rfl
  · exact kinkedCurve_curve_eq_neg_one_iff ⟨hs.1, h1⟩
  · change kinkedCurve.curve 1 = -1 ↔ _
    rw [kinkedCurve_curve_one]
    norm_num

end CurveDiagram
