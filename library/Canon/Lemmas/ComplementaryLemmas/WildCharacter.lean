/-
A character of the nonzero complex numbers that is not measurable on the circle.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RepresentationTheory.Character

/-!
# Wild characters of the multiplicative group

The group of nonzero complex numbers has one-dimensional representations that have nothing to do
with its structure as an algebraic group.  There is one whose character has no integrable square on
the unit circle (`exists_fdRep`).  So a condition on the integrals of characters over a compact
group makes sense for algebraic representations, and not for all representations of the abstract
group.
-/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Pointwise Topology

namespace ComplementaryLemmas.WildCharacter

/-- A measurable additive function from the circle to the real numbers is zero. -/
theorem eq_zero_of_aemeasurable (h : UnitAddCircle →+ ℝ)
    (hh : AEMeasurable h AddCircle.haarAddCircle) : h = 0 := by
  set μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  obtain ⟨g, hg, hgh⟩ := hh
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (g ⁻¹' Metric.ball 0 n) ≠ 0 := by
    by_contra! h0
    have := measure_iUnion_null h0
    rw [← preimage_iUnion, Metric.iUnion_ball_nat, preimage_univ, measure_univ] at this
    exact one_ne_zero this
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgh)
  set E := g ⁻¹' Metric.ball 0 n \ N
  have hE : MeasurableSet E := (hg measurableSet_ball).diff hNm
  have hE0 : 0 < μ E := by
    rw [measure_sdiff_null hN0]
    exact pos_iff_ne_zero.2 hn
  have hb (x : UnitAddCircle) (hx : x ∈ E) : |h x| < n := by
    have h1 : h x = g x := by
      by_contra h2
      exact hx.2 (hN h2)
    rw [h1]
    exact mem_ball_zero_iff.1 hx.1
  have hc : Continuous h := h.continuous_of_isBounded_nhds_zero
    (Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top μ E hE hE0 (measure_ne_top μ E)) (by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 2 * n)).subset ?_
      rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have := abs_sub (h x) (h y)
      have := hb x hx
      have := hb y hy
      change |h (x - y)| ≤ _
      rw [map_sub]
      linarith)
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  refine AddMonoidHom.ext fun x => ?_
  by_contra hx
  change ¬ h x = 0 at hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / |h x|)
  have h1 := hC _ ⟨m • x, rfl⟩
  rw [map_nsmul, nsmul_eq_mul, norm_mul, Real.norm_natCast, Real.norm_eq_abs] at h1
  rw [div_lt_iff₀ (abs_pos.2 hx)] at hm
  linarith

/-- There is an additive function from the circle to the real numbers that is not zero. -/
theorem exists_addMonoidHom_ne_zero : ∃ f : Real.Angle →+ ℝ, f ≠ 0 := by
  have hlt : Submodule.span ℚ {2 * Real.pi} < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 : 2 * Real.pi * √2 ∈ Submodule.span ℚ {2 * Real.pi} := h ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h1
    refine irrational_sqrt_two ⟨q, ?_⟩
    rw [Rat.smul_def, mul_comm] at hq
    exact mul_left_cancel₀ Real.two_pi_pos.ne' hq
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let f' : ℝ →+ ℝ := (algebraMap ℚ ℝ).toAddMonoidHom.comp f.toAddMonoidHom
  have hf' : AddSubgroup.zmultiples (2 * Real.pi) ≤ f'.ker := by
    rw [AddSubgroup.zmultiples_le]
    have h2 : f (2 * Real.pi) = 0 := hker (Submodule.mem_span_singleton_self _)
    simp [f', AddMonoidHom.mem_ker, h2]
  refine ⟨(QuotientAddGroup.lift _ f' hf' : AddCircle (2 * Real.pi) →+ ℝ), fun h0 => hf ?_⟩
  refine LinearMap.ext fun x => ?_
  have h1 : f' x = 0 := DFunLike.congr_fun h0 (x : Real.Angle)
  exact Rat.cast_eq_zero.1 h1

/-- There is a homomorphism to the complex numbers whose square is not integrable on the circle. -/
theorem exists_character : ∃ χ : ℂˣ →* ℂ,
    ¬ Integrable (fun t : UnitAddCircle => conj (χ (Circle.toUnits t.toCircle)) *
      χ (Circle.toUnits t.toCircle)) AddCircle.haarAddCircle := by
  obtain ⟨f, hf⟩ := exists_addMonoidHom_ne_zero
  let χ : ℂˣ →* ℂ :=
    { toFun z := Real.exp (f (Complex.arg z : Real.Angle))
      map_one' := by simp
      map_mul' z w := by
        rw [Units.val_mul, Complex.arg_mul_coe_angle z.ne_zero w.ne_zero, map_add, Real.exp_add,
          Complex.ofReal_mul] }
  refine ⟨χ, fun h => ?_⟩
  let r : UnitAddCircle →+ ℝ :=
    { toFun t := f (Complex.arg (t.toCircle : ℂ) : Real.Angle)
      map_zero' := by simp
      map_add' s t := by
        rw [AddCircle.toCircle_add, Circle.coe_mul, Complex.arg_mul_coe_angle s.toCircle.coe_ne_zero
          t.toCircle.coe_ne_zero, map_add] }
  have hr : r = 0 := by
    refine eq_zero_of_aemeasurable r
      (((Real.measurable_log.comp_aemeasurable h.aestronglyMeasurable.norm.aemeasurable).const_mul
        (1 / 2)).congr (Filter.Eventually.of_forall fun t => ?_))
    have h1 : ‖χ (Circle.toUnits t.toCircle)‖ = Real.exp (r t) := by
      change ‖((Real.exp (r t) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    beta_reduce
    rw [Function.comp_apply, norm_mul, Complex.norm_conj, h1, ← Real.exp_add, Real.log_exp]
    ring
  refine hf (AddMonoidHom.ext fun θ => ?_)
  induction θ using Real.Angle.induction_on with | _ x
  let t : UnitAddCircle := ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have h1 : t.toCircle = (x : Real.Angle).toCircle := by
    rw [AddCircle.toCircle_apply_mk, Real.Angle.toCircle_coe, div_one,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have h2 : f (Complex.arg (t.toCircle : ℂ) : Real.Angle) = 0 := DFunLike.congr_fun hr t
  rwa [h1, Real.Angle.arg_toCircle] at h2

/-- **There is a representation of the group of nonzero complex numbers of dimension one whose
character has no integrable square on the circle.** -/
theorem exists_fdRep : ∃ V : FDRep ℂ ℂˣ,
    ¬ Integrable (fun t : UnitAddCircle => conj (V.character (Circle.toUnits t.toCircle)) *
      V.character (Circle.toUnits t.toCircle)) AddCircle.haarAddCircle := by
  obtain ⟨χ, hχ⟩ := exists_character
  refine ⟨FDRep.of ((Module.toModuleEnd ℂ ℂ).toMonoidHom.comp χ : Representation ℂ ℂˣ ℂ), ?_⟩
  have h (z : ℂˣ) : (FDRep.of ((Module.toModuleEnd ℂ ℂ).toMonoidHom.comp χ :
      Representation ℂ ℂˣ ℂ)).character z = χ z := by
    change LinearMap.trace ℂ ℂ (Module.toModuleEnd ℂ ℂ (χ z)) = χ z
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]
    simp [Matrix.trace]
  simpa only [h] using hχ

end ComplementaryLemmas.WildCharacter
