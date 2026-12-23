/-
A line winding densely around the torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A line winding around the torus

A one-parameter subgroup of a Lie group need not be closed: the line of irrational slope in the
torus is not.  On a commutative Lie group conjugation is the identity, and so is its derivative.

* `ComplementaryLemmas.windingLine`: the one-parameter subgroup `t ↦ (exp (i t), exp (i √2 t))`.
* `ComplementaryLemmas.not_isClosed_range_windingLine`: its range is not closed.
* `ComplementaryLemmas.mfderiv_conj_one_of_comm`: the derivative of a conjugation of a commutative group.
-/

open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- The one-parameter subgroup `t ↦ (exp (i t), exp (i √2 t))` of the torus. -/
noncomputable def windingLine : Multiplicative ℝ →ₜ* Circle × Circle where
  toFun t := (Circle.exp t.toAdd, Circle.exp (√2 * t.toAdd))
  map_one' := by simp
  map_mul' s t := by simp [mul_add]
  continuous_toFun := by
    have h : Continuous fun t : Multiplicative ℝ => t.toAdd := continuous_toAdd
    fun_prop

/-- The line does not close up. -/
theorem injective_windingLine : Function.Injective windingLine := by
  refine (injective_iff_map_eq_one windingLine).2 fun t ht => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ht
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h1.trans Circle.exp_zero.symm)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h2.trans Circle.exp_zero.symm)
  rw [zero_add] at hm hn
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hmn : √2 * m = n := by
    rw [hm, ← mul_assoc] at hn
    exact mul_right_cancel₀ hpi hn
  have hm0 : m = 0 := by
    by_contra h
    have h' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    refine irrational_sqrt_two ⟨n / m, ?_⟩
    push_cast
    rw [← hmn, mul_div_cancel_right₀ _ h']
  rw [hm0, Int.cast_zero, zero_mul] at hm
  exact Multiplicative.toAdd.injective hm

/-- **The line is not closed in the torus**: a closed subgroup of the torus is compact, and the
line would be homeomorphic to it. -/
theorem not_isClosed_range_windingLine : ¬ IsClosed (Set.range windingLine) := by
  intro h
  have hc : CompactSpace (MonoidHom.range windingLine.toMonoidHom) :=
    isCompact_iff_compactSpace.1 h.isCompact
  have hinj : Function.Injective windingLine.toMonoidHom.rangeRestrict := fun s t hst =>
    injective_windingLine (congrArg Subtype.val hst)
  have hsurj := windingLine.toMonoidHom.rangeRestrict_surjective
  have hcont : Continuous windingLine.toMonoidHom.rangeRestrict :=
    windingLine.continuous_toFun.subtype_mk _
  have e := (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont
    (MonoidHom.isOpenMap_of_sigmaCompact _ hsurj hcont)
  have : CompactSpace (Multiplicative ℝ) := e.symm.compactSpace
  exact not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ)) this

/-- The derivative of a conjugation of a commutative group is the identity. -/
theorem mfderiv_conj_one_of_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (g : G) :
    mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1 = ContinuousLinearMap.id ℝ E := by
  have h : (fun x : G ↦ g * x * g⁻¹) = id := funext fun x => mul_inv_cancel_comm g x
  rw [h]
  exact mfderiv_id

end ComplementaryLemmas
