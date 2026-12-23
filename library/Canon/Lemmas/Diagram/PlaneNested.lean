/-
Two concentric circles as a plane diagram.
-/
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# Two concentric circles

The plane diagram `Diagram.Example.nestedPlane` of two concentric circles, numbered from the
inside, without crossings.  The file does not depend on the isotopy of plane diagrams, so that
the diagram can be used wherever that relation is put to the test.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

/-- The squared norm of a vector of the plane in coordinates. -/
theorem plane_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The round curve runs on the unit circle. -/
theorem norm_roundCurve (t : ℝ) : ‖roundCurve t‖ = 1 := by
  have h := plane_norm_sq (roundCurve t)
  rw [roundCurve_apply_zero, roundCurve_apply_one, Real.cos_sq_add_sin_sq] at h
  have h0 := norm_nonneg (roundCurve t)
  nlinarith

/-- The curves of two concentric circles: the `i`-th one is the circle of radius `i + 1` about
the origin, run counterclockwise. -/
def nestedCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := ((i : ℝ) + 1) • roundCurve t

/-- The `i`-th of the two concentric circles has radius `i + 1`. -/
theorem norm_nestedCurve (i : Fin 2) (t : ℝ) : ‖nestedCurve i t‖ = (i : ℝ) + 1 := by
  have h : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  rw [nestedCurve, norm_smul, norm_roundCurve, mul_one, Real.norm_of_nonneg h]

/-- Two parameter points of the concentric circles with the same image are the same point. -/
theorem sameParam_of_nestedCurve_eq {i j : Fin 2} {s t : ℝ}
    (h : nestedCurve i s = nestedCurve j t) : SameParam i j s t := by
  have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 := by
    rw [← norm_nestedCurve i s, ← norm_nestedCurve j t, h]
  have hij : i = j := Fin.ext (by exact_mod_cast add_right_cancel h1)
  subst hij
  have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
  exact ⟨rfl, roundCurve_injective (smul_right_injective _ hne h)⟩

/-- The velocity of the concentric circles vanishes nowhere. -/
theorem deriv_nestedCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (nestedCurve i) t ≠ 0 := by
  have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
  have h : deriv (nestedCurve i) t = ((i : ℝ) + 1) • deriv roundCurve t :=
    ((hasDerivAt_roundCurve t).const_smul ((i : ℝ) + 1)).deriv.trans
      (by rw [(hasDerivAt_roundCurve t).deriv])
  rw [h]
  exact smul_ne_zero hne (deriv_roundCurve_ne_zero t)

namespace Example

/-- Two concentric circles as a plane diagram with two components and no crossing: the component
`0` is the unit circle and the component `1` is the circle of radius `2` around it. -/
def nestedPlane : PlaneDiagram 2 where
  toFun := nestedCurve
  contDiff' i := contDiff_roundCurve.const_smul ((i : ℝ) + 1)
  periodic' i t := by
    show ((i : ℝ) + 1) • roundCurve (t + 2 * Real.pi) = ((i : ℝ) + 1) • roundCurve t
    rw [periodic_roundCurve t]
  deriv_ne_zero' := deriv_nestedCurve_ne_zero
  transversal' _ _ _ _ h hne := absurd (sameParam_of_nestedCurve_eq h) hne
  no_triple' _ _ _ _ _ _ h _ := Or.inl (sameParam_of_nestedCurve_eq h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' _ _ _ _ h hne := absurd (sameParam_of_nestedCurve_eq h) hne

end Example

end Diagram
