/-
Tests for the linearised operator of a path of connections on the cylinder.
-/
import Canon.InstantonFloer.Trajectory
import Canon.Lemmas.InstantonFloer.Instanton

/-!
# Tests for the linearised operator

The tests are made on the whole 3-sphere with the round metric, whose Gram matrix in the
left-invariant frame is the identity, with the zero connection as model connection and without
perturbation.  There the left-invariant connections are the multiples `c θ` of the Maurer-Cartan
form `θ = x⁻¹ dx`, with components `c u_a`, and the standard instanton is the path
`A(t) = φ(t) θ`, `φ(t) = 1 / (1 + exp(-2t))`, from the zero connection to `θ`.

* The flat connection `θ` is the image of the zero connection under the gauge transformation
  `x ↦ x`.
* The linearised operator of the instanton acts on the left-invariant sections `g(t) θ` as
  `d/dt + 4 φ - 2`, that of the constant path at `0` as `d/dt - 2`; it only sees the values of a
  section on the sphere.  The time derivative of the instanton is a non-zero smooth decaying
  section that the linearised operator of the instanton annihilates, so that this operator is
  not injective; the linearised operator of the constant path at `0` does not annihilate it.
-/

namespace SingularInstanton

namespace TrajectorySanity

open scoped Quaternion
open Metric

/-! ### The ends of the standard instanton -/

/-- The end `θ` of the standard instanton is the image of its starting point, the zero
connection, under the gauge transformation `x ↦ x`: it is `g⁻¹ dg` for the identity map `g` of
the sphere. -/
theorem gaugeTransform_id_zero_eq_theta (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    gaugeTransform (fun y => y) 0 a x = imUnit a := by
  have h : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  rw [gaugeTransform, frameDeriv_id, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add,
    ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-! ### The linearised operator -/

/-- The linearised operator of the standard instanton on the left-invariant sections: it carries
`g(t) θ` to `(g'(t) + (4 φ(t) - 2) g(t)) θ` on the sphere. -/
theorem linearizedOperator_standardInstanton_thetaPair {g : ℝ → ℝ} {g' t : ℝ}
    (h : HasDerivAt g g' t) :
    linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton (fun s => thetaPair (g s)) t =
      restrict (sphere 0 1) (thetaPair (g' + (4 * Real.sigmoid (2 * t) - 2) * g t)) :=
  SingularInstanton.linearizedOperator_standardInstanton_thetaPair h

/-- The linearised operator of the constant path at the zero connection on the left-invariant
sections: it carries `g(t) θ` to `(g'(t) - 2 g(t)) θ` on the sphere, the form `θ` being an
eigenform of `* d` with eigenvalue `-2`. -/
theorem linearizedOperator_zero_thetaPair {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    linearizedOperator (sphere 0 1) 1 (fun _ => 0) (fun _ => 0) (fun s => thetaPair (g s)) t =
      restrict (sphere 0 1) (thetaPair (g' - 2 * g t)) :=
  SingularInstanton.linearizedOperator_zero_thetaPair h

/-- Without perturbation, the linearised operator over the whole sphere only sees the values of
a section on the sphere. -/
theorem linearizedOperator_restrict_sphere (G : Gram) (A : ℝ → Form) (w : PairPath) (t : ℝ) :
    linearizedOperator (sphere 0 1) G (fun _ => 0) A (fun s => restrict (sphere 0 1) (w s)) t =
      linearizedOperator (sphere 0 1) G (fun _ => 0) A w t :=
  SingularInstanton.linearizedOperator_restrict_sphere G A w t

/-- The time derivative of the standard instanton, cut off outside the sphere, is a smooth
decaying section which does not vanish and which the linearised operator of the instanton
annihilates: the instanton moves in the family of its translates. -/
theorem linearizedOperator_standardInstanton_translationMode :
    translationMode ∈ sections (sphere 0 1) 1 0 ∧
      (translationMode 0).2 0 1 = (1 / 2 : ℝ) • imUnit 0 ∧
      linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton translationMode =
        fun _ => 0 :=
  ⟨translationMode_mem_sections, translationMode_apply,
    SingularInstanton.linearizedOperator_standardInstanton_translationMode⟩

/-- The linearised operator of the standard instanton is not injective on the smooth decaying
sections. -/
theorem not_injOn_linearizedOperator_standardInstanton :
    ¬Set.InjOn (linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton)
      (sections (sphere 0 1) 1 0) := by
  intro h
  have h0 : (fun _ => 0 : PairPath) ∈ sections (sphere 0 1) 1 0 := by
    have h1 := restrict_thetaPair_mem_sections (P := 0) (dvd_zero _) (dvd_zero _)
    simp only [Polynomial.eval_zero, restrict_thetaPair_zero] at h1
    exact h1
  have h1 : linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton (fun _ => 0) =
      fun _ => 0 := by
    funext t
    have h2 := SingularInstanton.linearizedOperator_standardInstanton_thetaPair (g := fun _ => 0)
      (t := t) (hasDerivAt_const t (0 : ℝ))
    have h3 : (fun _ : ℝ => thetaPair 0) = fun _ => 0 := by
      funext s
      have := restrict_thetaPair_zero Set.univ
      simpa [restrict] using this
    rw [h3] at h2
    rw [h2]
    simp [restrict_thetaPair_zero]
  have h2 := h translationMode_mem_sections h0
    (SingularInstanton.linearizedOperator_standardInstanton_translationMode.trans h1.symm)
  have h3 := translationMode_apply
  rw [h2] at h3
  exact imUnit_ne_zero 0 (by simpa using h3.symm)

/-- The linearised operator of the constant path at the zero connection does not annihilate the
time derivative of the standard instanton: at the time `0` and the point `1` the image has the
1-form component `-u₀`.  The linearised operator depends on the path. -/
theorem linearizedOperator_zero_translationMode :
    (linearizedOperator (sphere 0 1) 1 (fun _ => 0) (fun _ => 0) translationMode 0).2 0 1 =
      -imUnit 0 := by
  have h1 : (1 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := by simp
  rw [translationMode_eq, SingularInstanton.linearizedOperator_restrict_sphere,
    SingularInstanton.linearizedOperator_zero_thetaPair
      (hasDerivAt_eval_sigmoid (sigmoidStep Polynomial.X) 0),
    restrict_thetaPair_snd_of_mem _ 0 h1]
  simp only [sigmoidStep, mul_zero, Real.sigmoid_zero, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_zero]
  norm_num

end TrajectorySanity

end SingularInstanton
