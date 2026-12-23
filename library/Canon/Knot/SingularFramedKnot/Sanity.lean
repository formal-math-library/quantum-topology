/-
Tests for `Canon.Knot.SingularFramedKnot`: singular framed knots.
-/
import Canon.Knot.SingularFramedKnot
import Canon.Lemmas.Knot.SingularFramed

/-!
# Tests of singular framed knots

The curves are the plane circle `t ↦ (cos t, sin t, 0)` and the plane figure-eight
`t ↦ (sin t, sin t cos t, 0)`, which crosses itself at the origin, at the parameters `0` and `π`.
The fields are vertical: `Knot.verticalField f` is the field `t ↦ f t • (0, 0, 1)`.

* The circle and the figure-eight with the constant vertical field, and with vertical fields that
  vanish at two points, are singular framed knots; their double points and the zeros of their
  fields are computed.  The figure-eight with the field of coefficient `cos` has three
  singularities.
* A field that vanishes at the double point, a field with a double zero, a field that is not
  perpendicular to the curve, a curve that runs twice through a circle, a curve whose two
  branches touch and a curve with a cusp give no singular framed knot.
* The framed knots with perpendicular fields are exactly the singular framed knots without double
  points and without zeros of the field.  The curve of a singular framed knot is a singular link
  with one component, and its map of the circle has only double points.
* The zeros of the field are isolated, and at a zero the derivative of the field is again
  perpendicular to the curve.
-/

noncomputable section

namespace Knot

namespace SingularFramedKnotSanity

open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### The plane circle -/

/-- The plane circle with the constant vertical field is a singular framed knot.  It has no
double point, and its field has no zero. -/
theorem exists_circle_const :
    ∃ K : SingularFramedKnot, K.toFun = unknotCurve ∧ K.framing = verticalField (fun _ => 1) ∧
      (∀ s t, K.toFun s = K.toFun t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ t, K.framing t ≠ 0 := by
  refine ⟨SingularFramedKnot.ofVertical unknotCurve (fun _ => 1) contDiff_unknotCurve
    periodic_unknotCurve deriv_unknotCurve_ne_zero
    (fun s t h hne => absurd (unknotCurve_injective h) hne) unknotCurve_apply_two contDiff_const
    (fun _ => rfl) (Set.finite_empty.subset fun t ht => absurd ht.2 one_ne_zero)
    (fun t ht => absurd ht one_ne_zero) (fun s t hs => absurd hs one_ne_zero), rfl, rfl,
    fun s t h => unknotCurve_injective h, fun t ht => ?_⟩
  exact one_ne_zero ((verticalField_eq_zero_iff (fun _ => (1 : ℝ)) t).1 ht)

/-- The plane circle with the vertical field of coefficient `sin` is a singular framed knot.  Its
field has two zeros, at the parameters `0` and `π`. -/
theorem exists_circle_sin :
    ∃ K : SingularFramedKnot, K.toFun = unknotCurve ∧ K.framing = verticalField Real.sin ∧
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ K.framing t = 0} = {0, Real.pi} := by
  refine ⟨SingularFramedKnot.ofVertical unknotCurve Real.sin contDiff_unknotCurve
    periodic_unknotCurve deriv_unknotCurve_ne_zero
    (fun s t h hne => absurd (unknotCurve_injective h) hne) unknotCurve_apply_two
    Real.contDiff_sin Real.sin_periodic
    ((Set.toFinite {0, Real.pi}).subset fun t ht => (sin_eq_zero_Ico_iff t).1 ht)
    (fun t ht => by
      rw [Real.deriv_sin]
      exact cos_ne_zero_of_sin_eq_zero ht)
    (fun s t _ h => unknotCurve_injective h), rfl, rfl, ?_⟩
  ext t
  show t ∈ Set.Ico 0 (2 * Real.pi) ∧ verticalField Real.sin t = 0 ↔ t ∈ ({0, Real.pi} : Set ℝ)
  rw [verticalField_eq_zero_iff, sin_eq_zero_Ico_iff]
  rfl

/-! ### The figure-eight -/

/-- The plane figure-eight with the constant vertical field is a singular framed knot.  It has
one double point, the origin, and its field has no zero. -/
theorem exists_lemniscate_const :
    ∃ K : SingularFramedKnot, K.toFun = lemniscateCurve ∧
      K.framing = verticalField (fun _ => 1) ∧
      {p | ∃ s t, K.toFun s = p ∧ K.toFun t = p ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)} = {0} ∧
      ∀ t, K.framing t ≠ 0 := by
  refine ⟨SingularFramedKnot.ofVertical lemniscateCurve (fun _ => 1) contDiff_lemniscateCurve
    periodic_lemniscateCurve deriv_lemniscateCurve_ne_zero transversal_lemniscateCurve
    lemniscateCurve_apply_two contDiff_const (fun _ => rfl)
    (Set.finite_empty.subset fun t ht => absurd ht.2 one_ne_zero)
    (fun t ht => absurd ht one_ne_zero) (fun s t hs => absurd hs one_ne_zero), rfl, rfl,
    doublePoints_lemniscateCurve, fun t ht => ?_⟩
  exact one_ne_zero ((verticalField_eq_zero_iff (fun _ => (1 : ℝ)) t).1 ht)

/-- The plane figure-eight with the vertical field of coefficient `cos` is a singular framed
knot.  It has one double point, the origin, and its field has two zeros, at the parameters
`π / 2` and `3π / 2`, where the curve is at `(1, 0, 0)` and at `(-1, 0, 0)`. -/
theorem exists_lemniscate_cos :
    ∃ K : SingularFramedKnot, K.toFun = lemniscateCurve ∧ K.framing = verticalField Real.cos ∧
      {p | ∃ s t, K.toFun s = p ∧ K.toFun t = p ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)} = {0} ∧
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ K.framing t = 0} = {Real.pi / 2, 3 * Real.pi / 2} := by
  refine ⟨SingularFramedKnot.ofVertical lemniscateCurve Real.cos contDiff_lemniscateCurve
    periodic_lemniscateCurve deriv_lemniscateCurve_ne_zero transversal_lemniscateCurve
    lemniscateCurve_apply_two Real.contDiff_cos Real.cos_periodic
    ((Set.toFinite {Real.pi / 2, 3 * Real.pi / 2}).subset fun t ht => (cos_eq_zero_Ico_iff t).1 ht)
    (fun t ht => by
      rw [Real.deriv_cos]
      exact neg_ne_zero.2 (sin_ne_zero_of_cos_eq_zero ht))
    (fun s t hs h => ?_), rfl, rfl, doublePoints_lemniscateCurve, ?_⟩
  · by_contra hne
    have h1 : Real.sin t = 0 := sin_eq_zero_of_lemniscateCurve_eq h hne
    have h2 : lemniscateCurve s = 0 := by
      rw [← h]
      exact (lemniscateCurve_eq_zero_iff t).2 h1
    exact sin_ne_zero_of_cos_eq_zero hs ((lemniscateCurve_eq_zero_iff s).1 h2)
  · ext t
    show t ∈ Set.Ico 0 (2 * Real.pi) ∧ verticalField Real.cos t = 0 ↔
      t ∈ ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ)
    rw [verticalField_eq_zero_iff, cos_eq_zero_Ico_iff]
    rfl

/-- A singular framed knot with three singularities: the plane figure-eight with the vertical
field of coefficient `cos` has one double point and two zeros of the field. -/
theorem exists_three_singularities :
    ∃ K : SingularFramedKnot,
      {p | ∃ s t, K.toFun s = p ∧ K.toFun t = p ∧
        ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)}.ncard +
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ K.framing t = 0}.ncard = 3 := by
  obtain ⟨K, -, -, h1, h2⟩ := exists_lemniscate_cos
  refine ⟨K, ?_⟩
  rw [h1, h2, Set.ncard_singleton, Set.ncard_pair]
  have hpi := Real.pi_pos
  intro h
  linarith

/-! ### Pairs that are not singular framed knots -/

/-- The plane figure-eight with the vertical field of coefficient `sin` is not a singular framed
knot: the field vanishes at the parameter `0`, which is sent to the double point. -/
theorem not_exists_lemniscate_sin :
    ¬ ∃ K : SingularFramedKnot, K.toFun = lemniscateCurve ∧ K.framing = verticalField Real.sin := by
  rintro ⟨K, hK, hv⟩
  have h0 : K.framing 0 = 0 := by
    rw [hv]
    exact (verticalField_eq_zero_iff Real.sin 0).2 Real.sin_zero
  have h1 : K.toFun Real.pi = K.toFun 0 := by
    rw [hK, (lemniscateCurve_eq_zero_iff Real.pi).2 Real.sin_pi,
      (lemniscateCurve_eq_zero_iff 0).2 Real.sin_zero]
  obtain ⟨k, hk⟩ := K.eq_of_framing_eq_zero 0 Real.pi h0 h1
  exact pi_ne_int_mul_two_pi k (by linarith)

/-- The plane circle with the vertical field of coefficient `sin ^ 2` is not a singular framed
knot: the zero of the field at the parameter `0` is not simple. -/
theorem not_exists_circle_sin_sq :
    ¬ ∃ K : SingularFramedKnot, K.toFun = unknotCurve ∧
      K.framing = verticalField (fun t => Real.sin t ^ 2) := by
  rintro ⟨K, -, hv⟩
  have h0 : K.framing 0 = 0 := by
    rw [hv]
    exact (verticalField_eq_zero_iff _ 0).2 (by simp)
  refine K.deriv_framing_ne_zero 0 h0 ?_
  rw [hv, deriv_verticalField ((contDiff_sin_sq.differentiable (by simp)) 0), deriv_sin_sq_zero,
    zero_smul]

/-- The plane circle with its velocity as the field is not a singular framed knot: the field is
not perpendicular to the curve. -/
theorem not_exists_circle_tangent :
    ¬ ∃ K : SingularFramedKnot, K.toFun = unknotCurve ∧ K.framing = deriv unknotCurve := by
  rintro ⟨K, hK, hv⟩
  have h := K.inner_framing_deriv 0
  rw [hv, hK] at h
  exact deriv_unknotCurve_ne_zero 0 (inner_self_eq_zero.1 h)

/-- The circle run through twice is not the curve of a singular framed knot: at the parameters
`0` and `π` it passes through one point with the same velocity. -/
theorem not_exists_doubledCircle : ¬ ∃ K : SingularFramedKnot, K.toFun = doubledCircleCurve := by
  rintro ⟨K, hK⟩
  have h := (K.transversal 0 Real.pi (by rw [hK]; exact doubledCircleCurve_zero_eq_pi)
    not_exists_zero_sub_pi).1
  rw [hK, deriv_doubledCircleCurve_zero_eq_pi] at h
  have h01 := h.injective (a₁ := 0) (a₂ := 1) rfl
  exact absurd h01 (by decide)

/-- The curve `t ↦ (sin t, sin² t cos t, 0)` is not the curve of a singular framed knot: at the
parameters `0` and `π` it passes through the origin with opposite velocities, so that its two
branches touch there instead of crossing. -/
theorem not_exists_kiss : ¬ ∃ K : SingularFramedKnot, K.toFun = kissCurve := by
  rintro ⟨K, hK⟩
  have h := (K.transversal 0 Real.pi (by
    rw [hK, (kissCurve_eq_zero_iff 0).2 Real.sin_zero,
      (kissCurve_eq_zero_iff Real.pi).2 Real.sin_pi]) not_exists_zero_sub_pi).1
  rw [hK] at h
  exact not_linearIndependent_deriv_kissCurve h

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)` is not the curve of a singular framed knot: its
velocity vanishes at the parameter `0`, where the curve has a cusp. -/
theorem not_exists_astroid : ¬ ∃ K : SingularFramedKnot, K.toFun = astroidCurve := by
  rintro ⟨K, hK⟩
  have h := K.deriv_ne_zero 0
  rw [hK] at h
  exact h deriv_astroidCurve_zero

/-- The field of a singular framed knot is not the zero field. -/
theorem exists_framing_ne_zero (K : SingularFramedKnot) : ∃ t, K.framing t ≠ 0 := by
  by_contra h
  have h0 : K.framing = fun _ => 0 := funext fun t => not_not.1 fun ht => h ⟨t, ht⟩
  refine K.deriv_framing_ne_zero 0 (by rw [h0]) ?_
  rw [h0, deriv_const]

/-! ### Framed knots -/

/-- A framed knot in `ℝ³` whose field is perpendicular to the knot is a singular framed knot. -/
theorem exists_of_framedLink (L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ t, ⟪L.framing 0 t, deriv (L.toFun 0) t⟫_ℝ = 0) :
    ∃ K : SingularFramedKnot, K.toFun = L.toFun 0 ∧ K.framing = L.framing 0 :=
  ⟨SingularFramedKnot.ofFramedLink L h, rfl, rfl⟩

/-- **Framed knots are the singular framed knots without singularities.**  A singular framed knot
has the curve and the field of a framed knot exactly when its curve has no double point and its
field has no zero. -/
theorem exists_framedLink_iff (K : SingularFramedKnot) :
    (∃ L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        L.toFun 0 = K.toFun ∧ L.framing 0 = K.framing) ↔
      (∀ s t, K.toFun s = K.toFun t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        ∀ t, K.framing t ≠ 0 :=
  K.exists_framedLink_iff

/-- Where the field of a singular framed knot does not vanish, it is not tangent to the curve, as
the field of a framed knot. -/
theorem framing_ne_smul_deriv (K : SingularFramedKnot) {t : ℝ} (ht : K.framing t ≠ 0) (c : ℝ) :
    K.framing t ≠ c • deriv K.toFun t :=
  K.framing_ne_smul_deriv ht c

/-! ### Singular knots -/

/-- The curve of a singular framed knot is a singular link with one component and some number
of double points. -/
theorem exists_singularLink (K : SingularFramedKnot) :
    ∃ (k : ℕ) (S : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, S 0 t = K.toFun t :=
  K.exists_singularLink

/-- The map of the circle given by the curve of a singular framed knot has only double points. -/
theorem hasOnlyDoublePoints (K : SingularFramedKnot) :
    HasOnlyDoublePoints (Manifold.circleDescent K.toFun) :=
  K.hasOnlyDoublePoints

/-- The map of the circle given by the curve of a singular framed knot is a singular knot exactly
when the curve has a double point. -/
theorem isSingularKnot_iff (K : SingularFramedKnot) :
    IsSingularKnot (Manifold.circleDescent K.toFun) ↔
      ∃ s t, K.toFun s = K.toFun t ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  K.isSingularKnot_iff

/-! ### The zeros of the field -/

/-- The zeros of the field of a singular framed knot are isolated. -/
theorem eventually_framing_ne_zero (K : SingularFramedKnot) {t₀ : ℝ} (h : K.framing t₀ = 0) :
    ∀ᶠ t in 𝓝[≠] t₀, K.framing t ≠ 0 :=
  K.eventually_framing_ne_zero h

/-- At a zero of the field of a singular framed knot, the derivative of the field is
perpendicular to the curve. -/
theorem inner_deriv_framing_deriv (K : SingularFramedKnot) {t₀ : ℝ} (h : K.framing t₀ = 0) :
    ⟪deriv K.framing t₀, deriv K.toFun t₀⟫_ℝ = 0 :=
  K.inner_deriv_framing_deriv h

/-- A nonzero multiple of the field of a singular framed knot is the field of a singular framed
knot on the same curve. -/
theorem exists_smul_framing (K : SingularFramedKnot) {c : ℝ} (hc : c ≠ 0) :
    ∃ K' : SingularFramedKnot, K'.toFun = K.toFun ∧ K'.framing = fun t => c • K.framing t :=
  ⟨K.smulFraming c hc, rfl, rfl⟩

end SingularFramedKnotSanity

end Knot

end
