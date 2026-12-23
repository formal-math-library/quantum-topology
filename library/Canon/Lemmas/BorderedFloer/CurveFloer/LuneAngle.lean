/-
Angles of nonvanishing plane fields on convex sets.
-/
import Canon.BorderedFloer.IntersectionFloer
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Angles of plane fields

A continuous nonvanishing vector field on a convex set has a continuous angle. The number of half
turns of an angle is constant on a connected set on which the vector is never horizontal; this is
the only topology behind the count of turns along the sides of an immersed bigon.

## Main definitions

* `BorderedFloer.CurveFloer.IsAngle`: a number is an angle of a plane vector.
* `BorderedFloer.CurveFloer.halfTurns`: the number of half turns of an angle.

## Main results

* `BorderedFloer.CurveFloer.exists_angle`: continuous angles on convex sets.
* `BorderedFloer.CurveFloer.halfTurns_eq_of_isPreconnected`: half turns are locally constant away
  from horizontal vectors.
* `BorderedFloer.CurveFloer.halfTurns_sub_eq`: two angles in the same sector turn alike.
-/

open Real Set

noncomputable section

namespace BorderedFloer.CurveFloer

/-- `θ` is an angle of the plane vector `v`, which is then not zero. -/
def IsAngle (θ : ℝ) (v : ℝ × ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ v = (r * cos θ, r * sin θ)

/-- The number of half turns completed by an angle. -/
def halfTurns (θ : ℝ) : ℤ :=
  ⌊θ / π⌋

/-- A continuous nonvanishing plane field on a convex set has a continuous angle. -/
theorem exists_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (hA : Convex ℝ A) (hne : A.Nonempty) {v : E → ℝ × ℝ} (hv : ContinuousOn v A)
    (h0 : ∀ x ∈ A, v x ≠ 0) :
    ∃ θ : E → ℝ, ContinuousOn θ A ∧ ∀ x ∈ A, IsAngle (θ x) (v x) := by
  classical
  have := hA.contractibleSpace hne
  have := hA.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  set g : C(A, ℂ) := ⟨fun x => Complex.equivRealProdCLM.symm (v x),
    Complex.equivRealProdCLM.symm.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hv)⟩
    with hg
  have hg0 : ∀ x, g x ∈ ({0}ᶜ : Set ℂ) := fun x => by
    simp only [hg, ContinuousMap.coe_mk, mem_compl_iff, mem_singleton_iff]
    exact fun h => h0 x x.2 (Complex.equivRealProdCLM.symm.injective (by simpa using h))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (a₀ := ⟨a, ha⟩) (e₀ := Complex.log (g ⟨a, ha⟩)) (Complex.exp_log (hg0 _)) hg0
  refine ⟨fun x => if h : x ∈ A then (F ⟨x, h⟩).im else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Complex.continuous_im.comp F.continuous).congr fun x => ?_
    simp [Set.domRestrict]
  · refine ⟨Real.exp (F ⟨x, hx⟩).re, Real.exp_pos _, ?_⟩
    have he : Complex.exp (F ⟨x, hx⟩) = Complex.equivRealProdCLM.symm (v x) :=
      congrFun hF ⟨x, hx⟩
    have := congrArg Complex.equivRealProdCLM he
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    simp [← this, dif_pos hx, Complex.exp_re, Complex.exp_im]

namespace IsAngle

variable {θ φ : ℝ} {v w : ℝ × ℝ}

/-- A vector with an angle is not zero. -/
theorem ne_zero (h : IsAngle θ v) : v ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  intro h0
  simp only [Prod.mk_eq_zero, mul_eq_zero, hr.ne', false_or] at h0
  have := Real.sin_sq_add_cos_sq θ
  simp [h0.1, h0.2] at this

/-- A vector rises exactly when the sine of its angle is positive. -/
theorem snd_pos_iff (h : IsAngle θ v) : 0 < v.2 ↔ 0 < sin θ := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_pos_iff_of_pos_left hr

/-- A vector falls exactly when the sine of its angle is negative. -/
theorem snd_neg_iff (h : IsAngle θ v) : v.2 < 0 ↔ sin θ < 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_neg_iff.trans (by simp [hr, hr.le.not_gt])

/-- A vector is horizontal exactly when the sine of its angle vanishes. -/
theorem snd_eq_zero_iff (h : IsAngle θ v) : v.2 = 0 ↔ sin θ = 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  simp [hr.ne']

/-- A vector points to the right exactly when the cosine of its angle is positive. -/
theorem fst_pos_iff (h : IsAngle θ v) : 0 < v.1 ↔ 0 < cos θ := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_pos_iff_of_pos_left hr

/-- A vector points to the left exactly when the cosine of its angle is negative. -/
theorem fst_neg_iff (h : IsAngle θ v) : v.1 < 0 ↔ cos θ < 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_neg_iff.trans (by simp [hr, hr.le.not_gt])

/-- The angle of the opposite vector. -/
theorem neg (h : IsAngle θ v) : IsAngle (θ - π) (-v) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, by simp [Real.cos_sub_pi, Real.sin_sub_pi]⟩

/-- A positive multiple has the same angle. -/
theorem smul (h : IsAngle θ v) {c : ℝ} (hc : 0 < c) : IsAngle θ (c • v) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨c * r, mul_pos hc hr, by simp [mul_assoc]⟩

/-- The determinant of two vectors is the sine of the angle between them times their lengths. -/
theorem exists_cross_eq (hv : IsAngle φ v) (hw : IsAngle θ w) :
    ∃ r : ℝ, 0 < r ∧ cross v w = r * sin (θ - φ) := by
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨r * s, mul_pos hr hs, by simp only [cross, Real.sin_sub]; ring⟩

/-- The sign of a determinant is that of the sine of the angle between the vectors. -/
theorem cross_pos_iff (hv : IsAngle φ v) (hw : IsAngle θ w) :
    0 < cross v w ↔ 0 < sin (θ - φ) := by
  obtain ⟨r, hr, h⟩ := exists_cross_eq hv hw
  rw [h, mul_pos_iff_of_pos_left hr]

/-- The sign of a determinant is that of the sine of the angle between the vectors. -/
theorem cross_neg_iff (hv : IsAngle φ v) (hw : IsAngle θ w) :
    cross v w < 0 ↔ sin (θ - φ) < 0 := by
  obtain ⟨r, hr, h⟩ := exists_cross_eq hv hw
  rw [h, mul_neg_iff]
  simp [hr, hr.le.not_gt]

/-- A determinant vanishes exactly when the sine of the angle between the vectors does. -/
theorem cross_eq_zero_iff (hv : IsAngle φ v) (hw : IsAngle θ w) :
    cross v w = 0 ↔ sin (θ - φ) = 0 := by
  obtain ⟨r, hr, h⟩ := exists_cross_eq hv hw
  rw [h, mul_eq_zero]
  simp [hr.ne']

end IsAngle

/-- The arctangent of a slope is the angle of a vector with that slope that points right. -/
theorem isAngle_arctan (m : ℝ) : IsAngle (arctan m) (1, m) := by
  refine ⟨√(1 + m ^ 2), by positivity, ?_⟩
  rw [Real.cos_arctan, Real.sin_arctan]
  have h : √(1 + m ^ 2) ≠ 0 := by positivity
  field_simp

/-- Half turns locate an angle. -/
theorem halfTurns_eq_iff {θ : ℝ} {n : ℤ} :
    halfTurns θ = n ↔ n * π ≤ θ ∧ θ < (n + 1) * π := by
  rw [halfTurns, Int.floor_eq_iff, le_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]

/-- An angle lies between its half turns and the next. -/
theorem halfTurns_mem (θ : ℝ) :
    (halfTurns θ : ℝ) * π ≤ θ ∧ θ < (halfTurns θ + 1) * π :=
  halfTurns_eq_iff.1 rfl

/-- A rising vector has an even number of half turns. -/
theorem even_halfTurns {θ : ℝ} (h : 0 < sin θ) : Even (halfTurns θ) := by
  rcases Int.even_or_odd (halfTurns θ) with he | ⟨k, hk⟩
  · exact he
  · obtain ⟨h1, h2⟩ := halfTurns_mem θ
    rw [hk] at h1 h2
    push_cast at h1 h2
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - (2 * k + 1) * π) (by linarith)
      (by linarith)
    rw [show θ - (2 * k + 1) * π = θ - π - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi,
      Real.sin_sub_pi] at this
    linarith

/-- A falling vector has an odd number of half turns. -/
theorem odd_halfTurns {θ : ℝ} (h : sin θ < 0) : Odd (halfTurns θ) := by
  rcases Int.even_or_odd (halfTurns θ) with ⟨k, hk⟩ | ho
  · obtain ⟨h1, h2⟩ := halfTurns_mem θ
    rw [hk] at h1 h2
    push_cast at h1 h2
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - 2 * k * π) (by linarith) (by linarith)
    rw [show θ - 2 * k * π = θ - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi] at this
    linarith
  · exact ho

/-- Half turns are constant on a connected set on which the sine does not vanish. -/
theorem halfTurns_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {F : X → ℝ} (hF : ContinuousOn F S) (h : ∀ x ∈ S, sin (F x) ≠ 0)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : halfTurns (F x) = halfTurns (F y) := by
  wlog hxy : F x ≤ F y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  refine le_antisymm (Int.floor_le_floor (div_le_div_of_nonneg_right hxy pi_pos.le)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hy' := (halfTurns_mem (F y)).1
  have hx' := (halfTurns_mem (F x)).2
  have hcast : (halfTurns (F x) : ℝ) + 1 ≤ halfTurns (F y) := by exact_mod_cast hlt
  obtain ⟨z, hz, hzv⟩ := hS.intermediate_value hx hy hF (a := x) (b := y)
    ⟨hx'.le, (mul_le_mul_of_nonneg_right hcast pi_pos.le).trans hy'⟩
  apply h z hz
  rw [hzv]
  exact_mod_cast Real.sin_int_mul_pi (halfTurns (F x) + 1)

/-- Two continuous angles that never point in opposite directions and have the same sign of the
sine at two points of a connected set turn through the same number of half turns between them. -/
theorem halfTurns_sub_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {A B : X → ℝ} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (h : ∀ x ∈ S, cos (A x - B x) ≠ -1) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hsx : 0 < sin (A x) * sin (B x)) (hsy : 0 < sin (A y) * sin (B y)) :
    halfTurns (A x) - halfTurns (A y) = halfTurns (B x) - halfTurns (B y) := by
  have key : ∀ z, 0 < sin (A z) * sin (B z) →
      halfTurns (A z) - halfTurns (B z) = 2 * halfTurns ((A z - B z + π) / 2) := by
    intro z hz
    obtain ⟨a1, a2⟩ := halfTurns_mem (A z)
    obtain ⟨b1, b2⟩ := halfTurns_mem (B z)
    have hev : Even (halfTurns (A z) - halfTurns (B z)) := by
      rcases mul_pos_iff.1 hz with ⟨p, q⟩ | ⟨p, q⟩
      · exact (even_halfTurns p).sub (even_halfTurns q)
      · exact (odd_halfTurns p).sub_odd (odd_halfTurns q)
    obtain ⟨k, hk⟩ := hev
    rw [hk, ← two_mul]
    congr 1
    have hk' : (halfTurns (A z) : ℝ) = halfTurns (B z) + (k + k) := by
      exact_mod_cast (by omega : halfTurns (A z) = halfTurns (B z) + (k + k))
    rw [hk'] at a1 a2
    exact (halfTurns_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  have hc : halfTurns ((A x - B x + π) / 2) = halfTurns ((A y - B y + π) / 2) := by
    refine halfTurns_eq_of_isPreconnected hS (((hA.sub hB).add continuousOn_const).div_const 2)
      (fun z hz h0 => h z hz ?_) hx hy
    rw [show A z - B z = 2 * ((A z - B z + π) / 2) - π by ring, Real.cos_sub_pi,
      Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq ((A z - B z + π) / 2)
    simp only [Pi.add_apply, Pi.sub_apply] at h0
    rw [h0] at this ⊢
    linarith
  have := key x hsx
  have := key y hsy
  omega

end BorderedFloer.CurveFloer

end
