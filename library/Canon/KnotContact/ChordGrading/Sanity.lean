/-
Tests of the grading of Reeb chords.
-/
import Canon.KnotContact.ChordGrading
import Canon.KnotContact.PuncturedDisc.Witnesses.WidthOval
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.ChordGrading
import Canon.Lemmas.KnotContact.DiameterStrip
import Canon.Lemmas.KnotContact.OvalChords

/-!
# Tests of the grading of Reeb chords

The Lagrangian projection is the one along the lines of the Reeb flow, and the contact form is that
of a 1-jet space.  The tangent planes of the projected lift are Lagrangian planes, with vanishing
Maslov class.  The grading is the index of the squared distance: nondegenerate chords have exactly
one degree, with values 0, 1 and 2 at explicit ones, and degenerate chords have none.
-/

noncomputable section

namespace KnotContact.ChordGradingSanity

open scoped RealInnerProductSpace
open EmbeddedKahler

variable {K : SpaceKnot}

/-! ### The Lagrangian projection -/

/-- A unit covector goes to a point of the sphere with a vector normal to it. -/
theorem lagrangianProjection_mem {x : Phase} (hx : ‖x.2‖ = 1) :
    ‖(lagrangianProjection x).1‖ = 1 ∧
      ⟪(lagrangianProjection x).1, (lagrangianProjection x).2⟫ = 0 := by
  refine ⟨hx, ?_⟩
  simp only [lagrangianProjection, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, real_inner_comm]
  ring

/-- The projection takes two points to one exactly if they are on one line of the Reeb flow. -/
theorem lagrangianProjection_eq_iff {x y : Phase} (hx : ‖x.2‖ = 1) :
    lagrangianProjection x = lagrangianProjection y ↔ ∃ τ, reebFlow τ x = y := by
  constructor
  · intro h
    have h2 : x.2 = y.2 := congrArg Prod.fst h
    have h1 : x.1 - ⟪x.1, x.2⟫ • x.2 = y.1 - ⟪y.1, y.2⟫ • y.2 := congrArg Prod.snd h
    refine ⟨⟪y.1, y.2⟫ - ⟪x.1, x.2⟫, Prod.ext ?_ h2⟩
    rw [← h2] at h1 ⊢
    change x.1 + (⟪y.1, x.2⟫ - ⟪x.1, x.2⟫) • x.2 = y.1
    rw [sub_smul, ← sub_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]
    abel
  · rintro ⟨τ, rfl⟩
    refine Prod.ext rfl ?_
    change x.1 - ⟪x.1, x.2⟫ • x.2 = x.1 + τ • x.2 - ⟪x.1 + τ • x.2, x.2⟫ • x.2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, add_smul]
    simp

/-- Every covector of the sphere is the projection of a point. -/
theorem exists_lagrangianProjection_eq {p y : Space} (h : ⟪p, y⟫ = 0) :
    lagrangianProjection (y, p) = (p, y) := by
  simp [lagrangianProjection, real_inner_comm, h]

/-- The contact form is `dz - y dx`, with `z = ⟪q, p⟫` and `(x, y)` the projection. -/
theorem contactForm_eq {x v : Phase} (hv : ⟪x.2, v.2⟫ = 0) :
    ⟪x.2, v.1⟫ = fderiv ℝ (fun y : Phase => ⟪y.1, y.2⟫) x v -
      ⟪(lagrangianProjection x).2, (fderiv ℝ lagrangianProjection x v).1⟫ := by
  have h1 : HasFDerivAt (fun y : Phase => ⟪y.1, y.2⟫) _ x :=
    hasFDerivAt_fst.inner ℝ hasFDerivAt_snd
  have h2 : HasFDerivAt lagrangianProjection _ x :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_fst.sub (h1.smul hasFDerivAt_snd))
  rw [h1.fderiv, h2.fderiv]
  simp [lagrangianProjection, inner_sub_left, real_inner_comm]
  rw [real_inner_smul_right, real_inner_comm x.2 v.2, hv, mul_zero]

/-! ### The tangent planes -/

/-- The complexified tangent plane of the sphere consists of the sums of a tangent vector and `i`
times another one. -/
theorem mem_sphereTangent {p v w : Space} :
    realVector v + Complex.I • realVector w ∈ sphereTangent p ↔ ⟪p, v⟫ = 0 ∧ ⟪p, w⟫ = 0 := by
  have h : ∑ j, (p j : ℂ) * (realVector v + Complex.I • realVector w) j =
      (⟪p, v⟫ : ℝ) + Complex.I * (⟪p, w⟫ : ℝ) := by
    simp [realVector, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  refine (Complex.ext_iff.trans ?_ : _ = (0 : ℂ) ↔ _)
  rw [h]
  simp

/-- On tangent vectors of the sphere the area form is the area. -/
theorem sphereVolume_realVector (p v w : Space) :
    sphereVolume p ![realVector v, realVector w] = (⟪p, cross v w⟫ : ℝ) := by
  rw [sphereVolume, AlternatingMap.curryLeft_apply_apply, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, realVector, cross, crossProduct, PiLp.inner_apply,
    Fin.sum_univ_three]
  ring

/-- The tangent planes of the projected lift are planes in the complexified tangent planes of the
sphere. -/
theorem projectedPlane_subset {x : Phase} (hx : x ∈ unitConormal K) :
    (projectedPlane K x : Set (EuclideanSpace ℂ (Fin 3))) ⊆ sphereTangent x.2 ∧
      Module.finrank ℝ (projectedPlane K x) = 2 := by
  obtain ⟨hT, hp, hpT⟩ := isUnitPair_liftTangent hx
  rw [projectedPlane_eq hx]
  obtain ⟨b, -⟩ := hasSquaredPhase_spherePlane hp hT hpT (liftCurvature K x) ⟪x.1, x.2⟫
  refine ⟨fun ζ hζ => ?_, (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)⟩
  obtain ⟨a, w, ⟨d, rfl⟩, rfl⟩ := mem_spherePlane_iff.1 hζ
  have h (ζ : EuclideanSpace ℂ (Fin 3)) :
      ∑ j, (x.2 j : ℂ) * ζ j = inner ℂ (realVector x.2) ζ := by
    simp [realVector, PiLp.inner_apply, mul_comm]
  refine (h _).trans ?_
  rw [inner_add_right, inner_smul_right, inner_realVector, inner_realVector]
  simp [inner_add_right, inner_sub_right, real_inner_smul_right, hpT, (inner_self_cross _ _).2]

/-- The tangent planes of the projected lift are Lagrangian. -/
theorem isLagrangian_projectedPlane {x : Phase} (hx : x ∈ unitConormal K)
    {ζ η : EuclideanSpace ℂ (Fin 3)} (hζ : ζ ∈ projectedPlane K x) (hη : η ∈ projectedPlane K x) :
    (inner ℂ ζ η).im = 0 := by
  obtain ⟨hT, hp, hpT⟩ := isUnitPair_liftTangent hx
  rw [projectedPlane_eq hx] at hζ hη
  obtain ⟨a, w, hw, rfl⟩ := mem_spherePlane_iff.1 hζ
  obtain ⟨a', w', hw', rfl⟩ := mem_spherePlane_iff.1 hη
  have h {a : ℝ} {w : Space} (hw : ∃ d : ℝ, w = -(a * liftCurvature K x) • liftTangent K x +
      d • cross (liftTangent K x) x.2) : ⟪w, liftTangent K x⟫ = -(a * liftCurvature K x) := by
    obtain ⟨d, rfl⟩ := hw
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hT,
      real_inner_comm, (inner_self_cross _ _).1]
    ring
  have h1 := h hw
  have h2 := h hw'
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_realVector,
    inner_sub_left, inner_sub_right, h1, h2, real_inner_comm w' w,
    real_inner_comm _ (liftTangent K x)]
  simp [hT]
  ring

/-- The Maslov class of the lift vanishes. -/
theorem phase_eq_of_loop {x : Phase} (γ : Path x x) {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (h : ∀ t, γ t ∈ unitConormal K ∧ HasSquaredPhase (sphereVolume (γ t).2)
      (projectedPlane K (γ t)) (Circle.exp (2 * Real.pi * θ t))) : θ 0 = θ 1 := by
  have h1 := sub_liftPhase_eq hθ fun t => ⟨(h t).1, projectedPlane_eq (h t).1 ▸ (h t).2⟩
  linarith

/-! ### The degree -/

/-- The degree of the long axis of the ellipse is two. -/
theorem hasGrading_longAxis : longAxis.HasGrading 2 :=
  ReebChord.hasGrading_iff.2
    ⟨hessian_det_ne_zero_ellipse.det_ne_zero _, by simp [degree_longAxis]⟩

/-- The degree of the short axis of an oval is one. -/
theorem hasGrading_shortWidth : RigidDiscs.shortWidth.HasGrading 1 := by
  refine ReebChord.hasGrading_iff.2 ⟨fun h => ?_, by simp [RigidDiscs.degree_shortWidth]⟩
  have h1 := RigidDiscs.degree_shortWidth
  rw [ReebChord.degree, if_neg h.not_lt] at h1
  split_ifs at h1
  all_goals omega

/-- The degree of the waist of a curve is zero. -/
theorem hasGrading_waistChord : waistChord.HasGrading 0 := by
  refine ReebChord.hasGrading_iff.2 ⟨?_, by simp [degree_waistChord]⟩
  have hK : waistKnot 0 = ovalCurve 1 1 := rfl
  have hs : waistKnot 0 (-(Real.pi / 2)) = !₂[0, -1, 0] := by simp [hK, ovalCurve]
  have ht : waistKnot 0 (Real.pi / 2) = !₂[0, 1, 0] := by simp [hK, ovalCurve]
  have h1 := deriv_parameter waistKnot (-(Real.pi / 2))
  have h2 := deriv_parameter waistKnot (Real.pi / 2)
  have hf : waistChord.finish.1 = !₂[0, 1, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, waistChord, reebFlow]
  rw [hs] at h1
  rw [ht] at h2
  rw [ReebChord.hessian, hf, show waistChord.start.1 = !₂[0, -1, 0] from rfl, h1.1, h1.2, h2.1,
    h2.2, hK, deriv_deriv_ovalCurve, deriv_deriv_ovalCurve, (hasDerivAt_ovalCurve 1 1 _).deriv,
    (hasDerivAt_ovalCurve 1 1 _).deriv]
  simp [inner_sub_left, inner_vec, Matrix.det_fin_two_of, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  norm_num

/-- The degree is the index of the squared distance at the chord. -/
theorem hasGrading_iff (c : ReebChord K) (k : ℤ) :
    c.HasGrading k ↔ c.hessian.det ≠ 0 ∧ k = c.degree :=
  ReebChord.hasGrading_iff

/-- A chord has at most one degree. -/
theorem hasGrading_unique {c : ReebChord K} {k l : ℤ} (hk : c.HasGrading k) (hl : c.HasGrading l) :
    k = l :=
  (ReebChord.hasGrading_iff.1 hk).2.trans (ReebChord.hasGrading_iff.1 hl).2.symm

/-- A diameter of the round circle is degenerate and has no degree. -/
theorem not_hasGrading_circleDiameter (k : ℤ) : ¬ circleDiameter.HasGrading k := by
  refine fun h => (ReebChord.hasGrading_iff.1 h).1 ?_
  have h1 := circle_parameter_axis (x := 1) ⟨0, by simp [Knot.unknot, Knot.unknotCurve]⟩
  have h2 := circle_parameter_axis (x := -1) ⟨Real.pi, by simp [Knot.unknot, Knot.unknotCurve]⟩
  rw [ReebChord.hessian, circleDiameter_finish, circleDiameter_start, h1.1, h1.2, h2.1, h2.2]
  simp [inner_sub_left, inner_vec, Matrix.det_fin_two_of, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]

end KnotContact.ChordGradingSanity

end
