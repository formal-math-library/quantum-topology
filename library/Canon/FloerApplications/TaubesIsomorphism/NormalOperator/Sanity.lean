/-
Tests of the normal deformation operator.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.EmbeddedContact.Current.Sanity
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.SaddleCylinder
import Canon.Lemmas.FloerApplications.Taubes.ChartChange
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.NormalNonexamples
import Canon.Lemmas.GaugeAnalysis.NormalValues

/-!
# Tests of the normal operator

On the cylinder over the axis of the saddle tube the tangent plane is spanned by the height and
the axis, and the normal plane by the plane of the tube.  The normal operator takes the constant
section `∂x` to the value `-(s / 2π) ∂y` at `1`, the linearised Reeb flow turned by the structure,
and its complex linear part kills it.  On the flat tube the sections given by holomorphic functions
are killed and those by antiholomorphic functions are not.  The height along the cylinder, a
tangential section, goes to zero: the equation at it is tangent and its normal part is taken.
At a holomorphic point the equation does not depend on the chart in which it is read; the values
are normal and of type `(0,1)`, and the choice of the Reeb vector does no harm.  The values of a
section at the punctures play no part.
-/

noncomputable section

namespace FarFloer.Taubes.NormalOperatorSanity

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube SaddleCylinder

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- For a contact form the chosen vector is the Reeb vector, whatever is chosen. -/
theorem reebVector_eq {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) {x : M}
    {v : Space} (hv : IsReebVector α x v) : reebVector α x = v :=
  epsilon_isReebVector hα hv

/-- The structure of the symplectisation of the saddle tube. -/
theorem complexStructure_apply (s : ℝ) (q : SolidTube) (e : ℝ × Space) :
    complexStructure (form s) (str s) q e =
      (-(form s q (fun _ => e.2)),
        e.1 • SaddleTube.reebVector s q + (show Space from str s q e.2)) := by
  simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', contactCovector,
    reebVector_eq (SaddleTube.isContactForm_saddleForm s) (SaddleTube.reebVector_spec s q)]
  erw [toCovector_apply]
  rfl

/-- The structure takes the height to the Reeb vector and back with a sign. -/
theorem complexStructure_height (s : ℝ) (q : SolidTube) :
    complexStructure (form s) (str s) q ((1 : ℝ), (0 : Space)) = (0, SaddleTube.reebVector s q) ∧
      complexStructure (form s) (str s) q ((0 : ℝ), SaddleTube.reebVector s q) = (-1, 0) := by
  refine ⟨(complexStructure_apply s q _).trans (Prod.ext ?_ ?_),
    (complexStructure_apply s q _).trans (Prod.ext ?_ ?_)⟩
  · show -(form s q (fun _ => (0 : Space))) = (0 : ℝ)
    erw [SaddleTube.saddleForm_apply]
    simp
  · show (1 : ℝ) • SaddleTube.reebVector s q + (show Space →L[ℝ] Space from str s q) 0 = _
    rw [map_zero, one_smul, add_zero]
  · exact congrArg Neg.neg (SaddleTube.reebVector_spec s q).1
  · show (0 : ℝ) • SaddleTube.reebVector s q + _ = (0 : Space)
    rw [zero_smul, zero_add]
    exact SaddleStructure.structureMap_eq_zero s q _ (SaddleTube.reebVector_spec s q)

/-- The structure at the axis: the plane is turned a quarter and the height goes to the axis. -/
theorem complexStructure_axis (s c a : ℝ) (v : Space) :
    complexStructure (form s) (str s) (SaddleTube.axis c) (a, v) =
      (-(v 2), (!₂[-(v 1), v 0, a] : Space)) := by
  refine (complexStructure_apply s _ _).trans
    (Prod.ext (congrArg Neg.neg (pairing_axis s c v v).2.2) ?_)
  show a • SaddleTube.reebVector s _ + _ = _
  erw [(pairing_axis s c v v).2.1]
  ext i
  fin_cases i <;> simp [SaddleTube.axis, SaddleTube.reebVector]

/-- Over the axis the metric is the Euclidean one. -/
theorem metricForm_axis (s c : ℝ) (e e' : ℝ × Space) :
    metricForm (form s) (str s) (SaddleTube.axis c) e e' =
      e.1 * e'.1 + (e.2 0 * e'.2 0 + e.2 1 * e'.2 1 + e.2 2 * e'.2 2) := by
  simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, contactCovector]
  erw [toCovector_apply, toCovector_apply, toContraction_apply, (pairing_axis s c e.2 e'.2).1,
    (pairing_axis s c e.2 e.2).2.2, (pairing_axis s c e'.2 e'.2).2.2]
  ring

/-- The length over the axis. -/
theorem metricLength_axis (s c : ℝ) (e : ℝ × Space) :
    metricLength (form s) (str s) (SaddleTube.axis c) e =
      Real.sqrt (e.1 ^ 2 + (e.2 0 ^ 2 + e.2 1 ^ 2 + e.2 2 ^ 2)) := by
  rw [metricLength, metricForm_axis]
  congr 1
  ring

/-- The differential of the cylinder. -/
theorem curveDeriv_cylinder {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    curveDeriv cylinder (w : OnePoint ℂ) h =
      (1 / (2 * Real.pi) * (h / w).re, (1 / (2 * Real.pi) * (h / w).im) • basisVec 2) :=
  Prod.ext (deriv_apply hw h).1 (deriv_apply hw h).2

/-- The normal part keeps the plane of the tube and kills the height and the axis. -/
theorem normalPart_cylinder (s : ℝ) {w : ℂ} (hw : w ≠ 0) (a : ℝ) (v : Space) :
    normalPart (form s) (str s) cylinder (w : OnePoint ℂ) (a, v) =
      (0, (!₂[v 0, v 1, 0] : Space)) := by
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  have h1 : (1 : ℂ) ≠ Complex.I := by
    intro h; simpa using congrArg Complex.re h
  obtain ⟨r1, r2⟩ := remove_tangent hw a v
  simp only [normalPart, Finset.sum_pair h1, sub_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [hc, curveDeriv_cylinder hw, curveDeriv_cylinder hw, metricForm_axis, metricForm_axis,
    metricForm_axis, metricForm_axis]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · refine Eq.trans ?_ r1
    simp [basisVec]
  · fin_cases i
    · simp [basisVec]
    · simp [basisVec]
    · refine Eq.trans ?_ r2
      simp [basisVec]

/-- The derivatives of the structure over the axis are the linearised Reeb flow, turned. -/
theorem fderiv_structureInChart_axis (s c a b : ℝ) :
    let x := SaddleTube.axis c
    fderiv ℝ (structureInChart (form s) (str s) x) (extChartAt (𝓡 3) x x) (basisVec 0)
        (a, b • basisVec 2) = (0, (!₂[s * a, -(s * b), 0] : Space)) ∧
      fderiv ℝ (structureInChart (form s) (str s) x) (extChartAt (𝓡 3) x x) (basisVec 1)
        (a, b • basisVec 2) = (0, (!₂[-(s * b), -(s * a), 0] : Space)) := by
  refine fderiv_chart s c a b (complexStructure (form s) (str s)) (fun y => ?_) fun y => rfl
  refine ContinuousLinearMap.ext fun e => (complexStructure_apply s _ e).trans ?_
  refine Eq.trans ?_ (upStructure_apply s y e.1 e.2).symm
  refine Prod.ext ?_ (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg Neg.neg (SaddleTube.saddleForm_apply s _ _)
  · simp [SaddleTube.reebVector, SolidTube.proj]
  · exact (congrArg (fun L : Space →L[ℝ] Space => L e.2)
      (SaddleStructure.structureUpstairs_congr s y)).trans
        (SaddleStructure.structureUpstairs_apply s y e.2)

/-- Turning a section of the plane. -/
theorem rotate_planeSection (s : ℝ) (f : ℂ → ℂ) :
    rotateSection (form s) (str s) cyl (planeSection f) =
      planeSection fun w => Complex.I * f w := by
  funext k x
  obtain ⟨c, hc⟩ := map_axis x
  show complexStructure (form s) (str s) (cylinder.map x).2 _ = _
  rw [hc]
  induction x using OnePoint.rec with
  | infty => exact (map_zero (complexStructure (form s) (str s) (SaddleTube.axis c)))
  | coe w =>
    exact (complexStructure_axis s c 0 _).trans (Prod.ext (neg_zero (G := ℝ)) (turn_eq (f w)))

/-- The derivative of a section of the plane. -/
theorem alongDeriv_planeSection {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : HasFDerivAt f L w) (h : ℂ) :
    alongDeriv cylinder (planeSection f ()) (w : OnePoint ℂ) h =
      (0, (!₂[(L h).re, (L h).im, 0] : Space)) :=
  Prod.ext (planeDeriv hw hf h).1 (planeDeriv hw hf h).2

/-- The linearised equation on a section of the plane. -/
theorem linearisedEquation_planeSection (s : ℝ) {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : HasFDerivAt f L w) :
    linearisedEquation (form s) (str s) cylinder (planeSection f ()) (w : OnePoint ℂ) 1 =
      (0, (!₂[(L 1).re - (L Complex.I).im + s / (2 * Real.pi) *
          ((f w).re * (Complex.I / w).re - (f w).im * (Complex.I / w).im),
        (L 1).im + (L Complex.I).re - s / (2 * Real.pi) *
          ((f w).re * (Complex.I / w).im + (f w).im * (Complex.I / w).re), 0] : Space)) := by
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  have e : ∀ p q : ℝ, (!₂[p, q, 0] : Space) = p • basisVec 0 + q • basisVec 1 := fun p q => by
    ext i; fin_cases i <;> simp [basisVec]
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply]
  have hI : mulI (1 : ℂ) = Complex.I := by simp [mulI]
  rw [hI, alongDeriv_planeSection hw hf, alongDeriv_planeSection hw hf, hc, complexStructure_axis,
    curveDeriv_cylinder hw]
  have hv : (planeSection f () (w : OnePoint ℂ)).2 =
      (f w).re • basisVec 0 + (f w).im • basisVec 1 := e _ _
  rw [hv, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply]
  rw [(fderiv_structureInChart_axis s c _ _).1, (fderiv_structureInChart_axis s c _ _).2]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · simp
  · fin_cases i <;> simp <;> ring

/-- The tangential part of the equation is already zero. -/
theorem normalEquation_planeSection (s : ℝ) {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : HasFDerivAt f L w) :
    normalEquation (form s) (str s) cyl (planeSection f) () (w : OnePoint ℂ) 1 =
      linearisedEquation (form s) (str s) cylinder (planeSection f ()) (w : OnePoint ℂ) 1 := by
  have hp : (w : OnePoint ℂ) ∉ (cyl ()).punctures := mem_interior_iff.2 ⟨w, hw, rfl⟩
  have e : normalEquation (form s) (str s) cyl (planeSection f) () (w : OnePoint ℂ) =
      (normalPart (form s) (str s) cylinder (w : OnePoint ℂ)).comp
        (linearisedEquation (form s) (str s) cylinder (planeSection f ()) (w : OnePoint ℂ)) := by
    classical
    exact if_neg hp
  rw [e]
  show normalPart (form s) (str s) cylinder (w : OnePoint ℂ) _ = _
  erw [linearisedEquation_planeSection s hw hf, normalPart_cylinder s hw]
  rfl

/-- At `1` the deformed operator takes the constant `∂x` to `-(1 - b) (s / 2π) ∂y`: the whole
linearised Reeb flow, turned by the structure, for `b = 0`, and nothing for `b = 1`. -/
theorem normalOperator_constant (s b : ℝ) :
    normalOperator (form s) (str s) cyl (fun _ _ => b) (planeSection fun _ => 1) () one 1 =
      (0, (!₂[0, -(1 - b) * (s / (2 * Real.pi)), 0] : Space)) := by
  obtain ⟨c, hc⟩ := map_axis one
  have hz := hasFDerivAt_const (𝕜 := ℝ) (Complex.I * 1) (1 : ℂ)
  simp only [normalOperator, sub_apply, smul_apply,
    add_apply, rotateForm, ContinuousLinearMap.comp_apply]
  rw [normalEquation_planeSection s one_ne_zero (hasFDerivAt_const (1 : ℂ) (1 : ℂ)),
    linearisedEquation_planeSection s one_ne_zero (hasFDerivAt_const (1 : ℂ) (1 : ℂ)),
    rotate_planeSection, normalEquation_planeSection s one_ne_zero hz,
    linearisedEquation_planeSection s one_ne_zero hz, hc, complexStructure_axis]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · simp
  · fin_cases i <;> simp
    ring

/-- On the flat tube the identity function is killed and conjugation is not. -/
theorem normalOperator_flat :
    normalOperator (form 0) (str 0) cyl (fun _ _ => 0) (planeSection fun w => w) () one 1 = 0 ∧
      normalOperator (form 0) (str 0) cyl (fun _ _ => 0) (planeSection (starRingEnd ℂ)) () one 1 =
        (0, (!₂[2, 0, 0] : Space)) := by
  have hid : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) 1 := hasFDerivAt_id 1
  have hconj : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 :=
    Complex.conjCLE.hasFDerivAt
  refine ⟨?_, ?_⟩ <;>
    simp only [normalOperator, sub_apply, smul_apply, zero_div, zero_smul, sub_zero]
  · rw [normalEquation_planeSection 0 one_ne_zero hid,
      linearisedEquation_planeSection 0 one_ne_zero hid]
    refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
    fin_cases i <;> simp
  · rw [normalEquation_planeSection 0 one_ne_zero hconj,
      linearisedEquation_planeSection 0 one_ne_zero hconj]
    refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
    fin_cases i <;> norm_num

/-- The deformation keeps the derivatives: conjugation has the same value for every `b`. -/
theorem normalOperator_conj (b : ℝ) :
    normalOperator (form 0) (str 0) cyl (fun _ _ => b) (planeSection (starRingEnd ℂ)) () one 1 =
      (0, (!₂[2, 0, 0] : Space)) := by
  obtain ⟨c, hc⟩ := map_axis one
  have hconj : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 :=
    Complex.conjCLE.hasFDerivAt
  have hI : HasFDerivAt (fun w : ℂ => Complex.I * starRingEnd ℂ w)
      (Complex.I • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 1 := hconj.const_mul Complex.I
  simp only [normalOperator, sub_apply, smul_apply, add_apply, rotateForm,
    ContinuousLinearMap.comp_apply]
  rw [normalEquation_planeSection 0 one_ne_zero hconj,
    linearisedEquation_planeSection 0 one_ne_zero hconj, rotate_planeSection,
    normalEquation_planeSection 0 one_ne_zero hI,
    linearisedEquation_planeSection 0 one_ne_zero hI, hc, complexStructure_axis]
  refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
  fin_cases i <;> norm_num

/-- The normal part is taken: the tangential section given by the height is killed, although its
linearised equation is the tangent vector `1 / 2π` in the height direction. -/
theorem normalOperator_height (s : ℝ) :
    normalOperator (form s) (str s) cyl (fun _ _ => 0)
        (fun _ z => ((cylinder.map z).1, (0 : Space))) () one 1 = 0 ∧
      linearisedEquation (form s) (str s) cylinder
        (fun z => ((cylinder.map z).1, (0 : Space))) one 1 = (1 / (2 * Real.pi), 0) := by
  let η : cylinder.Domain → ℝ × Space := fun z => ((cylinder.map z).1, 0)
  have e0 : sectionDeriv (fun z => (cylinder.map z).2) (fun _ : cylinder.Domain => (0 : Space))
      one = 0 := by
    have e : (fun z' : cylinder.Domain => tangentCoordChange (𝓡 3) (cylinder.map z').2
        (cylinder.map one).2 (cylinder.map z').2 (0 : Space)) = fun _ => (0 : Space) :=
      funext fun _ => map_zero _
    simp only [sectionDeriv]
    erw [e]
    exact mfderiv_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Space)) (c := (0 : Space))
  have ha : ∀ h : ℂ, alongDeriv cylinder η one h =
      (1 / (2 * Real.pi) * h.re, 0) := fun h => by
    refine Prod.ext ?_ ?_
    · refine ((deriv_apply one_ne_zero h).1.trans ?_)
      rw [div_one]
    · exact congrArg (fun L : ℂ →L[ℝ] Space => L h) e0
  have hl : linearisedEquation (form s) (str s) cylinder η one 1 =
      (1 / (2 * Real.pi), 0) := by
    simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply]
    rw [show mulI (1 : ℂ) = Complex.I by simp [mulI], ha, ha]
    simp [η]
    exact map_zero _
  refine ⟨?_, hl⟩
  show normalOperator (form s) (str s) cyl (fun _ _ => 0) (fun _ => η) () one 1 = 0
  have e : normalEquation (form s) (str s) cyl (fun _ => η) () one =
      (normalPart (form s) (str s) cylinder one).comp
        (linearisedEquation (form s) (str s) cylinder η one) := by
    classical
    exact if_neg (mem_interior_iff.2 ⟨1, one_ne_zero, rfl⟩)
  simp only [normalOperator, sub_apply, smul_apply, zero_div, zero_smul, sub_zero, e,
    ContinuousLinearMap.comp_apply, hl]
  refine (normalPart_cylinder s one_ne_zero _ _).trans (Prod.ext rfl (PiLp.ext fun i => ?_))
  fin_cases i <;> simp

/-- For a contact form and a compatible structure the structure of the symplectisation squares to
minus one. -/
theorem complexStructure_complexStructure {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M) (e : ℝ × Space) :
    complexStructure α J x (complexStructure α J x e) = -e := by
  obtain ⟨R, hR, -⟩ := Reeb.existsUnique_isReebVector hα x
  have hcov : ∀ v : Space, contactCovector α x v = α x (fun _ => v) := fun v => by
    show (show Space [⋀^Fin 1]→L[ℝ] ℝ from α x) (Function.update (0 : Fin 1 → Space) 0 v) = _
    refine congrArg (fun w : Fin 1 → Space => (show Space [⋀^Fin 1]→L[ℝ] ℝ from α x) w) ?_
    funext i
    fin_cases i
    simp
  let L : Space →L[ℝ] Space := J x
  have hc0 : ∀ v, contactCovector α x (L v) = 0 := fun v => (hcov _).trans (hJ.2.2.1 x v)
  have hc1 : contactCovector α x R = 1 := (hcov _).trans hR.1
  have hL0 : L R = 0 := hJ.2.1 x R hR
  obtain ⟨a, v⟩ := e
  have hL2 : L (L v) = -(v - contactCovector α x v • R) := by
    have h := (hJ.2.2.2 x (v - contactCovector α x v • R) ((hcov _).symm.trans (by simp [hc1]))).1
    have h' : L (L (v - contactCovector α x v • R)) = -(v - contactCovector α x v • R) := h
    rwa [map_sub, map_smul, hL0, smul_zero, sub_zero] at h'
  have e1 : ∀ q : ℝ × Space, complexStructure α J x q =
      (-contactCovector α x q.2, q.1 • R + L q.2) := fun q => by
    simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', reebVector_eq hα hR]
    rfl
  rw [e1, e1]
  refine Prod.ext ?_ ?_
  · simp [hc0, hc1]
  · simp [hL0, hL2]
    abel

/-- At a holomorphic point of a curve, `du + J̃ du i = 0`. -/
theorem curveEquation {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {v : Parametrisation M}
    {z : v.Domain} (hv : v.IsHolomorphicAt α J z) (h : ℂ) :
    curveDeriv v z h + complexStructure α J (v.map z).2 (curveDeriv v z (Complex.I * h)) = 0 := by
  set x := (v.map z).2
  obtain ⟨R, hR, -⟩ := Reeb.existsUnique_isReebVector hα x
  have hcov : ∀ a : Space, contactCovector α x a = α x (fun _ => a) := fun a => by
    show (show Space [⋀^Fin 1]→L[ℝ] ℝ from α x) (Function.update (0 : Fin 1 → Space) 0 a) = _
    refine congrArg (fun w : Fin 1 → Space => (show Space [⋀^Fin 1]→L[ℝ] ℝ from α x) w) ?_
    funext i
    fin_cases i
    simp
  let L : Space →L[ℝ] Space := J x
  let D : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let P : ℂ →L[ℝ] Space := v.projDeriv z
  have hI : Complex.I * (Complex.I * h) = -h := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have h1 : v.heightDeriv z h = contactCovector α x (P (Complex.I * h)) := by
    have e := (hv (Complex.I * h)).1
    rw [hI, map_neg] at e
    exact (neg_injective e).trans (hcov _).symm
  have h2 : v.heightDeriv z (Complex.I * h) = -contactCovector α x (P h) :=
    (hv h).1.trans (congrArg Neg.neg (hcov _).symm)
  have hlin : ∀ (a b w : Space) (r : ℝ), D ![a - r • b, w] = D ![a, w] - r * D ![b, w] :=
    fun a b w r => by
      have e : ∀ q : Space, D ![q, w] = D.toContinuousLinearMap ![q, w] 0 q := fun q =>
        congrArg D (by funext i; fin_cases i <;> rfl)
      have e' : ∀ q q' : Space,
          D.toContinuousLinearMap ![q', w] 0 q = D.toContinuousLinearMap ![0, w] 0 q :=
        fun q q' => congrArg D (by funext i; fin_cases i <;> rfl)
      rw [e, e a, e b, e' _ (a - r • b), e' a, e' b, map_sub, map_smul, smul_eq_mul]
  set w : Space := P h + L (P (Complex.I * h))
  have hw : ∀ q : Space, D ![w, q] = 0 := fun q => by
    have e : D ![P (Complex.I * (Complex.I * h)) - L (P (Complex.I * h)), q] = 0 :=
      (hv (Complex.I * h)).2 q
    rw [hI, map_neg] at e
    have e' := hlin 0 w q 1
    rw [one_smul, zero_sub, one_mul, show -w = -P h - L (P (Complex.I * h)) by simp [w]; abel,
      e] at e'
    have e0 : D ![(0 : Space), q] = 0 := D.map_coord_zero 0 rfl
    linarith
  set c : ℝ := contactCovector α x w
  have hc : c = contactCovector α x (P h) := by
    simp only [c, w, map_add]
    rw [(hcov (L (P (Complex.I * h)))).trans (hJ.2.2.1 x _), add_zero]
  have hker : α x (fun _ => w - c • R) = 0 := by
    refine (hcov _).symm.trans ?_
    rw [map_sub, map_smul, (hcov R).trans hR.1, smul_eq_mul, mul_one, sub_self]
  have hwR : w = c • R := by
    by_contra hne
    have hpos : 0 < D ![w - c • R, L (w - c • R)] :=
      (hJ.2.2.2 x (w - c • R) hker).2 (sub_ne_zero.2 hne)
    rw [hlin, hw, show D ![R, L (w - c • R)] = 0 from hR.2 _] at hpos
    simp at hpos
  refine Prod.ext ?_ ?_
  · show v.heightDeriv z h + -contactCovector α x (P (Complex.I * h)) = 0
    rw [h1, add_neg_cancel]
  · show P h + (v.heightDeriv z (Complex.I * h) • reebVector α x + L (P (Complex.I * h))) = 0
    rw [h2, reebVector_eq hα hR, add_left_comm, ← hc]
    show -c • R + w = 0
    rw [hwR, ← add_smul, neg_add_cancel, zero_smul]

/-- The change at `p` from coordinates in the chart at `x` to those in the chart at `y`, on the
symplectisation. -/
def changeCharts {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    (x y p : M) : ℝ × Space →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x y p)

/-- The curve, the section and the structure can be read to first order at `z` in the charts at
the point of the curve and at `x₀`. -/
def IsReadableAt {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (v : Parametrisation M)
    (η : v.Domain → ℝ × Space) (z : v.Domain) (x₀ : M) : Prop :=
  (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source ∧
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (v.map z').2) z ∧
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
      (fun z' => tangentCoordChange (𝓡 3) (v.map z').2 (v.map z).2 (v.map z').2 (η z').2) z ∧
    DifferentiableAt ℝ (structureInChart α J (v.map z).2)
      (extChartAt (𝓡 3) (v.map z).2 (v.map z).2) ∧
    DifferentiableAt ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ (v.map z).2)

/-- The linearised equation written out in the chart at `x₀`. -/
def equationInChart {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (v : Parametrisation M)
    (η : v.Domain → ℝ × Space) (z : v.Domain) (x₀ : M) (h : ℂ) : ℝ × Space :=
  let x := (v.map z).2
  let dη : ℂ →L[ℝ] ℝ × Space :=
    (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (η z').1) z).prod
      (show ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
        (fun z' => tangentCoordChange (𝓡 3) (v.map z').2 x₀ (v.map z').2 (η z').2) z)
  dη h + structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x) (dη (Complex.I * h)) +
    fderiv ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ x) (changeCharts x x₀ x (η z)).2
      (changeCharts x x₀ x (curveDeriv v z (Complex.I * h)))

/-- **Independence of the chart**: at a holomorphic point the linearised equation, with the
section, the structure and the curve read in the chart at `x₀`, is the image of
`linearisedEquation` under the change of charts. -/
theorem linearisedEquation_chart {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {v : Parametrisation M}
    {η : v.Domain → ℝ × Space} {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {x₀ : M}
    (hr : IsReadableAt α J v η z x₀) (h : ℂ) :
    equationInChart α J v η z x₀ h =
      changeCharts (v.map z).2 x₀ (v.map z).2 (linearisedEquation α J v η z h) :=
  linearisedEquation_chartChange v η z hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    (curveEquation hα hJ hz) h

/-- So the normal operator does not depend on the chart: off the punctures, at a holomorphic point,
its value is the normal part of the equation read in any chart at `x₀` and carried back. -/
theorem normalOperator_chart {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {ι : Type*}
    {u : ι → Parametrisation M} {η : SectionAlong u} {k : ι} {z : (u k).Domain}
    (hp : z ∉ (u k).punctures) (hz : (u k).IsHolomorphicAt α J z) {x₀ : M}
    (hr : IsReadableAt α J (u k) (η k) z x₀) (h : ℂ) :
    normalOperator α J u 0 η k z h = normalPart α J (u k) z
      (changeCharts x₀ ((u k).map z).2 ((u k).map z).2
        (equationInChart α J (u k) (η k) z x₀ h)) := by
  rw [linearisedEquation_chart hα hJ hz hr h]
  set x := ((u k).map z).2
  have e : ∀ e' : ℝ × Space, changeCharts x₀ x x (changeCharts x x₀ x e') = e' :=
    fun e' => Prod.ext rfl <| by
      show tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x e'.2) = e'.2
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hr.1⟩, mem_extChartAt_source x⟩]
      exact tangentCoordChange_self (mem_extChartAt_source x)
  rw [e]
  simp [normalOperator, normalEquation, hp]

/-- The normal equation changes its sign with the section. -/
theorem normalEquation_neg {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) {ι : Type*}
    (u : ι → Parametrisation M) (η : SectionAlong u) :
    normalEquation α J u (-η) = -normalEquation α J u η := by
  classical
  funext k z
  have hd : alongDeriv (u k) ((-η) k) z = -alongDeriv (u k) (η k) z := by
    refine ContinuousLinearMap.ext fun h => Prod.ext ?_ ?_
    · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L h)
        (mfderiv_neg (I := 𝓘(ℝ, ℂ)) (f := fun z' => (η k z').1) (x := z))
    · show sectionDeriv _ (fun z' => -(η k z').2) z h =
        (-sectionDeriv _ (fun z' => (η k z').2) z) h
      refine congrArg (fun L : ℂ →L[ℝ] Space => L h) ?_
      have e : (fun z' => tangentCoordChange (𝓡 3) ((u k).map z').2 ((u k).map z).2
          ((u k).map z').2 (-(η k z').2)) = -(fun z' => tangentCoordChange (𝓡 3) ((u k).map z').2
          ((u k).map z).2 ((u k).map z').2 (η k z').2) := funext fun z' => map_neg _ _
      simp only [sectionDeriv]
      erw [e]
      exact mfderiv_neg (I := 𝓘(ℝ, ℂ)) (E' := Space) (f := fun z' => tangentCoordChange (𝓡 3)
        ((u k).map z').2 ((u k).map z).2 ((u k).map z').2 (η k z').2) (x := z)
  show (if z ∈ (u k).punctures then 0
    else (normalPart α J (u k) z).comp (linearisedEquation α J (u k) ((-η) k) z)) =
    -(if z ∈ (u k).punctures then 0
    else (normalPart α J (u k) z).comp (linearisedEquation α J (u k) (η k) z))
  split_ifs with h
  · simp
  · rw [← ContinuousLinearMap.comp_neg]
    congr 1
    simp only [linearisedEquation, hd]
    refine ContinuousLinearMap.ext fun h => ?_
    simp
    abel

/-- **The complex linear part**: at `b = 1` the operator commutes with the complex structures of
sections and forms, for every contact form, compatible structure and family of curves. -/
theorem normalOperator_one_rotateSection {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {ι : Type*}
    (u : ι → Parametrisation M) (η : SectionAlong u) :
    normalOperator α J u (fun _ _ => 1) (rotateSection α J u η) =
      rotateForm α J u (normalOperator α J u (fun _ _ => 1) η) := by
  have h2 : rotateSection α J u (rotateSection α J u η) = -η :=
    funext fun k => funext fun z => complexStructure_complexStructure hα hJ _ _
  have hsq : ∀ (k : ι) (z : (u k).Domain) (e : ℝ × Space),
      complexStructure α J ((u k).map z).2 (complexStructure α J ((u k).map z).2 e) = -e :=
    fun k z e => complexStructure_complexStructure hα hJ _ e
  funext k z
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [normalOperator, h2, normalEquation_neg, rotateForm, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Pi.neg_apply, neg_apply, map_neg, map_sub, map_add, map_smul,
    hsq]
  module

/-- The operator sees a section only off the punctures: two sections that agree there have the same
image, whatever their values at the punctures. -/
theorem normalOperator_eq_of_eqOn_interior {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) {ι : Type}
    (u : ι → Parametrisation M) (hu : ∀ k, T1Space (u k).Domain)
    (b : (k : ι) → (u k).Domain → ℝ) {η η' : SectionAlong u}
    (h : ∀ k, EqOn (η k) (η' k) (u k).interior) :
    normalOperator α J u b η = normalOperator α J u b η' := by
  classical
  have key : ∀ ζ ζ' : SectionAlong u, (∀ k, EqOn (ζ k) (ζ' k) (u k).interior) →
      normalEquation α J u ζ = normalEquation α J u ζ' := fun ζ ζ' hζ => by
    funext k z
    by_cases hz : z ∈ (u k).punctures
    · exact (if_pos hz).trans (if_pos hz).symm
    have hu := hu k
    have he : ζ k =ᶠ[𝓝 z] ζ' k :=
      (hζ k).eventuallyEq_of_mem ((u k).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
    have hd : alongDeriv (u k) (ζ k) z = alongDeriv (u k) (ζ' k) z :=
      congrArg₂ ContinuousLinearMap.prod (he.fun_comp Prod.fst).mfderiv_eq
        (EventuallyEq.mfderiv_eq (he.mono fun z' hz' => congrArg (fun e : ℝ × Space =>
          tangentCoordChange (𝓡 3) ((u k).map z').2 ((u k).map z).2 ((u k).map z').2 e.2) hz'))
    simp only [normalEquation, linearisedEquation, hd, he.eq_of_nhds]
  funext k z
  simp only [normalOperator, key η η' h, key (rotateSection α J u η) (rotateSection α J u η')
    fun k z hz => congrArg (complexStructure α J ((u k).map z).2) (h k hz)]

/-! ### Normal values and the Reeb vector -/

/-- The values are normal: for a contact form and a compatible structure, at a point where a curve
is holomorphic and immersed, the projection to the normal plane fixes every value, and every value
is orthogonal to every tangent vector of the curve, whatever the deformation and the section. -/
theorem normalOperator_values_normal {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {ι : Type*}
    {u : ι → Parametrisation M} {k : ι} {z : (u k).Domain} (hz : (u k).IsHolomorphicAt α J z)
    (h0 : curveDeriv (u k) z 1 ≠ 0) (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u)
    (h h' : ℂ) :
    normalPart α J (u k) z (normalOperator α J u b η k z h) = normalOperator α J u b η k z h ∧
      metricForm α J ((u k).map z).2 (curveDeriv (u k) z h')
        (normalOperator α J u b η k z h) = 0 :=
  ⟨GaugeAnalysis.normalPart_normalOperator hα hJ hz h0 b η h,
    GaugeAnalysis.metricForm_normalOperator hα hJ hz h0 b η h h'⟩

/-- The values are one-forms of type `(0,1)`: for every deformation and section, turning the
tangent vector by `i` turns the value by minus the structure of the symplectisation. -/
theorem normalOperator_type_zero_one {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {ι : Type*}
    {u : ι → Parametrisation M} {k : ι} {z : (u k).Domain} (hz : (u k).IsHolomorphicAt α J z)
    (hd : DifferentiableAt ℝ (structureInChart α J ((u k).map z).2)
      (extChartAt (𝓡 3) ((u k).map z).2 ((u k).map z).2))
    (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u) (h : ℂ) :
    normalOperator α J u b η k z (Complex.I * h) =
      -complexStructure α J ((u k).map z).2 (normalOperator α J u b η k z h) :=
  GaugeAnalysis.normalOperator_mul_I hα hJ hz hd b η h

/-- The setting of the values computed here: for every `s` the saddle form is contact, its
structure compatible and the cylinder over the axis holomorphic and immersed off the punctures, so
the values of the normal operator are normal there. -/
theorem normalOperator_saddle_setting (s : ℝ) {w : ℂ} (hw : w ≠ 0)
    (b : (k : Unit) → (cyl k).Domain → ℝ) (η : SectionAlong cyl) (h : ℂ) :
    IsContactForm SolidTube.orientation (form s) ∧ IsCompatibleStructure (form s) (str s) ∧
      cylinder.IsHolomorphicAt (form s) (str s) (w : OnePoint ℂ) ∧
      curveDeriv cylinder (w : OnePoint ℂ) 1 ≠ 0 ∧
      normalPart (form s) (str s) cylinder (w : OnePoint ℂ)
          (normalOperator (form s) (str s) cyl b η () (w : OnePoint ℂ) h) =
        normalOperator (form s) (str s) cyl b η () (w : OnePoint ℂ) h := by
  have hc := SaddleTube.isContactForm_saddleForm s
  have hJ := SaddleStructure.isCompatibleStructure_structureMap s
  obtain ⟨c, hx⟩ := map_axis (w : OnePoint ℂ)
  have hv : cylinder.IsHolomorphicAt (form s) (str s) (w : OnePoint ℂ) :=
    (SaddleStructure.isHolomorphicAt_iff_standard s ⟨c, hx.symm⟩).2
      (CurrentSanity.isHolomorphicAt_cylinder 1 hw)
  have h0 : curveDeriv cylinder (w : OnePoint ℂ) 1 ≠ 0 := fun e => by
    rw [curveDeriv_cylinder hw] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e3 := congrArg (fun v : Space => v 2) e2
    simp [basisVec, Real.pi_ne_zero] at e1 e3
    exact hw (inv_eq_zero.1 (Complex.ext (by simpa using e1) (by simpa using e3)))
  exact ⟨hc, hJ, hv, h0, GaugeAnalysis.normalPart_normalOperator (u := cyl) (k := ()) hc hJ hv h0 b η h⟩

/-- So on the saddle cylinder every value lies in the plane of the tube: it has neither height nor
axis component, whatever the deformation, the section and the vector. -/
theorem normalOperator_values_planar (s : ℝ) {w : ℂ} (hw : w ≠ 0)
    (b : (k : Unit) → (cyl k).Domain → ℝ) (η : SectionAlong cyl) (h : ℂ) :
    (normalOperator (form s) (str s) cyl b η () (w : OnePoint ℂ) h).1 = 0 ∧
      (normalOperator (form s) (str s) cyl b η () (w : OnePoint ℂ) h).2 2 = 0 := by
  have hf := (normalOperator_saddle_setting s hw b η h).2.2.2.2
  generalize normalOperator (form s) (str s) cyl b η () (w : OnePoint ℂ) h = e at hf ⊢
  rw [← hf, show e = (e.1, e.2) from rfl, normalPart_cylinder s hw]
  simp

/-- The choice inside is harmless: for a contact form, with `R` any Reeb vector field, the
operator at `b = 1` commutes with the structure `(a, v) ↦ (-α v, a R + J v)` built from it. -/
theorem normalOperator_one_anyReebVector {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (R : M → Space)
    (hR : ∀ x, IsReebVector α x (R x)) {ι : Type*} (u : ι → Parametrisation M)
    (η : SectionAlong u) (k : ι) (z : (u k).Domain) (h : ℂ) :
    let T := fun (x : M) (e : ℝ × Space) =>
      ((-contactCovector α x e.2, e.1 • R x + (show Space →L[ℝ] Space from J x) e.2) : ℝ × Space)
    normalOperator α J u (fun _ _ => 1) (fun k z => T ((u k).map z).2 (η k z)) k z h =
      T ((u k).map z).2 (normalOperator α J u (fun _ _ => 1) η k z h) := by
  intro T
  have e : ∀ x q, complexStructure α J x q = T x q := fun x q => by
    simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      reebVector_eq hα (hR x), T]
    rfl
  rw [show (fun k z => T ((u k).map z).2 (η k z)) = rotateSection α J u η from
    funext fun k => funext fun z => (e _ _).symm, ← e]
  exact congrArg (fun f : FormAlong u => f k z h) (normalOperator_one_rotateSection hα hJ u η)

/-- On the cylinder the translation is tangent. -/
theorem translationField_cylinder (s : ℝ) :
    translationField (form s) (str s) cyl = 0 := by
  funext k x
  classical
  show (if x ∈ cylinder.punctures then 0
    else normalPart (form s) (str s) cylinder x (1, 0)) = 0
  split_ifs with h
  · rfl
  obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 h
  rw [normalPart_cylinder s hw]
  ext i
  · rfl
  · fin_cases i <;> simp

/-- At the centre of the disc the translation is normal. -/
theorem translationField_disc :
    translationField (form 0) (str 0) (fun _ : Unit => CurrentSanity.disc) () (0 : ℂ) =
      ((1 : ℝ), (0 : Space)) := by
  have e : translationField (form 0) (str 0) (fun _ : Unit => CurrentSanity.disc) () (0 : ℂ) =
      normalPart (form 0) (str 0) CurrentSanity.disc (0 : ℂ) (1, 0) :=
    if_neg (Finset.notMem_empty (0 : ℂ))
  rw [e]
  have h1 : (1 : ℂ) ≠ Complex.I := by
    intro h; simpa using congrArg Complex.re h
  have hc : (CurrentSanity.disc.map (0 : ℂ)).2 = SaddleTube.axis 0 := by
    show SolidTube.proj (discPoint 0) = _
    simp [SolidTube.proj, SaddleTube.axis]
    rfl
  have hd : ∀ h : ℂ, curveDeriv CurrentSanity.disc (0 : ℂ) h = (0, discPoint h) := fun h => by
    show (CurrentSanity.disc.heightDeriv (0 : ℂ) h, CurrentSanity.disc.projDeriv (0 : ℂ) h) = _
    rw [CurrentSanity.heightDeriv_disc, CurrentSanity.projDeriv_disc]
    simp [discHeight]
  simp only [normalPart, Finset.sum_pair h1, sub_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [hc, hd, hd, metricForm_axis, metricForm_axis, metricForm_axis, metricForm_axis]
  simp

/-- The length of a section of the plane. -/
theorem metricLength_planeSection (s : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    metricLength (form s) (str s) ((cyl ()).map (w : OnePoint ℂ)).2
      (planeSection f () (w : OnePoint ℂ)) = ‖f w‖ := by
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  rw [hc, metricLength_axis, Complex.norm_def, Complex.normSq_apply]
  congr 1
  show (0 : ℝ) ^ 2 + ((!₂[(f w).re, (f w).im, 0] : Space) 0 ^ 2 +
    (!₂[(f w).re, (f w).im, 0] : Space) 1 ^ 2 + (!₂[(f w).re, (f w).im, 0] : Space) 2 ^ 2) = _
  simp [sq]

/-- A bounded section that is zero up the cylinder is admitted. -/
theorem planeSection_mem (s : ℝ) {f : ℂ → ℂ} (hf : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ f w)
    (hle : ∀ w, ‖f w‖ ≤ 1) (hvan : ∀ w, 0 ≤ Real.log ‖w‖ → f w = 0) :
    planeSection f ∈ normalSections (form s) (str s) cyl := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  intro k
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    ⟨1, one_pos, 0, fun x hx ha => ?_⟩, fun ε hε => ⟨1, fun x hx ha => ?_⟩⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hw : w = 0 := by
        by_contra h
        exact (mem_interior_iff.2 ⟨w, h, rfl⟩) hx
      subst hw
      show ((0 : ℝ), (!₂[(f 0).re, (f 0).im, 0] : Space)) = 0
      rw [hvan 0 (by simp)]
      ext i
      · rfl
      · fin_cases i <;> simp
  · have e : (fun z' : cylinder.Domain => (planeSection f () z').1) = fun _ => (0 : ℝ) := by
      funext y
      induction y using OnePoint.rec <;> rfl
    exact (e ▸ contMDiff_const).contMDiffOn x hx
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    exact (contMDiffAt_of_coe (contMDiffAt_plane hw (hf w hw))).contMDiffWithinAt
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    show normalPart (form s) (str s) cylinder (w : OnePoint ℂ) (0, _) = _
    rw [normalPart_cylinder s hw]
    rfl
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    erw [height] at ha
    erw [metricLength_planeSection]
    rw [hvan w (by rcases (div_nonneg_iff.1 ha) with h | h; exacts [h.1, absurd h.2 hp.not_ge])]
    simp
  · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
    erw [metricLength_planeSection]
    refine (hle w).trans ?_
    rw [one_mul]
    exact Real.one_le_exp (by nlinarith)

/-- Example: bounded at the lower end and zero up the cylinder is an admitted section. -/
theorem bump_mem (s : ℝ) : planeSection bump ∈ normalSections (form s) (str s) cyl := by
  refine planeSection_mem s (fun w hw => ?_) (fun w => ?_) fun w hw => ?_
  · exact (Complex.ofRealCLM.contDiff.contDiffAt).comp w (Real.smoothTransition.contDiffAt.comp w
      ((contDiffAt_id.norm ℝ hw).log (norm_ne_zero_iff.2 hw)).neg)
  · rw [bump, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [bump, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hw)]
    rfl

/-- Non-example: bounded at the upper end is not admitted. -/
theorem constant_notMem (s : ℝ) :
    planeSection (fun _ => 1) ∉ normalSections (form s) (str s) cyl := by
  intro h
  obtain ⟨-, -, -, -, ⟨δ, hδ, C, hC⟩, -⟩ := h ()
  set n : ℝ := |C| / δ + 1
  have hn : 0 < n := by positivity
  have hw : (Real.exp (2 * Real.pi * n) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hlog : Real.log ‖(Real.exp (2 * Real.pi * n) : ℂ)‖ / (2 * Real.pi) = n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
    field_simp
  have := hC _ (mem_interior_iff.2 ⟨_, hw, rfl⟩) (by erw [height, hlog]; exact hn.le)
  erw [height, hlog, metricLength_planeSection] at this
  rw [norm_one] at this
  have h1 : Real.exp (δ * n) ≤ C := by
    have e : Real.exp (δ * n) * Real.exp (-δ * n) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (δ * n)]
  have h2 := Real.add_one_le_exp (δ * n)
  have h3 : δ * n = |C| + δ := by simp only [n]; field_simp
  linarith [le_abs_self C]

/-- Non-example: a section tangent to the cylinder is not admitted. -/
theorem tangent_notMem (s : ℝ) :
    (fun _ _ => ((1 : ℝ), (0 : Space))) ∉ normalSections (form s) (str s) cyl := by
  intro h
  have e := (h ()).2.2.2.1 one (mem_interior_iff.2 ⟨1, one_ne_zero, rfl⟩)
  erw [normalPart_cylinder s one_ne_zero] at e
  simpa using congrArg Prod.fst e

/-- Only points off the punctures give forms. -/
theorem eval_puncture_notMem :
    (fun η : SectionAlong cyl => (η () OnePoint.infty).1) ∉ normalForms cyl := by
  classical
  rintro ⟨k, z, hz, l, hl⟩
  have := congrFun hl (fun _ x => if x = OnePoint.infty then (1, 0) else 0)
  obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hz
  beta_reduce at this
  erw [if_pos rfl] at this
  erw [if_neg (OnePoint.coe_ne_infty w), map_zero] at this
  exact one_ne_zero this

/-- The zero form is admitted. -/
theorem zero_mem_normalTargets (s : ℝ) :
    (0 : FormAlong cyl) ∈ normalTargets (form s) (str s) cyl := by
  intro k
  refine ⟨fun _ _ => rfl, fun z₀ hz₀ => ?_, fun z hz h => ⟨map_zero _, ?_⟩,
    ⟨1, one_pos, 0, fun z hz h _ => ?_⟩, fun ε hε => ⟨0, fun z hz h _ => ?_⟩⟩
  · intro S
    refine ⟨contMDiffOn_const, fun w hw => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := mem_interior_iff.1 hz₀
    have e : chartAt ℂ ((v₀ : OnePoint ℂ)) = Canon.Models.RiemannSphereOnePoint.chartZero := rfl
    have hsym : (chartAt ℂ (show cylinder.Domain from (v₀ : OnePoint ℂ))).symm =
        fun w : ℂ => (show cylinder.Domain from (w : OnePoint ℂ)) := by
      funext w
      show Canon.Models.RiemannSphereOnePoint.chartZero.symm w = _
      rw [Canon.Models.RiemannSphereOnePoint.chartZero_symm_apply]
    have hw0 : w ≠ 0 := by
      have h2 : ((chartAt ℂ (show cylinder.Domain from (v₀ : OnePoint ℂ))).symm w) ∈
          cylinder.interior := hw.2
      rw [hsym] at h2
      obtain ⟨v, hv, hv'⟩ := mem_interior_iff.1 h2
      exact (OnePoint.coe_injective hv') ▸ hv
    refine ((contMDiffAt_plane (f := fun _ => 0) hw0 contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)).contMDiffWithinAt
    show (⟨(cylinder.map ((chartAt ℂ (show cylinder.Domain from
      (v₀ : OnePoint ℂ))).symm v)).2, _⟩ : TangentBundle (𝓡 3) SolidTube) = _
    rw [hsym]
    congr 1
    show (0 : Space) = (!₂[(0 : ℂ).re, (0 : ℂ).im, 0] : Space)
    ext i
    fin_cases i <;> simp
  · simp
  · simp [metricLength, metricForm]
  · simp [metricLength, metricForm]

/-- Non-examples: neither a section that grows exponentially down the cylinder, however slowly
against larger exponents, nor one with a kink is admitted. -/
theorem growth_kink_notMem (s : ℝ) :
    planeSection (fun w => bump w * ((‖w‖⁻¹ : ℝ) : ℂ)) ∉ normalSections (form s) (str s) cyl ∧
      planeSection (fun w => bump w * ((|w.im| : ℝ) : ℂ)) ∉ normalSections (form s) (str s) cyl :=
  ⟨GaugeAnalysis.growth_notMem_normalSections s, GaugeAnalysis.kink_notMem_normalSections s⟩

/-- Non-example: a form of type `(1,0)` is not admitted. -/
theorem linear_notMem (s : ℝ) :
    (fun _ x => OnePoint.rec (0 : ℂ →L[ℝ] ℝ × Space)
      (fun _ => (0 : ℂ →L[ℝ] ℝ).prod (Complex.reCLM.smulRight (basisVec 0) +
        Complex.imCLM.smulRight (basisVec 1))) x) ∉ normalTargets (form s) (str s) cyl := by
  intro h
  obtain ⟨c, hc⟩ := map_axis one
  have e := ((h ()).2.2.1 one (mem_interior_iff.2 ⟨1, one_ne_zero, rfl⟩) 1).2
  rw [hc] at e
  have e' : ((0 : ℝ), (!₂[0, 1, 0] : Space)) = -((0 : ℝ), (!₂[0, 1, 0] : Space)) := by
    refine Eq.trans (Prod.ext ?_ ?_) (e.trans ?_)
    · rfl
    · show (!₂[0, 1, 0] : Space) = (Complex.I * 1).re • basisVec 0 + (Complex.I * 1).im • basisVec 1
      ext i; fin_cases i <;> simp [basisVec]
    · refine congrArg (fun q : ℝ × Space => -q) ((complexStructure_axis s c _ _).trans ?_)
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · show -((1 : ℂ).re • basisVec 0 + (1 : ℂ).im • basisVec 1 : Space) 2 = (0 : ℝ)
        simp [basisVec]
      · fin_cases i <;> simp [basisVec]
  have h1 := congrArg (fun q : ℝ × Space => q.2 1) e'
  simp at h1
  norm_num at h1

end FarFloer.Taubes.NormalOperatorSanity

end
