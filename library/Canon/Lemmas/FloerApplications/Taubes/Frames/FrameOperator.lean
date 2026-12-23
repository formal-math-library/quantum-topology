/-
The normal operator of a curve in a frame of the normal bundle.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Quotient
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothEquation

/-!
# The normal operator in a frame

In a frame `e` of the normal bundle of an immersed curve and a vector field `X` on the surface the
normal operator is an operator of Cauchy–Riemann type on functions.

## Main definitions

* `FarFloer.Taubes.framePotential α J v e X`: its term of order zero.

## Main results

* `FarFloer.Taubes.normalOperator_frameSection`: the operator in the frame.
* `FarFloer.Taubes.contMDiffOn_framePotential`: the term of order zero is smooth.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open GaugeAnalysis (complexStructure_sq curveDeriv_mul_I linearisedEquation_mul_I metricForm_normalPart
  normalPart_complexStructure)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}
  {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}

variable (α J v e X) in
/-- The term of order zero of the normal operator in the frame `e` and the vector field `X`. -/
def framePotential (z : v.Domain) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (quotientMap α J (v.map z).2 (e z) (linearisedEquation α J v e z (X z))) +
    imCLM.smulRight (quotientMap α J (v.map z).2 (e z) (linearisedEquation α J v
      (fun y => complexStructure α J (v.map y).2 (e y)) z (X z)))

section Pointwise

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hv : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
include hα hJ hv h0

/-- The quotient by a normal vector does not change when a tangent vector is added. -/
theorem quotientMap_curveDeriv {n : ℝ × Space} (hn : normalPart α J v z n = n) (h : ℂ) :
    quotientMap α J (v.map z).2 n (curveDeriv v z h) = 0 := by
  have h1 := metricForm_normalPart hα hJ hv h0 n h
  rw [hn] at h1
  rw [quotientMap_apply, complexQuotient, metricForm_comm hα hJ, h1.1,
    metricForm_comm hα hJ _ (complexStructure α J _ n), h1.2, zero_div]
  rfl

theorem quotientMap_normalPart {n : ℝ × Space} (hn : normalPart α J v z n = n) (w : ℝ × Space) :
    quotientMap α J (v.map z).2 n (normalPart α J v z w) = quotientMap α J (v.map z).2 n w := by
  obtain ⟨h, hw⟩ := exists_add_curveDeriv (α := α) (J := J) (v := v) (z := z) w
  conv_rhs => rw [hw]
  rw [map_add, quotientMap_curveDeriv hα hJ hv h0 hn, add_zero]

/-- The normal part of a vector as a multiple of a normal vector. -/
theorem complexLine_quotientMap_eq {n : ℝ × Space} (hn : normalPart α J v z n = n) (hn0 : n ≠ 0)
    (w : ℝ × Space) :
    complexLine α J (v.map z).2 n (quotientMap α J (v.map z).2 n w) = normalPart α J v z w := by
  rw [← quotientMap_normalPart hα hJ hv h0 hn, quotientMap_apply]
  exact complexLine_complexQuotient hα hJ hv h0 hn0 hn (normalPart_normalPart hα hJ hv h0 w)

omit h0 in
theorem normalPart_complexLine (w : ℝ × Space) (c : ℂ) :
    normalPart α J v z (complexLine α J (v.map z).2 w c) =
      complexLine α J (v.map z).2 (normalPart α J v z w) c := by
  rw [complexLine_apply, complexLine_apply, map_add, map_smul, map_smul,
    normalPart_complexStructure hα hJ hv]

omit h0 in
/-- The linearised equation is a form of type `(0,1)`. -/
theorem linearisedEquation_mul (η : v.Domain → ℝ × Space) (c h : ℂ) :
    linearisedEquation α J v η z (c * h) =
      complexLine α J (v.map z).2 (linearisedEquation α J v η z h) (conj c) := by
  have hd : DifferentiableAt ℝ (structureInChart α J (v.map z).2)
      (extChartAt (𝓡 3) (v.map z).2 (v.map z).2) :=
    ((contDiffOn_structureInChart hα hJ _).contDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 3) _)).differentiableAt (by simp)
  have h1 : c * h = c.re • h + c.im • (I * h) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  rw [h1, map_add, map_smul, map_smul]
  refine (congrArg (fun w => _ + c.im • w) (linearisedEquation_mul_I hα hJ hv hd η h)).trans ?_
  rw [complexLine_apply, conj_re, conj_im, neg_smul, smul_neg]

/-- The normal part of the linearised equation along multiples of the frame. -/
theorem normalPart_linearisedEquation_complexLine (hX : X z ≠ 0)
    (hn : normalPart α J v z (e z) = e z) (hn0 : e z ≠ 0) (he : IsDifferentiableAlong v e z)
    (he' : IsDifferentiableAlong v (fun y => complexStructure α J (v.map y).2 (e y)) z)
    {f : v.Domain → ℂ} {df : ℂ →L[ℝ] ℂ} (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z df) (h : ℂ) :
    normalPart α J v z (linearisedEquation α J v
      (fun y => complexLine α J (v.map y).2 (e y) (f y)) z h) =
        complexLine α J (v.map z).2 (e z)
          ((df (X z) + I * df (I * X z) + framePotential α J v e X z (f z)) *
            conj ((X z)⁻¹ * h)) := by
  set ζ : v.Domain → ℝ × Space := fun y => complexLine α J (v.map y).2 (e y) (f y)
  let F : ℂ →L[ℝ] ℝ × Space := (normalPart α J v z).comp (linearisedEquation α J v ζ z)
  have h1 : F (X z) = complexLine α J (v.map z).2 (e z)
      (df (X z) + I * df (I * X z) + framePotential α J v e X z (f z)) := by
    have h2 := linearisedEquation_complexLine hα hJ hf.mdifferentiableAt he he' (X z)
    rw [hf.mfderiv] at h2
    change normalPart α J v z (linearisedEquation α J v ζ z (X z)) = _
    rw [← complexLine_quotientMap_eq hα hJ hv h0 hn hn0, h2]
    refine congrArg (complexLine α J (v.map z).2 (e z)) ?_
    rw [map_add, quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hn0, mul_one, map_add,
      map_smul, map_smul]
    rfl
  have h3 : h = (X z)⁻¹ * h * X z := by rw [mul_comm, mul_inv_cancel_left₀ hX]
  conv_lhs => rw [h3, linearisedEquation_mul hα hJ hv, normalPart_complexLine hα hJ hv]
  exact (congrArg (fun w => complexLine α J (v.map z).2 w (conj ((X z)⁻¹ * h))) h1).trans
    ((complexLine_complexLine hα hJ _ _ _ _).trans (congrArg _ (mul_comm _ _)))

end Pointwise

theorem IsSmoothAlong.isDifferentiableAlong {η : v.Domain → ℝ × Space} {U : Set v.Domain}
    (hU : U ∈ 𝓝 z) (hη : IsSmoothAlong v η U) : IsDifferentiableAlong v η z :=
  (hη.contMDiffAt_sectionInChart hU).mdifferentiableAt (by simp)

/-- **The normal part of the linearised equation** depends on the normal part of the section. -/
theorem quotientMap_linearisedEquation_eq [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hh : ∀ y ∈ v.interior, v.IsHolomorphicAt α J y) (hz : z ∈ v.interior)
    (hi : Function.Injective (curveDeriv v z)) {η η' : v.Domain → ℝ × Space}
    (hη : IsDifferentiableAlong v η z) (hη' : IsDifferentiableAlong v η' z)
    (h : ∀ᶠ y in 𝓝 z, normalPart α J v y (η y) = normalPart α J v y (η' y)) {n : ℝ × Space}
    (hn : normalPart α J v z n = n) (w : ℂ) :
    quotientMap α J (v.map z).2 n (linearisedEquation α J v η z w) =
      quotientMap α J (v.map z).2 n (linearisedEquation α J v η' z w) := by
  have h0 : curveDeriv v z 1 ≠ 0 := fun h => one_ne_zero (α := ℂ) (hi (h.trans (map_zero _).symm))
  let ρ (y : v.Domain) : ℝ × Space := η y + (-1 : ℝ) • η' y
  have hρ : IsDifferentiableAlong v ρ z := hη.add (hη'.smul mdifferentiableAt_const)
  have h1 (y : v.Domain) : ∃ k, ρ y = normalPart α J v y (ρ y) + curveDeriv v y k :=
    exists_add_curveDeriv _
  choose Y hY using h1
  have h2 : normalPart α J v z (linearisedEquation α J v ρ z w) = 0 := by
    refine normalPart_linearisedEquation_eq_zero hα hJ hv hh hz hi (Y := Y) ?_ ?_ ?_ w
    · filter_upwards [h] with y hy
      have h3 : normalPart α J v y (ρ y) = 0 := by
        rw [map_add, map_smul, hy]
        module
      rw [hY, h3, zero_add]
    · exact ((differentiableAt_fst (𝕜 := ℝ)).mdifferentiableAt
        (x := sectionInChart v ρ z z)).comp z hρ
    · exact ((differentiableAt_snd (𝕜 := ℝ)).mdifferentiableAt
        (x := sectionInChart v ρ z z)).comp z hρ
  have h3 : η = fun y => η' y + ρ y := funext fun y => by
    simp only [ρ]
    module
  conv_lhs => rw [h3, linearisedEquation_add hη' hρ, map_add,
    ← quotientMap_normalPart hα hJ (hh z hz) h0 hn (linearisedEquation α J v ρ z w), h2, map_zero,
    add_zero]

variable [T1Space v.Domain] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hh : ∀ z ∈ v.interior, v.IsHolomorphicAt α J z) (he : IsSmoothAlong v e v.interior)
  (he0 : ∀ z ∈ v.interior, e z ≠ 0)

include hα hJ hh he he0 in
/-- **The normal operator in a frame.** -/
theorem normalOperator_frameSection (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z))
    (hn : ∀ z ∈ v.interior, normalPart α J v z (e z) = e z) (hX : ∀ z ∈ v.interior, X z ≠ 0)
    (b : v.Domain → ℝ) {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    normalOperator α J (fun _ : Unit => v) (fun _ => b) (frameSection α J v e f) =
      frameForm α J v e X (surfaceOperator v X (fun z => framePotential α J v e X z -
        (b z / 2) • (framePotential α J v e X z +
          mulI.comp ((framePotential α J v e X z).comp mulI))) f) := by
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  refine funext fun _ => funext fun z => ContinuousLinearMap.ext fun h => ?_
  by_cases hz : z ∈ v.punctures
  · simp [normalOperator, normalEquation, rotateForm, frameForm, surfaceOperator, hz]
  have hU := hvo.mem_nhds hz
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hi z hz (h.trans (map_zero _).symm))
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z df :=
    ((hf.contMDiffAt hU).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨dg, hdg, h2⟩ : ∃ dg : ℂ →L[ℝ] ℂ, (∀ w, dg w = I * df w) ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => I * f y) z dg :=
    ⟨mulI.comp df, fun w => by simp [mulI], mulI.hasFDerivAt.hasMFDerivAt.comp z h1⟩
  have h3 {g : v.Domain → ℂ} {dg : ℂ →L[ℝ] ℂ} (hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z dg) :=
    normalPart_linearisedEquation_complexLine hα hJ (hh z hz) h0 (hX z hz) (hn z hz) (he0 z hz)
      (he.isDifferentiableAlong hU) ((he.complexStructure hα hJ hvo).isDifferentiableAlong hU) hg h
  have h4 : rotateSection α J (fun _ : Unit => v) (frameSection α J v e f) =
      frameSection α J v e fun y => I * f y :=
    funext fun _ => funext fun y => complexStructure_complexLine hα hJ _ _ _
  have h5 {g : v.Domain → ℂ} {dg : ℂ →L[ℝ] ℂ} (hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z dg) :
      normalEquation α J (fun _ : Unit => v) (frameSection α J v e g) () z h = _ :=
    (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => L h) (if_neg hz)).trans (h3 hg)
  have h6 : surfaceOperator v X (fun z => framePotential α J v e X z -
        (b z / 2) • (framePotential α J v e X z +
          mulI.comp ((framePotential α J v e X z).comp mulI))) f z =
      df (X z) + I * df (I * X z) + (framePotential α J v e X z (f z) - (b z / 2) •
        (framePotential α J v e X z (f z) + I * framePotential α J v e X z (I * f z))) :=
    (if_neg hz).trans (by simp [mulI, df])
  have h7 (g : v.Domain → ℂ) : frameForm α J v e X g () z h =
      complexLine α J (v.map z).2 (e z) (g z * conj ((X z)⁻¹ * h)) := rfl
  rw [h7, h6]
  change normalEquation α J (fun _ : Unit => v) (frameSection α J v e f) () z h - (b z / 2) •
    (normalEquation α J (fun _ : Unit => v) (frameSection α J v e f) () z h +
      complexStructure α J (v.map z).2 (normalEquation α J (fun _ : Unit => v)
        (rotateSection α J (fun _ : Unit => v) (frameSection α J v e f)) () z h)) = _
  rw [h4, h5 h1, h5 h2, complexStructure_complexLine hα hJ, ← map_add, ← map_smul, ← map_sub]
  refine congrArg (complexLine α J (v.map z).2 (e z)) ?_
  rw [hdg, hdg, real_smul, real_smul]
  linear_combination (-((b z / 2 : ℝ) : ℂ)) * conj ((X z)⁻¹ * h) *
    (df (X z) + I * df (I * X z)) * I_mul_I

include hα hJ hh he he0 in
/-- **The term of order zero is smooth.** -/
theorem contMDiffOn_framePotential [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hX : ∀ z₀, ContDiffOn ℝ ∞ (fieldInChart v X z₀)
      ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (framePotential α J v e X) v.interior := by
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  have h1 {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior) (L : ℂ →L[ℝ] ℝ) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z => L.smulRight
        (quotientMap α J (v.map z).2 (e z) (linearisedEquation α J v η z (X z)))) v.interior :=
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ L).contDiff.contMDiff.comp_contMDiffOn
      (he.contMDiffOn_quotientMap hα hJ hvo he0 (hη.linearisedEquation hα hJ hv hh hX))
  exact (h1 he reCLM).add (h1 (he.complexStructure hα hJ hvo) imCLM)

end FarFloer.Taubes
