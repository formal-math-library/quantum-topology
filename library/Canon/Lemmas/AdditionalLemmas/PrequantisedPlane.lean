/-
The prequantum bundle of the plane, its Gaussian sections and an operator that solves Hitchin's
equation at them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic

/-!
# The prequantised plane

The circle bundle `ℂ × ℝ` over the plane, with the angle as second coordinate and the connection
`dt - π (x dy - y dx)`, has the curvature form `2π dx ∧ dy`.  The Gaussian is a holomorphic section
of its powers, and a second order operator solves Hitchin's equation at the Gaussian for the shear
`J' z = -conj z` of the complex structure.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace AdditionalLemmas.PrequantisedPlane

/-- The connection form `dt - π (x dy - y dx)` of the circle bundle over the plane, in the
angle. -/
def planeForm : Π p : ℂ × ℝ, TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] ℝ :=
  fun p => ContinuousLinearMap.snd ℝ ℂ ℝ -
    π • ((p.1.re • Complex.imCLM - p.1.im • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))

/-- The Gaussian `exp(a|z|² - ikt)` over the plane. -/
def planeSection (k : ℕ) (a : ℝ) (p : ℂ × ℝ) : ℂ :=
  Complex.exp ((a * (p.1.re * p.1.re + p.1.im * p.1.im) : ℝ) - ((k : ℝ) * p.2 : ℝ) * Complex.I)

/-- The area form of the plane. -/
def planeArea (A B : ℂ) : ℝ :=
  A.re * B.im - A.im * B.re

/-- The derivative `∇_{∂/∂z}` of the sections of the `k`-th power over the plane. -/
def planeDz (k : ℕ) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k f p ((1, 0) : ℂ × ℝ) -
    Complex.I * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k f p ((Complex.I, 0) : ℂ × ℝ)) / 2

/-- The operator `-√-1/4πk ∇_{∂/∂z} ∇_{∂/∂z}` on the sections over the plane. -/
def planeOperator (k : ℕ) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  -Complex.I / (4 * π * k) * planeDz k (planeDz k f) p

/-- The Gaussians are smooth. -/
theorem contDiff_planeSection (k : ℕ) (a : ℝ) : ContDiff ℝ ∞ (planeSection k a) := by
  unfold planeSection
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_fst)).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).mul
      (Complex.imCLM.contDiff.comp contDiff_fst))))).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)).cexp

/-- The covariant derivative of a Gaussian. -/
theorem covDeriv_planeSection (k : ℕ) (a : ℝ) (p v : ℂ × ℝ) :
    covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k a) p v =
      ((2 * a * (p.1.re * v.1.re + p.1.im * v.1.im) : ℝ) -
        ((k : ℝ) * π * (p.1.re * v.1.im - p.1.im * v.1.re) : ℝ) * Complex.I) *
        planeSection k a p := by
  have hx := Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have hy := Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp p (((hx.mul hx).add (hy.mul hy)).const_mul a)
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp p
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p)).const_mul (k : ℝ))).mul_const Complex.I
  have h : HasFDerivAt (planeSection k a) _ p := (h1.sub h2).cexp
  have hd : fderiv ℝ (planeSection k a) p v =
      (((2 * a * (p.1.re * v.1.re + p.1.im * v.1.im) : ℝ) : ℂ) -
        ((k : ℝ) * v.2 : ℝ) * Complex.I) * planeSection k a p := by
    rw [h.fderiv]
    simp [planeSection]
    ring
  have hθ : (planeForm p v : ℝ) = v.2 - π * (p.1.re * v.1.im - p.1.im * v.1.re) := rfl
  simp only [covDeriv, mfderiv_eq_fderiv]
  change (fderiv ℝ (planeSection k a) p v : ℂ) +
    ((k : ℕ) * (planeForm p v : ℝ) : ℝ) * Complex.I * planeSection k a p = _
  rw [hd, hθ]
  push_cast
  ring

/-- The covariant derivative of the holomorphic Gaussian is `-πk z̄ dz` times it. -/
theorem covDeriv_holomorphic (k : ℕ) (p v : ℂ × ℝ) :
    covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p v =
      -((π * k : ℝ) * conj p.1 * v.1) * planeSection k (-(π * k / 2)) p := by
  rw [covDeriv_planeSection]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- The covariant derivative of a function on the plane times the holomorphic Gaussian. -/
theorem covDeriv_mul_planeSection (k : ℕ) {H : ℂ → ℂ} {p : ℂ × ℝ}
    (hH : DifferentiableAt ℝ H p.1) (v : ℂ × ℝ) :
    covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (fun q => H q.1 * planeSection k (-(π * k / 2)) q) p v =
      (fderiv ℝ H p.1 v.1 - (π * k : ℝ) * conj p.1 * v.1 * H p.1) *
        planeSection k (-(π * k / 2)) p := by
  have hH' : HasFDerivAt (fun q : ℂ × ℝ => H q.1) _ p :=
    hH.hasFDerivAt.comp p hasFDerivAt_fst
  have hs : DifferentiableAt ℝ (planeSection k (-(π * k / 2))) p :=
    (contDiff_planeSection k _).differentiable (by simp) p
  have e := FurtherTheory.Faithful.covDeriv_mul planeForm 0 k
    hH'.differentiableAt.mdifferentiableAt hs.mdifferentiableAt v
  rw [zero_add] at e
  refine e.trans ?_
  have h0 : covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm 0 (fun q : ℂ × ℝ => H q.1) p v =
      fderiv ℝ H p.1 v.1 := by
    simp [covDeriv, mfderiv_eq_fderiv, hH'.fderiv]
    rfl
  erw [h0, covDeriv_holomorphic]
  ring

/-- `∇_{∂/∂z}` of a function times the holomorphic Gaussian. -/
theorem planeDz_mul_planeSection (k : ℕ) {H : ℂ → ℂ} (hH : Differentiable ℝ H) :
    planeDz k (fun q => H q.1 * planeSection k (-(π * k / 2)) q) =
      fun q => ((fderiv ℝ H q.1 1 - Complex.I * fderiv ℝ H q.1 Complex.I) / 2 -
        (π * k : ℝ) * conj q.1 * H q.1) * planeSection k (-(π * k / 2)) q := by
  funext q
  simp only [planeDz, covDeriv_mul_planeSection k (hH q.1)]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The operator multiplies the holomorphic Gaussian by `-√-1πk z̄² / 4`. -/
theorem planeOperator_planeSection {k : ℕ} (hk : k ≠ 0) :
    planeOperator k (planeSection k (-(π * k / 2))) = fun q : ℂ × ℝ =>
      -(Complex.I * π * k / 4) * (conj q.1 * conj q.1) * planeSection k (-(π * k / 2)) q := by
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable
  have e1 : planeDz k (planeSection k (-(π * k / 2))) = fun q =>
      (-((π * k : ℝ) : ℂ) * conj q.1) * planeSection k (-(π * k / 2)) q := by
    have h := planeDz_mul_planeSection k (H := fun _ => 1) (differentiable_const _)
    simp only [one_mul] at h
    rw [h]
    funext q
    simp
  have hd : ∀ z v : ℂ, fderiv ℝ (fun z : ℂ => -((π * k : ℝ) : ℂ) * conj z) z v =
      -((π * k : ℝ) : ℂ) * conj v := fun z v => by
    have h : HasFDerivAt (fun z : ℂ => -((π * k : ℝ) : ℂ) * conj z) _ z :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)).const_mul _
    rw [h.fderiv]
    simp
  funext q
  rw [planeOperator, e1,
    planeDz_mul_planeSection k (H := fun z => -((π * k : ℝ) : ℂ) * conj z) (hc.const_mul _)]
  simp only [hd, map_one, Complex.conj_I]
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The operator solves Hitchin's equation at the holomorphic Gaussian for the shear
`J' z = -conj z` of the complex structure of the plane. -/
theorem satisfiesDeformationEquation_planeOperator {k : ℕ} (hk : k ≠ 0) (p : ℂ × ℝ) :
    SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z) (fun z => -(conj z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (planeOperator k (planeSection k (-(π * k / 2)))) p) := by
  intro w w' w'' h1 h2
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable
  have hd : ∀ z v : ℂ, fderiv ℝ (fun z : ℂ => -(Complex.I * π * k / 4) * (conj z * conj z)) z v =
      -(Complex.I * π * k / 2) * (conj z * conj v) := fun z v => by
    have hz := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)
    have h : HasFDerivAt (fun z : ℂ => -(Complex.I * π * k / 4) * (conj z * conj z)) _ z :=
      (hz.mul hz).const_mul _
    rw [h.fderiv]
    simp
    ring
  have e := fun v => covDeriv_mul_planeSection k (p := p)
    (H := fun z : ℂ => -(Complex.I * π * k / 4) * (conj z * conj z))
    (((hc.mul hc).const_mul _) p.1) v
  rw [planeOperator_planeSection hk, covDeriv_holomorphic, e, e, hd, hd, h1, h2]
  simp only [map_mul, Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end AdditionalLemmas.PrequantisedPlane

end
