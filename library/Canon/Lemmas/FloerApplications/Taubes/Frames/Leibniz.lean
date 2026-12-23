/-
The linearised equation of a curve along multiples of sections.
-/
import Canon.Lemmas.EmbeddedContact.Local.Coordinates
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines

/-!
# Product rules for the linearised equation

The linearised equation of a holomorphic curve is an operator of Cauchy–Riemann type: its value
along the product of a section by a function is the function times the value, plus
`df + i df ∘ i` times the section.

## Main definitions

* `FarFloer.Taubes.IsDifferentiableAlong v η z`: differentiable sections along a curve.

## Main results

* `FarFloer.Taubes.linearisedEquation_add`: sums of sections.
* `FarFloer.Taubes.linearisedEquation_complexLine`: complex multiples of a section.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}
  {η η' : v.Domain → ℝ × Space} {f : v.Domain → ℝ}

/-- The section `η` along the curve `v` in the chart at the point over `z`. -/
def sectionInChart (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z y : v.Domain) :
    ℝ × Space :=
  ((η y).1, tangentCoordChange (𝓡 3) (v.map y).2 (v.map z).2 (v.map y).2 (η y).2)

/-- The section `η` along the curve `v` is differentiable at `z`. -/
def IsDifferentiableAlong (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z : v.Domain) :
    Prop :=
  MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (sectionInChart v η z) z

theorem sectionInChart_self : sectionInChart v η z z = η z :=
  Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source _))

theorem alongDeriv_eq {L : ℂ →L[ℝ] ℝ × Space}
    (h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (sectionInChart v η z) z L) :
    alongDeriv v η z = L := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := sectionInChart v η z z)).hasMFDerivAt.comp z h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := sectionInChart v η z z)).hasMFDerivAt.comp z h
  exact ContinuousLinearMap.ext fun k =>
    Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L k) h1.mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space => L k) h2.mfderiv)

theorem IsDifferentiableAlong.hasMFDerivAt (h : IsDifferentiableAlong v η z) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (sectionInChart v η z) z (alongDeriv v η z) := by
  rw [alongDeriv_eq (MDifferentiableAt.hasMFDerivAt h)]
  exact MDifferentiableAt.hasMFDerivAt h

theorem linearisedEquation_apply (h : ℂ) : linearisedEquation α J v η z h = alongDeriv v η z h +
    complexStructure α J (v.map z).2 (alongDeriv v η z (I * h)) +
    fderiv ℝ (structureInChart α J (v.map z).2) (extChartAt (𝓡 3) (v.map z).2 (v.map z).2) (η z).2
      (curveDeriv v z (I * h)) := by
  simp [linearisedEquation, mulI]

/-- The linearised equation is additive. -/
theorem linearisedEquation_add (hη : IsDifferentiableAlong v η z)
    (hη' : IsDifferentiableAlong v η' z) (h : ℂ) :
    linearisedEquation α J v (fun y => η y + η' y) z h =
      linearisedEquation α J v η z h + linearisedEquation α J v η' z h := by
  have h1 : sectionInChart v (fun y => η y + η' y) z =
      sectionInChart v η z + sectionInChart v η' z :=
    funext fun y => Prod.ext rfl (map_add _ (η y).2 (η' y).2)
  have h2 : alongDeriv v (fun y => η y + η' y) z = alongDeriv v η z + alongDeriv v η' z :=
    alongDeriv_eq (by rw [h1]; exact hη.hasMFDerivAt.add hη'.hasMFDerivAt)
  rw [linearisedEquation_apply, linearisedEquation_apply, linearisedEquation_apply, h2]
  simp only [add_apply, Prod.snd_add, map_add]
  abel

/-- **The product rule**. -/
theorem linearisedEquation_smul (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f z)
    (hη : IsDifferentiableAlong v η z) (h : ℂ) :
    let df : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f z
    linearisedEquation α J v (fun y => f y • η y) z h = f z • linearisedEquation α J v η z h +
      (df h • η z + df (I * h) • complexStructure α J (v.map z).2 (η z)) := by
  intro df
  have h1 : sectionInChart v (fun y => f y • η y) z = fun y => f y • sectionInChart v η z y :=
    funext fun y => Prod.ext rfl (map_smul _ (f y) (η y).2)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × Space => p.1 • p.2) (f z •
      ContinuousLinearMap.snd ℝ ℝ (ℝ × Space) + (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight
        (η z)) (f z, sectionInChart v η z z) := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (f z, sectionInChart v η z z))).smul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (f z, sectionInChart v η z z)))
    rwa [sectionInChart_self] at h2 ⊢
  have h3 := h2.hasMFDerivAt.comp z (f := fun y => (f y, sectionInChart v η z y))
    ⟨hf.hasMFDerivAt.1.prodMk hη.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hη.hasMFDerivAt.2⟩
  have h4 : alongDeriv v (fun y => f y • η y) z = f z • alongDeriv v η z + df.smulRight (η z) :=
    alongDeriv_eq (by rw [h1]; exact h3)
  rw [linearisedEquation_apply, linearisedEquation_apply, h4]
  simp only [add_apply, smul_apply, Prod.smul_snd, map_add, map_smul,
    ContinuousLinearMap.smulRight_apply, smul_add]
  abel

theorem IsDifferentiableAlong.add (hη : IsDifferentiableAlong v η z)
    (hη' : IsDifferentiableAlong v η' z) : IsDifferentiableAlong v (fun y => η y + η' y) z := by
  have h1 : sectionInChart v (fun y => η y + η' y) z =
      sectionInChart v η z + sectionInChart v η' z :=
    funext fun y => Prod.ext rfl (map_add _ (η y).2 (η' y).2)
  rw [IsDifferentiableAlong, h1]
  exact (hη.hasMFDerivAt.add hη'.hasMFDerivAt).mdifferentiableAt

theorem IsDifferentiableAlong.smul (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f z)
    (hη : IsDifferentiableAlong v η z) : IsDifferentiableAlong v (fun y => f y • η y) z := by
  have h1 : sectionInChart v (fun y => f y • η y) z = fun y => f y • sectionInChart v η z y :=
    funext fun y => Prod.ext rfl (map_smul _ (f y) (η y).2)
  rw [IsDifferentiableAlong, h1]
  exact MDifferentiableAt.smul hf hη

/-- **The product rule** for complex functions. -/
theorem linearisedEquation_complexLine {g : v.Domain → ℂ}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) (hη : IsDifferentiableAlong v η z)
    (hη' : IsDifferentiableAlong v (fun y => complexStructure α J (v.map y).2 (η y)) z) (h : ℂ) :
    let dg : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
    linearisedEquation α J v (fun y => complexLine α J (v.map y).2 (η y) (g y)) z h =
      complexLine α J (v.map z).2 (η z) (dg h + I * dg (I * h)) +
        ((g z).re • linearisedEquation α J v η z h + (g z).im • linearisedEquation α J v
          (fun y => complexStructure α J (v.map y).2 (η y)) z h) := by
  intro dg
  have h1 := reCLM.hasFDerivAt.hasMFDerivAt.comp z hg.hasMFDerivAt
  have h2 := imCLM.hasFDerivAt.hasMFDerivAt.comp z hg.hasMFDerivAt
  have h3 := linearisedEquation_smul (α := α) (J := J) h1.mdifferentiableAt hη h
  have h4 := linearisedEquation_smul (α := α) (J := J) h2.mdifferentiableAt hη' h
  have h5 := linearisedEquation_add (α := α) (J := J) (hη.smul h1.mdifferentiableAt)
    (hη'.smul h2.mdifferentiableAt) h
  dsimp only at h3 h4
  rw [h1.mfderiv] at h3
  rw [h2.mfderiv] at h4
  rw [h3, h4, complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ)] at h5
  refine h5.trans ?_
  rw [complexLine_apply, add_re, add_im, I_mul_re, I_mul_im]
  change _ + ((dg h).re • η z + (dg (I * h)).re • _) +
    (_ + ((dg h).im • _ + (dg (I * h)).im • -η z)) = _
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply]
  module

end FarFloer.Taubes
