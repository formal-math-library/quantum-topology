/-
The equations of a holomorphic curve in a chart of the surface.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Adapted
import Canon.Lemmas.EmbeddedContact.MaximumPrinciple
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Holomorphic curves in a chart

Read in any chart of the punctured surface, the height `a` and the point `f` of a holomorphic curve
for the adapted structure of the hyperboloid form are smooth, satisfy `a_x = α(f_y)`,
`a_y = -α(f_x)`, and the coordinates of `f_y` in the adapted frame are those of `f_x` turned.

## Main results

* `EmbeddedContact.Hyperboloid.contDiffOn_chartHeight`, `contDiffOn_chartPoint`.
* `EmbeddedContact.Hyperboloid.chartEquations`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm FloerAnalysis

noncomputable section

namespace EmbeddedContact.Hyperboloid

variable (u : Parametrisation Space3)

/-- The part of a chart over the punctured surface. -/
def chartDomain (z₀ : u.Domain) : Set ℂ :=
  (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' u.interior

/-- The height in a chart. -/
def chartHeight (z₀ : u.Domain) (w : ℂ) : ℝ := (u.map ((chartAt ℂ z₀).symm w)).1

/-- The point in a chart. -/
def chartPoint (z₀ : u.Domain) (w : ℂ) : Space3 := (u.map ((chartAt ℂ z₀).symm w)).2

theorem isOpen_chartDomain [T1Space u.Domain] (z₀ : u.Domain) : IsOpen (chartDomain u z₀) :=
  (chartAt ℂ z₀).isOpen_inter_preimage_symm u.punctures.finite_toSet.isClosed.isOpen_compl

variable {u}

/-- The change to another chart is holomorphic where it is defined. -/
theorem contDiffOn_transition [IsManifold 𝓘(ℂ) ω u.Domain] (z₀ y : u.Domain) :
    ContDiffOn ℂ ω (chartAt ℂ y ∘ (chartAt ℂ z₀).symm)
      ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ y).source := by
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ z₀) (chart_mem_atlas ℂ y)
  have h' := (mem_groupoid_of_pregroupoid.1 h).1
  simpa [contDiffPregroupoid] using h'

/-- The height and the point in a chart are those at the point's own chart after the change. -/
theorem hasFDerivAt_chart (hu : u.IsCurve form adaptedStructure) {z₀ : u.Domain} {w : ℂ}
    (hw : w ∈ chartDomain u z₀) :
    ContDiffAt ℝ ∞ (chartHeight u z₀) w ∧ ContDiffAt ℝ ∞ (chartPoint u z₀) w ∧
      ∃ c : ℂ, (∀ e, dirDeriv e (chartHeight u z₀) w =
          u.heightDeriv ((chartAt ℂ z₀).symm w) (c * e)) ∧
        ∀ e, dirDeriv e (chartPoint u z₀) w = u.projDeriv ((chartAt ℂ z₀).symm w) (c * e) := by
  obtain ⟨-, hT2, -, hM, hs, -⟩ := hu
  set φ := chartAt ℂ z₀
  set y := φ.symm w
  set χ := chartAt ℂ y
  have hy : y ∈ χ.source := mem_chart_source ℂ y
  have hO : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have hsrc : (φ.symm ≫ₕ χ).source ∈ 𝓝 w :=
    (φ.symm ≫ₕ χ).open_source.mem_nhds ⟨hw.1, hy⟩
  have hT : ContDiffAt ℂ ω (χ ∘ φ.symm) w := (contDiffOn_transition z₀ y).contDiffAt hsrc
  have hs' := hs.contMDiffAt (hO.mem_nhds hw.2)
  have hc := hs'.continuousAt
  have hg : ContDiffAt ℝ ∞ (u.map ∘ χ.symm) (χ y) := by
    have h := (contMDiffAt_iff.1 hs').2
    simp only [mfld_simps, contDiffWithinAt_univ] at h
    exact h
  have heq : ∀ᶠ v in 𝓝 w, u.map (φ.symm v) = (u.map ∘ χ.symm) ((χ ∘ φ.symm) v) := by
    filter_upwards [hsrc] with v hv
    exact congrArg u.map (χ.left_inv hv.2).symm
  have hval : (χ ∘ φ.symm) w = χ y := rfl
  have hcomp : ContDiffAt ℝ ∞ ((u.map ∘ χ.symm) ∘ (χ ∘ φ.symm)) w :=
    hg.comp w ((hT.restrict_scalars ℝ).of_le le_top)
  have hmap : ContDiffAt ℝ ∞ (fun v => u.map (φ.symm v)) w := hcomp.congr_of_eventuallyEq heq
  refine ⟨hmap.fst, hmap.snd, deriv (χ ∘ φ.symm) w, fun e => ?_, fun e => ?_⟩
  all_goals
    have hTd : HasFDerivAt (χ ∘ φ.symm)
        (deriv (χ ∘ φ.symm) w • ContinuousLinearMap.id ℝ ℂ) w := by
      refine ((hT.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
        ?_
      ext v
      simp [mul_comm]
    have hgd := (hg.differentiableAt (by simp)).hasFDerivAt
  · have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (u.map z).1) y := by
      rw [mdifferentiableAt_iff]
      refine ⟨hc.fst, ?_⟩
      simp only [mfld_simps, differentiableWithinAt_univ]
      exact hgd.fst.differentiableAt
    have hh : u.heightDeriv y = (ContinuousLinearMap.fst ℝ ℝ Space3).comp
        (fderiv ℝ (u.map ∘ χ.symm) (χ y)) := by
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (u.map z).1) y = _
      rw [hm.mfderiv]
      simp only [mfld_simps, fderivWithin_univ]
      exact hgd.fst.fderiv
    have hd := (hgd.fst.comp w hTd).congr_of_eventuallyEq
      (f₁ := chartHeight u z₀) (heq.mono fun v hv => by
        simp only [chartHeight, Function.comp_apply] at hv ⊢
        simp [φ, hv])
    show fderiv ℝ (chartHeight u z₀) w e = _
    rw [hd.fderiv, hh]
    simp
  · have hm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (u.map z).2) y := by
      rw [mdifferentiableAt_iff]
      refine ⟨hc.snd, ?_⟩
      simp only [mfld_simps, differentiableWithinAt_univ]
      exact hgd.snd.differentiableAt
    have hh : u.projDeriv y = (ContinuousLinearMap.snd ℝ ℝ Space3).comp
        (fderiv ℝ (u.map ∘ χ.symm) (χ y)) := by
      show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (u.map z).2) y = _
      rw [hm.mfderiv]
      simp only [mfld_simps, fderivWithin_univ]
      exact hgd.snd.fderiv
    have hd := (hgd.snd.comp w hTd).congr_of_eventuallyEq
      (f₁ := chartPoint u z₀) (heq.mono fun v hv => by
        simp only [chartPoint, Function.comp_apply] at hv ⊢
        simp [φ, hv])
    show fderiv ℝ (chartPoint u z₀) w e = _
    rw [hd.fderiv, hh]
    simp

/-- In the chart at a point the differentials there are those of the chart functions. -/
theorem dirDeriv_chart_self (hu : u.IsCurve form adaptedStructure) {z : u.Domain}
    (hz : z ∈ u.interior) (e : ℂ) :
    u.heightDeriv z e = dirDeriv e (chartHeight u z) (chartAt ℂ z z) ∧
      u.projDeriv z e = dirDeriv e (chartPoint u z) (chartAt ℂ z z) := by
  obtain ⟨-, hT2, -, -, hs, -⟩ := hu
  have hO : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have hm := (hs.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  constructor
  · show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (u.map y).1) z) e = _
    rw [hm.fst.mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  · show (show ℂ →L[ℝ] Space3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (u.map y).2) z) e = _
    rw [hm.snd.mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    rfl

/-- **The equations in a chart.** -/
theorem chartEquations (hu : u.IsCurve form adaptedStructure) {z₀ : u.Domain} {w : ℂ}
    (hw : w ∈ chartDomain u z₀) :
    let p := chartPoint u z₀ w
    let fx := dirDeriv 1 (chartPoint u z₀) w
    let fy := dirDeriv Complex.I (chartPoint u z₀) w
    dirDeriv 1 (chartHeight u z₀) w = form p (fun _ => fy) ∧
      dirDeriv Complex.I (chartHeight u z₀) w = -form p (fun _ => fx) ∧
      frameCoord₁ p fy = -frameCoord₂ p fx ∧ frameCoord₂ p fy = frameCoord₁ p fx := by
  obtain ⟨-, -, c, ha, hf⟩ := hasFDerivAt_chart hu hw
  obtain ⟨-, -, -, -, -, hhol, -⟩ := hu
  intro p fx fy
  obtain ⟨h1, h2⟩ := hhol _ hw.2 (c * 1)
  obtain ⟨h3, -⟩ := hhol _ hw.2 (c * Complex.I)
  have eI : Complex.I * (c * 1) = c * Complex.I := by ring
  have eII : Complex.I * (c * Complex.I) = -(c * 1) := by
    linear_combination c * Complex.I_mul_I
  rw [eI] at h1 h2
  rw [eII, map_neg, ← ha, ← hf] at h3
  rw [← ha, ← hf] at h1
  rw [← hf, ← hf] at h2
  have hk : ∀ v, density p * triple (reeb p) (fy - adaptedTurn p fx) v = 0 := fun v =>
    (extDeriv_form p _ v).symm.trans (h2 v)
  have hlin : ∀ a b : Space3, frameCoord₁ p (a - b) = frameCoord₁ p a - frameCoord₁ p b ∧
      frameCoord₂ p (a - b) = frameCoord₂ p a - frameCoord₂ p b := fun a b => by
    constructor <;> simp [frameCoord₁, frameCoord₂, triple] <;> ring
  obtain ⟨t1, t2⟩ := frameCoord_adaptedTurn p fx
  obtain ⟨l1, l2⟩ := hlin fy (adaptedTurn p fx)
  refine ⟨neg_injective h3, h1, ?_, ?_⟩
  · have h : frameCoord₁ p (fy - adaptedTurn p fx) = 0 := by
      rw [frameCoord₁, hk, zero_div]
    linarith
  · have h : frameCoord₂ p (fy - adaptedTurn p fx) = 0 := by
      rw [frameCoord₂, show density p * triple (reeb p) (adaptedFrame₁ p) (fy - adaptedTurn p fx) =
        -(density p * triple (reeb p) (fy - adaptedTurn p fx) (adaptedFrame₁ p)) by
          simp only [triple]; ring, hk, neg_zero, zero_div]
    linarith

end EmbeddedContact.Hyperboloid

end
