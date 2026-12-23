/-
The complex structure of the base of a fibred tube.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Disc

/-!
# The base of a fibred tube

The planes across the cylinder over a closed orbit are complex lines, so at each point the structure
gives one on the quotient by them, the plane of height and angle. The graph of a complex function
over this plane is a union of holomorphic discs.

## Main definition

* `EmbeddedContact.Ends.baseStructure K p`

## Main result

* `EmbeddedContact.Ends.IsFibredTube.exists_disc`
-/

open Complex Filter Topology Function Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The structure on the plane of height and angle at the point `p`. -/
def baseStructure (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ) : ℂ →L[ℝ] ℂ :=
  equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))).comp ((K p).comp
        (reCLM.prod (imCLM.prod 0))))

theorem baseStructure_apply (p : ℝ × ℂ) (v : ℂ) : baseStructure K p v =
    (K p (v.re, v.im, 0)).1 + (K p (v.re, v.im, 0)).2.1 * I :=
  equivRealProd_symm_apply _

theorem IsTubeStructure.contDiff_baseStructure (hK : IsTubeStructure K) :
    ContDiff ℝ ∞ (baseStructure K) :=
  contDiff_const.clm_comp (contDiff_const.clm_comp (hK.contDiff.clm_comp contDiff_const))

namespace IsFibredTube

variable (hK : IsFibredTube K)
include hK

/-- The base part of the structure does not depend on the direction across the cylinder. -/
theorem base_eq (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    ((K p v).1 + (K p v).2.1 * I : ℂ) = baseStructure K p (v.1 + v.2.1 * I) := by
  have h1 : v = (v.1, v.2.1, 0) + (0, 0, v.2.2) := by ext <;> simp
  rw [baseStructure_apply]
  conv_lhs => rw [h1, map_add, hK.apply_fibre]
  simp

theorem baseStructure_apply_apply (p : ℝ × ℂ) (v : ℂ) :
    baseStructure K p (baseStructure K p v) = -v := by
  rw [baseStructure_apply p v, ← hK.base_eq, hK.apply_apply]
  apply Complex.ext <;> simp

theorem baseStructure_one_im_pos (p : ℝ × ℂ) : 0 < (baseStructure K p 1).im := by
  have h0 (p : ℝ × ℂ) : (baseStructure K p 1).im ≠ 0 := fun h => by
    have h1 : baseStructure K p 1 = (baseStructure K p 1).re • 1 := by
      apply Complex.ext <;> simp [h]
    have h2 := hK.baseStructure_apply_apply p 1
    rw [h1, map_smul, h1] at h2
    have h3 := congrArg Complex.re h2
    simp at h3
    nlinarith [sq_nonneg (baseStructure K p 1).re]
  have h1 : Continuous fun p => (baseStructure K p 1).im :=
    Complex.continuous_im.comp
      ((hK.contDiff_baseStructure.continuous).clm_apply continuous_const)
  by_contra h2
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨p, not_lt.1 h2⟩
    ⟨(0, 0), by simp [baseStructure_apply, hK.apply_height]⟩
  exact h0 q hq

/-- **The graph of a complex function** over the base is a union of holomorphic discs. -/
theorem exists_disc {f : ℝ × ℝ → ℂ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hL : ∀ x ∈ O, IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) {x₀ : ℝ × ℝ} (hx : x₀ ∈ O) :
    ∃ φ : ℂ → ℝ × ℝ × ℂ, ContDiffOn ℝ ∞ φ (ball 0 1) ∧ φ 0 = (x₀.1, x₀.2, f x₀) ∧
      map (fun ζ => ((φ ζ).1, (φ ζ).2.1)) (𝓝 0) = 𝓝 x₀ ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
        ((φ ζ).1, (φ ζ).2.1) ∈ O ∧ (φ ζ).2.2 = f ((φ ζ).1, (φ ζ).2.1) ∧
        ((fderiv ℝ φ ζ 1).1, (fderiv ℝ φ ζ 1).2.1) ≠ 0 ∧
        fderiv ℝ φ ζ I = K (φ ζ).2 (fderiv ℝ φ ζ 1) := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hfe : ContDiffOn ℝ ∞ (fun z => f (e z)) (e ⁻¹' O) :=
    hf.comp e.contDiff.contDiffOn fun z hz => hz
  obtain ⟨b, hb, hbO, hb0, hbm, hbJ⟩ := FloerAnalysis.Beltrami.exists_holomorphic_disc
    (hO.preimage e.continuous) (j := fun z => baseStructure K (z.im, f (e z)))
    (hK.contDiff_baseStructure.comp_contDiffOn (imCLM.contDiff.contDiffOn.prodMk hfe))
    (fun z _ => hK.baseStructure_apply_apply _) (fun z _ => hK.baseStructure_one_im_pos _)
    (z₀ := e.symm x₀) (by simpa using hx)
  refine ⟨fun ζ => ((b ζ).re, (b ζ).im, f (e (b ζ))), (reCLM.contDiff.comp_contDiffOn hb).prodMk
    ((imCLM.contDiff.comp_contDiffOn hb).prodMk (hfe.comp hb hbO)), ?_, ?_, fun ζ hζ =>
      ⟨hbO hζ, rfl, ?_⟩⟩
  · have h1 : e (b 0) = x₀ := by rw [hb0, e.apply_symm_apply]
    rw [← h1]
    rfl
  · have h1 : map (e ∘ b) (𝓝 0) = 𝓝 x₀ := by
      rw [← map_map, hbm, ← e.coe_toHomeomorph, e.toHomeomorph.map_nhds_eq]
      simp
    exact h1
  · have h1 := ((hb.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hζ)).hasFDerivAt
    have h2 := ((hf.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hbO hζ))).hasFDerivAt
    have h3 : HasFDerivAt (fun ζ => f (e (b ζ))) _ ζ := h2.comp ζ (e.hasFDerivAt.comp ζ h1)
    have h3 (v : ℂ) : fderiv ℝ (fun ζ => ((b ζ).re, (b ζ).im, f (e (b ζ)))) ζ v =
        ((fderiv ℝ b ζ v).re, (fderiv ℝ b ζ v).im, fderiv ℝ f (e (b ζ)) (e (fderiv ℝ b ζ v))) :=
      DFunLike.congr_fun ((reCLM.hasFDerivAt.comp ζ h1).prodMk
        ((imCLM.hasFDerivAt.comp ζ h1).prodMk h3)).fderiv v
    obtain ⟨h4, h5⟩ := hbJ ζ hζ
    rw [h3, h3]
    refine ⟨fun h => h4 (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)), ?_⟩
    obtain ⟨w, hw⟩ := hL _ (hbO hζ) (e (fderiv ℝ b ζ 1))
    have h6 := hK.base_eq ((b ζ).im, f (e (b ζ))) ((fderiv ℝ b ζ 1).re, (fderiv ℝ b ζ 1).im,
      fderiv ℝ f (e (b ζ)) (e (fderiv ℝ b ζ 1)))
    have h7 : K ((b ζ).im, f (e (b ζ))) ((fderiv ℝ b ζ 1).re, (fderiv ℝ b ζ 1).im,
      fderiv ℝ f (e (b ζ)) (e (fderiv ℝ b ζ 1))) = (w.1, w.2, fderiv ℝ f (e (b ζ)) w) := hw
    rw [h7] at h6 ⊢
    have h8 : e (fderiv ℝ b ζ I) = w := by
      rw [h5, ← re_add_im (fderiv ℝ b ζ 1), ← h6]
      exact Prod.ext (by simp [e]) (by simp [e])
    rw [h8, ← h8]
    rfl

end IsFibredTube

end EmbeddedContact.Ends
