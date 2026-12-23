/-
Coordinates along a strip of a banded graph drawn in the plane.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Glue
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Spine
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Pieces
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Skein.StripGraph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# A strip drawn in the plane

A strip of a banded graph, carried into the plane by an embedding of the surface, extends, after
a change of sign of its second coordinate, to orientation preserving coordinates near it.

## Main results

* `Standardisation.Extraction.exists_band_coordinate`: the coordinates.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold ContDiff Topology

namespace Standardisation.Extraction

/-- **Coordinates along a strip.**  An embedded strip, drawn in the plane by an embedding, is
the middle of a band with positive Jacobian, up to the sign of its second coordinate. -/
theorem exists_band_coordinate {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {f : ℝ × ℝ → F}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (Icc 0 1 ×ˢ Icc (-1) 1))
    (himm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (Icc 0 1 ×ˢ Icc (-1) 1) q))
    (hinj : InjOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {e : F → ℂ}
    (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (heinj : Injective e) :
    ∃ (sgn : ℝ) (E : ℂ → ℂ) (O : Set ℂ), (sgn = 1 ∨ sgn = -1) ∧ IsOpen O ∧ bandCore ⊆ O ∧
      ContDiffOn ℝ ∞ E O ∧ InjOn E O ∧ (∀ z ∈ O, 0 < (fderiv ℝ E z).det) ∧
      MapsTo E O (range e) ∧ ∀ z ∈ bandCore, E z = e (f (z.re, sgn * z.im)) := by
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have hR : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hef : ContDiffOn ℝ ∞ (e ∘ f) R :=
    contMDiffOn_iff_contDiffOn.1 (he.contMDiff.comp_contMDiffOn hf)
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn (e ∘ f) hef
  set G : ℂ → ℂ := g ∘ Complex.equivRealProdCLM
  have hG : ContDiff ℝ ∞ G := hg.comp Complex.equivRealProdCLM.contDiff
  have hmem : ∀ z : ℂ, z ∈ bandCore ↔ Complex.equivRealProdCLM z ∈ R := fun z => Iff.rfl
  -- the Jacobian does not vanish on the strip
  have hne : ∀ z ∈ bandCore, (fderiv ℝ G z).det ≠ 0 := fun z hz => by
    have hq := (hmem z).1 hz
    have h1 : fderiv ℝ g (Complex.equivRealProdCLM z) =
        fderivWithin ℝ (e ∘ f) R (Complex.equivRealProdCLM z) :=
      (fderivWithin_eq_fderiv (hR _ hq) (hg.differentiable (by simp) _)).symm.trans
        (fderivWithin_congr (fun q hq => hgf q hq) (hgf _ hq))
    have h2 : Injective (fderivWithin ℝ (e ∘ f) R (Complex.equivRealProdCLM z)) := by
      rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin _
        ((he.contMDiff _).mdifferentiableAt (by simp))
        ((hf _ hq).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hR _ hq))]
      exact ((he _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (himm _ hq)
    have h3 : Injective (fderiv ℝ G z) := by
      rw [fderiv_comp z (hg.differentiable (by simp) _)
        Complex.equivRealProdCLM.differentiableAt, h1, ContinuousLinearEquiv.fderiv]
      exact h2.comp Complex.equivRealProdCLM.injective
    have h4 : IsUnit ((fderiv ℝ G z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
      (Module.End.isUnit_iff _).2 ⟨h3, LinearMap.surjective_of_injective h3⟩
    exact (LinearMap.isUnit_iff_isUnit_det _).1 h4 |>.ne_zero
  have hpre : IsPreconnected bandCore :=
    (((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage imLm)).isPreconnected
  have h0 : (0 : ℂ) ∈ bandCore := by
    rw [bandCore, mem_reProdIm]
    norm_num
  have hcont : Continuous fun z => (fderiv ℝ G z).det :=
    ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv (by simp))
  obtain ⟨sgn, K, hs, hKd, hKG⟩ : ∃ (sgn : ℝ) (K : ℂ → ℂ), (sgn = 1 ∨ sgn = -1) ∧
      (ContDiff ℝ ∞ K ∧ ∀ z ∈ bandCore, 0 < (fderiv ℝ K z).det) ∧
      ∀ z, K z = g (z.re, sgn * z.im) := by
    rcases (hne 0 h0).lt_or_gt with h | h
    · refine ⟨-1, G ∘ Complex.conjCLE, Or.inr rfl, ⟨hG.comp Complex.conjCLE.contDiff,
        fun z hz => ?_⟩, fun z => by simp [G, Complex.equivRealProdCLM_apply]⟩
      have hz' : Complex.conjCLE z ∈ bandCore := by
        rw [bandCore, mem_reProdIm] at hz ⊢
        exact ⟨by simpa using hz.1, by constructor <;> simp <;> linarith [hz.2.1, hz.2.2]⟩
      have hlt : (fderiv ℝ G (Complex.conjCLE z)).det < 0 := by
        by_contra hle
        obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value h0 hz' hcont.continuousOn
          ⟨h.le, not_lt.1 hle⟩
        exact hne w hw hw0
      rw [fderiv_comp z (hG.differentiable (by simp) _) Complex.conjCLE.differentiableAt,
        ContinuousLinearEquiv.fderiv, Canon.det_clm_comp]
      have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
      rw [hconj]
      linarith
    · refine ⟨1, G, Or.inl rfl, ⟨hG, fun z hz => ?_⟩, fun z => by
        simp [G, Complex.equivRealProdCLM_apply]⟩
      by_contra hle
      obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value hz h0 hcont.continuousOn
        ⟨not_lt.1 hle, h.le⟩
      exact hne w hw hw0
  have hKf : ∀ z ∈ bandCore, K z = e (f (z.re, sgn * z.im)) ∧ (z.re, sgn * z.im) ∈ R := by
    intro z hz
    rw [bandCore, mem_reProdIm] at hz
    have hq : (z.re, sgn * z.im) ∈ R := by
      refine ⟨hz.1, ?_⟩
      rcases hs with rfl | rfl <;> constructor <;> linarith [hz.2.1, hz.2.2]
    exact ⟨(hKG z).trans (hgf _ hq), hq⟩
  obtain ⟨N, E, hN, hsub, hE, hEinj, hEdet, hEK⟩ := exists_embedding_glue
    (K := fun _ : Unit => bandCore) (O := fun _ => univ) (f := fun _ => K)
    (fun _ => isCompact_bandCore) (fun _ => isOpen_univ) (fun _ => subset_univ _)
    (fun _ => hKd.1.contDiffOn) (fun _ => hKd.2) (fun _ _ _ _ => EventuallyEq.rfl)
    fun _ _ x hx y hy hxy => by
      rw [(hKf x hx).1, (hKf y hy).1] at hxy
      have hh := hinj (hKf x hx).2 (hKf y hy).2 (heinj hxy)
      simp only [Prod.mk.injEq] at hh
      refine Complex.ext hh.1 ?_
      rcases hs with rfl | rfl <;> linarith [hh.2]
  have hval : ∀ z ∈ bandCore, E z = e (f (z.re, sgn * z.im)) := fun z hz =>
    (hEK () z hz).eq_of_nhds.trans (hKf z hz).1
  refine ⟨sgn, E, N ∩ E ⁻¹' range e, hs,
    hE.continuousOn.isOpen_inter_preimage hN he.isOpenMap.isOpen_range,
    fun z hz => ⟨hsub (mem_iUnion.2 ⟨(), hz⟩), _, (hval z hz).symm⟩,
    hE.mono inter_subset_left, hEinj.mono inter_subset_left, fun z hz => hEdet z hz.1,
    fun z hz => hz.2, hval⟩

end Standardisation.Extraction
