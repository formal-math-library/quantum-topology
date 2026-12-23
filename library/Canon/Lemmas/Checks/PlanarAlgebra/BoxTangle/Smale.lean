/-
Smale's theorem for the standard boxes.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy

/-!
# Smale's theorem for the standard boxes

A diffeomorphism of the plane that moves only points of a compact set in the interior of a standard
box is the end of a smooth isotopy that fixes the boundary of the box.

## Main results

* `Checks.BoxTangle.exists_isBoxIsotopy`: the isotopy.
-/

open Set PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-- **Smale's theorem for the standard boxes.** -/
theorem exists_isBoxIsotopy {k : ℕ} {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ) (h : IsInside k φ) :
    ∃ Φ, IsBoxIsotopy k Φ ∧ ∀ z, Φ 1 z = φ z := by
  obtain ⟨C, hCk, hC, hfix⟩ := h
  set a : ℝ := ((k : ℝ) + 1) / 2 with ha
  have ha0 : 0 < a := by positivity
  have hadd : ContDiff ℝ ∞ fun z : ℂ => z + a := contDiff_id.add contDiff_const
  have hsub : ContDiff ℝ ∞ fun z : ℂ => z - a := contDiff_id.sub contDiff_const
  obtain ⟨K, K', hK, hK', hinv, h0, h1, D, -, hD, hKD⟩ :=
    BordismPresentation.isotopicToIdIn_between ha0 (g := fun _ => 0) (T := fun _ => 1)
      (C := (fun z : ℂ => z - a) '' C) (F := fun z => φ (z + a) - a)
      (F' := fun z => φ.symm (z + a) - a) contDiffOn_const contDiffOn_const
      (fun _ _ => one_pos) (hC.image hsub.continuous) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_interior_standardBox.1 (hCk hz)
        refine ⟨?_, by simpa using h3, by simpa using h4⟩
        simp only [Complex.sub_re, Complex.ofReal_re, mem_Ioo]
        constructor <;> linarith)
      (hsub.comp (hφ.1.comp hadd)) (hsub.comp (hφ.2.1.comp hadd)) (fun z => by simp)
      (fun z => by simp) fun z hz => by
        rw [hfix _ fun h => hz ⟨_, h, add_sub_cancel_right z (a : ℂ)⟩, add_sub_cancel_right]
  have hfam : ∀ t : ℝ, ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧
      ∀ z, F z = K (t, z - a) + a := fun t => by
    have hm : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 * t, p.2 - (a : ℂ)) :=
      (contDiff_fst.mul contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
    obtain ⟨F, hF, hFe⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy
      (Φ := fun p => K (p.1 * t, p.2 - a) + a) (Ψ := fun p => K' (p.1 * t, p.2 - a) + a)
      ((hK.comp hm).add contDiff_const) ((hK'.comp hm).add contDiff_const)
      (fun s z => by simp [hinv]) fun z => by simp [h0]
    exact ⟨F, hF, fun z => by rw [hFe, one_mul]⟩
  choose Φ hΦ hΦK using hfam
  refine ⟨Φ, ⟨?_, fun t => ⟨(hΦ t).1, (hΦ t).2, (hΦ t).3⟩, fun z => by simp [hΦK, h0],
    fun t z hz => ?_⟩, fun z => by simp [hΦK, h1]⟩
  · simp only [hΦK]
    exact (hK.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  · rw [hΦK, hKD, sub_add_cancel]
    refine fun h => hz.2 (mem_interior_standardBox.2 ?_)
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hD h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h2 h3 h4 h5
    exact ⟨⟨by linarith, by linarith⟩, h4, h5⟩

end Checks.BoxTangle
