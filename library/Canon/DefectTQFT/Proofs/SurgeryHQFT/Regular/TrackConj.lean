/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndSmoothing
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Lemmas.CGP.CylinderGraph

/-!
# Smoothing tracks read through diffeomorphisms

A smoothing track read through a diffeomorphism that carries marked points to marked points is a
smoothing track.

## Main results

* `DefectTQFT.IsSmoothingTrack.conj`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe u

namespace DefectTQFT

variable {C : Type u}

/-- **A smoothing track read through a diffeomorphism.** -/
theorem IsSmoothingTrack.conj {R S : DecoratedSurface C}
    {q : ℝ → R.surface.carrier → R.surface.carrier} (hq : IsSmoothingTrack R q)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)
    (hm : MarkedPoint.map f '' S.marks = R.marks) :
    IsSmoothingTrack S fun t y => f.symm (q t (f y)) := by
  have hmem : ∀ p ∈ S.marks, MarkedPoint.map f p ∈ R.marks := fun p hp =>
    hm ▸ mem_image_of_mem _ hp
  refine ⟨f.symm.continuous.comp (hq.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd))),
    fun t => f.symm.bijective.comp ((hq.bijective t).comp f.bijective),
    fun t ht y => by rw [hq.eq_id t ht, f.symm_apply_apply],
    fun t ht => by rw [hq.eq_one t ht], fun p hp t => ?_, fun p hp t v => ?_, fun p hp t => ?_⟩
  · rw [show f p.pt = (MarkedPoint.map f p).pt from rfl, hq.apply_pt _ (hmem p hp) t]
    exact f.symm_apply_apply p.pt
  · have hfx : MDifferentiableAt (𝓡 2) (𝓡 2) f p.pt := f.mdifferentiable (by simp) _
    have hqx : MDifferentiableAt (𝓡 2) (𝓡 2) (q t) (f p.pt) :=
      hq.mdifferentiableAt (hmem p hp) t
    have hfy : MDifferentiableAt (𝓡 2) (𝓡 2) f.symm (q t (f p.pt)) :=
      f.symm.mdifferentiable (by simp) _
    have e₁ := mfderiv_comp_apply p.pt (g := q t) hqx hfx v
    have e₂ := mfderiv_comp_apply p.pt (g := f.symm) hfy (hqx.comp p.pt hfx) v
    refine e₂.trans ?_
    rw [e₁]
    refine (congrArg _ (hq.mfderiv_eq _ (hmem p hp) t _)).trans ?_
    rw [show (q t ∘ f) p.pt = f p.pt from hq.apply_pt _ (hmem p hp) t]
    exact CGP.mfderiv_symm_apply_mfderiv f p.pt v
  · let F : (ℝ × S.surface.carrier) ≃ₘ^1⟮𝓘(ℝ).prod (𝓡 2), 𝓘(ℝ).prod (𝓡 2)⟯
        (ℝ × R.surface.carrier) :=
      { toEquiv := (Equiv.refl ℝ).prodCongr f.toEquiv
        contMDiff_toFun := contMDiff_fst.prodMk ((f.contMDiff.of_le (by simp)).comp contMDiff_snd)
        contMDiff_invFun :=
          contMDiff_fst.prodMk ((f.symm.contMDiff.of_le (by simp)).comp contMDiff_snd) }
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ).prod (𝓡 2)) (P := ℝ × S.surface.carrier)
      (F.isLocalDiffeomorph (t, p.pt))
      (IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ).prod (𝓡 2)) (P := ℝ × S.surface.carrier)
        (hq.regular _ (hmem p hp) t) (F.symm.isLocalDiffeomorph _))

end DefectTQFT

end
