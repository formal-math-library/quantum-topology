/-
Shears of space along the vertical with compact support.
-/
import Canon.Lemmas.Skein.RibbonFlatten
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertical shears

A smooth function `w` on space with compact support whose vertical derivative is above `-1` moves
the points along the vertical by a diffeomorphism with the support of `w`.

## Main results

* `DefectTQFT.FRS.exists_verticalShear`: the diffeomorphism.
-/

open Set Function GaussLinking
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS

/-- **Vertical shears.**  The map `(h, x, z) ↦ (h, x, z + w (h, x, z))` is a diffeomorphism with
positive determinant and with the support of `w`. -/
theorem exists_verticalShear {w : ℝ × ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hd : ∀ p, -1 < fderiv ℝ w p (0, 0, 1)) (hs : HasCompactSupport w) :
    ∃ S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, S p = (p.1, p.2.1, p.2.2 + w p)) ∧ (∀ p ∉ tsupport w, S p = p) ∧
      ∀ p, 0 < det3 (fderiv ℝ S p (1, 0, 0)) (fderiv ℝ S p (0, 1, 0))
        (fderiv ℝ S p (0, 0, 1)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      Φ = fun p => (p.1, p.2.1, p.2.2 + w p) := ⟨_, rfl⟩
  have hΦs : ContDiff ℝ ∞ Φ := hΦ ▸ contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add hw))
  have hwd : ∀ p, HasFDerivAt w (fderiv ℝ w p) p := fun p =>
    (hw.differentiable (by simp) p).hasFDerivAt
  -- along a vertical line
  have hline : ∀ a b z, HasDerivAt (fun z => z + w (a, b, z))
      (1 + fderiv ℝ w (a, b, z) (0, 0, 1)) z := fun a b z =>
    (hasDerivAt_id z).add ((hwd _).comp_hasDerivAt z
      ((hasDerivAt_const z a).prodMk ((hasDerivAt_const z b).prodMk (hasDerivAt_id z))))
  have hmono : ∀ a b, StrictMono fun z => z + w (a, b, z) := fun a b =>
    strictMono_of_deriv_pos fun z => by rw [(hline a b z).deriv]; linarith [hd (a, b, z)]
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hs
  have hbij : Bijective Φ := by
    constructor
    · rintro ⟨a, b, z⟩ ⟨a', b', z'⟩ h
      simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h3⟩ := h
      exact congrArg (fun z => (a, b, z)) ((hmono a b).injective h3)
    · rintro ⟨a, b, y⟩
      have hc : Continuous fun z => z + w (a, b, z) :=
        continuous_id.add (hw.continuous.comp (by fun_prop))
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc
        (show y - B ≤ y + B by linarith [(norm_nonneg _).trans (hB 0)]) hc.continuousOn
        (show y ∈ Icc (y - B + w (a, b, y - B)) (y + B + w (a, b, y + B)) from
          ⟨by linarith [(le_abs_self _).trans (hB (a, b, y - B))],
            by linarith [(neg_le_abs _).trans (hB (a, b, y + B))]⟩)
      exact ⟨(a, b, z), by simp only [hΦ]; exact congrArg (fun z => (a, b, z)) hz⟩
  have hfd : ∀ p, fderiv ℝ Φ p = (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          fderiv ℝ w p)) := fun p => by
    rw [hΦ]
    exact (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).add (hwd p)))).fderiv
  have hdet : ∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1)) := fun p => by
    simp only [hfd, det3, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    linarith [hd p]
  have hinj : ∀ p, Injective (fderiv ℝ Φ p) := fun p => by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b, c⟩ h
    simp only [hfd, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    rw [show ((0 : ℝ), (0 : ℝ), c) = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul] at h3
    have h4 : c * (1 + fderiv ℝ w p (0, 0, 1)) = 0 := by
      simpa [mul_add] using h3
    rcases mul_eq_zero.1 h4 with rfl | h5
    · rfl
    · linarith [hd p]
  let e : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := fun p =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ p : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)
      (hinj p)).toContinuousLinearEquiv
  have he : ∀ p, ((e p : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) =
      fderiv ℝ Φ p := fun p => ContinuousLinearMap.ext fun v => rfl
  have hopen : IsOpenMap Φ := isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun p => by
    rw [he p]
    exact hΦs.hasStrictFDerivAt (by simp)
  let H : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen hΦs.continuous hopen
  have hsymm : ContDiff ℝ ∞ (H.symm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :=
    Homeomorph.contDiff_symm H (f₀' := e) (fun p => by
      rw [he p]
      exact (hΦs.differentiable (by simp) p).hasFDerivAt) hΦs
  refine ⟨{ H.toEquiv with
    contMDiff_toFun := hΦs.contMDiff
    contMDiff_invFun := hsymm.contMDiff }, fun p => congrFun hΦ p, fun p hp => ?_,
    hdet⟩
  refine (congrFun hΦ p).trans ?_
  simp [image_eq_zero_of_notMem_tsupport hp]

end DefectTQFT.FRS

end
