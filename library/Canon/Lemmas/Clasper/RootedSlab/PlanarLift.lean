/-
Isotopies of the plane performed in a layer of the standard model.
-/
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Isotopies of the plane in a layer

An isotopy of the plane, cut off in the height, gives an isotopy of the standard model which keeps
every height and is the isotopy of the plane at every height of absolute value at most `96/100`.

## Main results

* `Clasper.RootedSlab.exists_planarLift`.
-/

open Set Function
open scoped Manifold ContDiff Topology
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one)

noncomputable section

namespace Clasper.RootedSlab

/-- **An isotopy of the plane performed in a layer.**  The lifted isotopy keeps every height, is
supported over the support of the given one in the heights at most `98/100`, and is the given one
in the heights at most `96/100`. -/
theorem exists_planarLift (ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ) :
    ∃ Ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      Ψ.support = Icc (-(98 / 100)) (98 / 100) ×ˢ ψ.support ∧
      (∀ t p, (Ψ.toFun t p).1 = p.1) ∧
      ∀ t h ζ, |h| ≤ 96 / 100 → Ψ.toFun t (h, ζ) = (h, ψ.toFun t ζ) ∧
        Ψ.invFun t (h, ζ) = (h, ψ.invFun t ζ) := by
  set s : ℝ → ℝ := fun h => 1 - step ((96 / 100) ^ 2) ((98 / 100) ^ 2) (h ^ 2) with hs
  have hab : ((96 / 100 : ℝ)) ^ 2 < (98 / 100) ^ 2 := by norm_num
  have hsd : ContDiff ℝ ∞ s :=
    contDiff_const.sub ((contDiff_step _ _).comp (contDiff_id.pow 2))
  have hone : ∀ h : ℝ, |h| ≤ 96 / 100 → s h = 1 := fun h hh => by
    have := sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2
    rw [hs]
    simp only [step_of_le hab this, sub_zero]
  have hzero : ∀ h : ℝ, h ∉ Icc (-(98 / 100 : ℝ)) (98 / 100) → s h = 0 := fun h hh => by
    have : (98 / 100 : ℝ) ^ 2 ≤ h ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hh
      rcases hh with hh | hh <;> nlinarith
    rw [hs]
    simp only [step_of_ge hab this, sub_self]
  set κ : ℝ → ℝ × ℂ → ℝ × ℂ := fun t p => (p.1, ψ.toFun (t * s p.1) p.2) with hκ
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ.toFun p.1 p.2 := by
    have h := ψ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hκd : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => κ p.1 p.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (hψ.comp
      ((contDiff_fst.mul (hsd.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hinj : ∀ t, Injective (κ t) := fun t p q e => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 e
    rw [h1] at h2
    exact Prod.ext h1 (LeftInverse.injective (ψ.left_inv _) h2)
  have hder : ∀ t p, Injective (fderiv ℝ (κ t) p) := by
    rintro t ⟨h, ζ⟩
    set a : ℝ := t * s h
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨u, w⟩ := v
    have hg : DifferentiableAt ℝ (fun p : ℝ × ℂ => ψ.toFun (t * s p.1) p.2) (h, ζ) :=
      (hψ.comp ((contDiff_const.mul (hsd.comp contDiff_fst)).prodMk contDiff_snd)).differentiable
        (by simp) _
    have hF := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (h, ζ))).prodMk hg.hasFDerivAt
    rw [show fderiv ℝ (κ t) (h, ζ) = _ from hF.fderiv] at hv
    obtain ⟨rfl, h2⟩ : u = 0 ∧
        fderiv ℝ (fun p : ℝ × ℂ => ψ.toFun (t * s p.1) p.2) (h, ζ) (u, w) = 0 := by
      simpa using hv
    have h3 : HasFDerivAt (ψ.toFun a) ((fderiv ℝ (fun p : ℝ × ℂ => ψ.toFun (t * s p.1) p.2)
        (h, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) ζ :=
      hg.hasFDerivAt.comp ζ (hasFDerivAt_prodMk_right h ζ)
    have hb := ψ.bijective_mfderiv a ζ
    rw [mfderiv_eq_fderiv] at hb
    have h4 : fderiv ℝ (ψ.toFun a) ζ w = 0 := by rw [h3.fderiv]; simpa using h2
    exact Prod.ext rfl (hb.injective (a₁ := w) (a₂ := 0) (h4.trans (map_zero _).symm))
  obtain ⟨Ψ, hΨs, hΨ⟩ := SupportedIsotopy.exists_ofFamily hκd
    (S := Icc (-(98 / 100 : ℝ)) (98 / 100) ×ˢ ψ.support)
    (isCompact_Icc.prod ψ.isCompact_support)
    (fun p => by simp [hκ, ψ.map_zero])
    (fun t p hp => by
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp [hκ, hzero _ hp, ψ.map_zero]
      · simp [hκ, ψ.fixed _ _ hp]) hinj hder
  refine ⟨Ψ, hΨs, fun t p => by rw [hΨ], fun t h ζ hh => ?_⟩
  have e : ∀ z, Ψ.toFun t (h, z) = (h, ψ.toFun t z) := fun z => by
    rw [hΨ, hκ]
    simp only [hone h hh, mul_one]
  refine ⟨e ζ, ?_⟩
  conv_lhs => rw [← ψ.right_inv t ζ, ← e (ψ.invFun t ζ), Ψ.left_inv]

end Clasper.RootedSlab
