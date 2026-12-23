/-
A function near a critical point of its level, in larger and larger scale.
-/
import Canon.Lemmas.Analysis.MorseLemma

/-!
# Rescaling a function at a critical point of a level

Let the level of `f` through the origin of `ℂ × ℝ` have a critical point there.  In the scale `r` in
the plane and `r²` in the height, the function converges to its quadratic part in the plane plus its
linear part in the height, and all derivatives converge.

## Main results

* `BarNatan.DiskCob3.exists_rescaling`
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

/-- **Rescaling.**  If the origin is a critical point of the level of `f` through it, then
`f (r v, r² s) / r²` extends smoothly to `r = 0`, by the quadratic part of `f` in the plane and the
linear part in the height. -/
theorem exists_rescaling {f : ℂ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hcrit : ∀ v, fderiv ℝ f 0 (v, 0) = 0) : ∃ H : ℝ × (ℂ × ℝ) → ℝ, ContDiff ℝ ∞ H ∧
      (∀ r v s, f (r • v, r ^ 2 * s) = r ^ 2 * H (r, (v, s))) ∧
      ∀ v s, H (0, (v, s)) =
        2⁻¹ * fderiv ℝ (fderiv ℝ f) 0 (v, 0) (v, 0) + s * fderiv ℝ f 0 (0, 1) := by
  set m := Hadamard.meanFDeriv f with hm
  have hms : ContDiff ℝ ∞ m := Hadamard.contDiff_meanFDeriv hf
  let R : (ℂ × ℝ →L[ℝ] ℝ) →L[ℝ] ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip (.inl ℝ ℂ ℝ)
  have hR : ∀ L v, R L v = L (v, 0) := fun L v => rfl
  set g : ℂ × ℝ → ℂ →L[ℝ] ℝ := fun x => R (m x) with hg
  have hgs : ContDiff ℝ ∞ g := R.contDiff.comp hms
  set n := Hadamard.meanFDeriv g with hn
  have hns : ContDiff ℝ ∞ n := Hadamard.contDiff_meanFDeriv hgs
  have hg0 : g 0 = 0 := ContinuousLinearMap.ext fun v => by
    rw [hg]
    change R (m 0) v = 0
    rw [hR, hm, Hadamard.meanFDeriv_zero, hcrit]
  have hfm : ∀ x, f x = m x x := fun x => by
    rw [hm, Hadamard.meanFDeriv_apply hf, h0, sub_zero]
  have hgn : ∀ x, g x = n x x := fun x => by
    rw [hn, Hadamard.meanFDeriv_apply hgs, hg0, sub_zero]
  have hA : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => ((p.1 • p.2.1, p.1 ^ 2 * p.2.2) : ℂ × ℝ) :=
    (contDiff_fst.smul (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_fst.pow 2).mul (contDiff_snd.comp contDiff_snd))
  have hv : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  refine ⟨fun p => n (p.1 • p.2.1, p.1 ^ 2 * p.2.2) (p.2.1, 0) p.2.1 +
    p.1 * p.2.2 * n (p.1 • p.2.1, p.1 ^ 2 * p.2.2) (0, 1) p.2.1 +
    p.2.2 * m (p.1 • p.2.1, p.1 ^ 2 * p.2.2) (0, 1), ?_, fun r v s => ?_, fun v s => ?_⟩
  · exact ((((hns.comp hA).clm_apply (hv.prodMk contDiff_const)).clm_apply hv).add
      ((contDiff_fst.mul hs).mul (((hns.comp hA).clm_apply contDiff_const).clm_apply hv))).add
      (hs.mul ((hms.comp hA).clm_apply contDiff_const))
  · set x : ℂ × ℝ := (r • v, r ^ 2 * s) with hx
    have e1 : x = r • (v, 0) + (r ^ 2 * s) • (0, 1) := by simp [hx]
    have e2 : ∀ L : ℂ × ℝ →L[ℝ] ℝ, L x = r * L (v, 0) + r ^ 2 * s * L (0, 1) := fun L => by
      rw [e1, map_add, map_smul, map_smul]
      rfl
    have e3 : ∀ L : ℂ × ℝ →L[ℝ] ℂ →L[ℝ] ℝ, L x v = r * L (v, 0) v + r ^ 2 * s * L (0, 1) v :=
      fun L => by
        rw [e1, map_add, map_smul, map_smul]
        rfl
    have e4 : m x (v, 0) = n x x v := by
      rw [← hgn]
      rfl
    rw [hfm, e2, e4, e3]
    ring
  · have e1 : n 0 (v, 0) v = 2⁻¹ * fderiv ℝ (fderiv ℝ f) 0 (v, 0) (v, 0) := by
      have h1 : fderiv ℝ g 0 = R.comp (fderiv ℝ m 0) :=
        (R.hasFDerivAt.comp 0 (hms.differentiable (by simp) 0).hasFDerivAt).fderiv
      rw [hn, Hadamard.meanFDeriv_zero, h1, hm, MorseLemma.fderiv_meanFDeriv_zero hf]
      change ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0) (v, 0) (v, 0) = _
      simp
    have e2 : m 0 = fderiv ℝ f 0 := Hadamard.meanFDeriv_zero f
    have e3 : (((0 : ℝ) • v, (0 : ℝ) ^ 2 * s) : ℂ × ℝ) = 0 := by simp
    simp only [e3, e1, e2]
    ring

end BarNatan.DiskCob3
