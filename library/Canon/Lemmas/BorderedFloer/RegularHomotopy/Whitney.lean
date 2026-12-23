/-
Regular homotopy of closed curves in the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Oscillation
import Canon.Lemmas.BorderedFloer.RegularHomotopy.SmoothApprox

/-!
# Regular homotopy from free homotopy and turning

Freely homotopic immersed closed curves in the punctured torus with one turning are regularly
homotopic: the curves of a smooth free homotopy become immersed by a small, fast oscillation.

## Main results

* `BorderedFloer.RegularHomotopy.isRegularlyHomotopic_of_isFreelyHomotopic`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.RegularHomotopy

/-- **Regular homotopy in the punctured torus.** Freely homotopic immersed closed curves with the
same turning are regularly homotopic. -/
theorem isRegularlyHomotopic_of_isFreelyHomotopic {γ γ' : ℝ → ℝ × ℝ} {m : ℤ}
    (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ') (h : IsFreelyHomotopic γ γ')
    (hm : HasTurning γ m) (hm' : HasTurning γ' m) : IsRegularlyHomotopic γ γ' := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨q, hq⟩ := PuncturedTorus.exists_displacement hF fun u hu => (hc u hu).1
  have hF1 : F 1 = fun t => γ' t + latticePoint p := funext h1
  obtain ⟨K, hK, hK', hKs, hKp, hKa, hK0, hK1⟩ := exists_smooth_family hF hq
    (fun u hu => (hc u hu).2) (h0 ▸ hγ.2.1) (hF1 ▸ hγ'.2.1.add contDiff_const)
  rw [h0] at hK0
  rw [hF1] at hK1
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin hK (fun u _ => hKp u) fun u _ => hKa u
  obtain ⟨θ₀, hθ₀, hv₀, hp₀⟩ := hm
  obtain ⟨θ₁, hθ₁, hv₁, hp₁⟩ := hm'
  obtain ⟨c, G, hcl, hG, hG', hGs, -, hGp, hGd, hGi, hG0, hG1⟩ := exists_immersed_family hK hK' hKs
    hKp hθ₀ (hK0.symm ▸ hv₀) hp₀ hθ₁ (fun t => by rw [hK1, deriv_add_const]; exact hv₁ t) hp₁ hδ
  refine ⟨G, p, hG, hG', fun u _ => ⟨⟨(hGs u).continuous, ⟨q, hGp u⟩, fun t k e => ?_⟩, hGs u,
    hGi u⟩, hG0.trans hK0, fun t => by rw [hG1, hK1]⟩
  have h1 := hmargin (c u) (hcl u) t k
  have h2 := hGd u t
  rw [e] at h2
  linarith

/-- Immersed closed curves that are freely homotopic are regularly homotopic as soon as any of
their turnings agree. -/
theorem isRegularlyHomotopic_of_forall_hasTurning_eq {γ γ' : ℝ → ℝ × ℝ}
    (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ') (h : IsFreelyHomotopic γ γ')
    (he : ∀ m m', HasTurning γ m → HasTurning γ' m' → m = m') : IsRegularlyHomotopic γ γ' := by
  obtain ⟨m, hm⟩ := exists_hasTurning hγ
  obtain ⟨m', hm'⟩ := exists_hasTurning hγ'
  exact isRegularlyHomotopic_of_isFreelyHomotopic hγ hγ' h hm (he m m' hm hm' ▸ hm')

end BorderedFloer.RegularHomotopy
