/-
Conformal bijections of compact Riemann surfaces are biholomorphisms.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Conformal bijections

A `C¹` bijection of a compact Riemann surface onto another one whose real derivatives are invertible
and commute with the multiplication by `i` is a biholomorphism.

## Main results

* `ComplementaryLemmas.StableCurve.exists_biholomorph_of_conformal`: such a bijection is a biholomorphism.
-/

open Set Function Filter Topology
open scoped Manifold

namespace ComplementaryLemmas.StableCurve

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- A map of surfaces whose real derivative at a point is invertible and commutes with `i` has a
nonzero complex derivative there, read in the charts. -/
theorem exists_hasDerivAt_of_conformal {h : X → Y} {x : X}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x)
    (hL : ∀ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x →
      Injective L ∧ L 1 + Complex.I * L Complex.I = 0) :
    ∃ D : ℂ, D ≠ 0 ∧ HasDerivAt (fun w => chartAt ℂ (h x) (h ((chartAt ℂ x).symm w))) D
      (chartAt ℂ x x) := by
  obtain ⟨L, e⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x := ⟨_, rfl⟩
  obtain ⟨hi, hcr⟩ := hL L e
  have hF : HasFDerivAt (fun w => chartAt ℂ (h x) (h ((chartAt ℂ x).symm w))) L
      (chartAt ℂ x x) := by
    have h2 := hd.hasMFDerivAt.2
    rw [← e] at h2
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id] at h2
    exact h2.hasFDerivAt univ_mem
  have hI : L Complex.I = Complex.I * L 1 := by
    linear_combination -Complex.I * hcr + L Complex.I * Complex.I_mul_I
  have hC := differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hF.differentiableAt, by rw [hF.fderiv]; simpa using hI⟩
  refine ⟨_, fun h0 => one_ne_zero (hi (a₂ := 0) ?_), hC.hasDerivAt⟩
  rw [map_zero, ← hF.fderiv, (hC.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars', fderiv_apply_one_eq_deriv, h0]

/-- A `C¹` bijection of a compact Riemann surface onto another one whose real derivatives are
invertible and commute with `i` is a biholomorphism. -/
theorem exists_biholomorph_of_conformal [RiemannSurface X] [RiemannSurface Y] [CompactSpace X]
    {h : X → Y} (hb : Bijective h) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h)
    (hL : ∀ x, ∀ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x →
      Injective L ∧ L 1 + Complex.I * L Complex.I = 0) :
    ∃ e : RiemannSurface.Biholomorph X Y, ⇑e.toEquiv = h := by
  let eh : X ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hb) hh.continuous
  have hder x := exists_hasDerivAt_of_conformal ((hh x).mdifferentiableAt one_ne_zero) (hL x)
  refine ⟨{ toEquiv := eh.toEquiv
            mdifferentiable_toFun := fun x => ?_
            mdifferentiable_invFun := fun y => ?_ }, rfl⟩
  · obtain ⟨D, -, hD⟩ := hder x
    refine (mdifferentiableAt_iff _ _).2 ⟨hh.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, differentiableWithinAt_univ]
    exact hD.differentiableAt
  · obtain ⟨x, rfl⟩ := hb.2 y
    obtain ⟨D, hD0, hD⟩ := hder x
    have hx : eh.symm (h x) = x := eh.symm_apply_apply x
    refine (mdifferentiableAt_iff _ _).2 ⟨eh.symm.continuous.continuousAt, ?_⟩
    set c := chartAt ℂ x
    set c' := chartAt ℂ (h x)
    set G : ℂ → ℂ := fun w => c (eh.symm (c'.symm w)) with hG
    have hG0 : G (c' (h x)) = c x := by
      simp [hG, c', c'.left_inv (mem_chart_source ℂ (h x)), hx]
    have hpre : ContinuousAt (fun w => eh.symm (c'.symm w)) (c' (h x)) :=
      eh.symm.continuous.continuousAt.comp
        (c'.continuousAt_symm (c'.map_source (mem_chart_source ℂ (h x))))
    have hpx : eh.symm (c'.symm (c' (h x))) = x := by
      rw [c'.left_inv (mem_chart_source ℂ (h x)), hx]
    have hGc : ContinuousAt G (c' (h x)) :=
      (c.continuousAt (hpx.symm ▸ mem_chart_source ℂ x)).comp hpre
    have hev : ∀ᶠ w in 𝓝 (c' (h x)), c' (h (c.symm (G w))) = w := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source (mem_chart_source ℂ (h x))),
        hpre.preimage_mem_nhds (c.open_source.mem_nhds (hpx.symm ▸ mem_chart_source ℂ x))]
        with w hw1 hw2
      rw [hG, c.left_inv hw2]
      show c' (eh (eh.symm (c'.symm w))) = w
      rw [eh.apply_symm_apply, c'.right_inv hw1]
    have hd : HasDerivAt G D⁻¹ (c' (h x)) :=
      (hG0 ▸ hD : HasDerivAt (fun w => c' (h (c.symm w))) D (G (c' (h x)))).of_local_left_inverse
        hGc hD0 hev
    have he : eh.toEquiv.symm (h x) = x := hx
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, differentiableWithinAt_univ, Equiv.invFun_as_coe, he]
    exact hd.differentiableAt

end ComplementaryLemmas.StableCurve
