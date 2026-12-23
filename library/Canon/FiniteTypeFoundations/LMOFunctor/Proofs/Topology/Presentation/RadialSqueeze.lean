/-
Radial squeezes along the fibres of a linear projection.
-/
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Radial squeezes

For an idempotent linear map `π` of Euclidean space and a positive function `μ`, equal to `1`
outside a compact set and not decreasing away from `0` on the fibres of `id - π`, scaling by `μ`
the component in the range of `π` is a diffeomorphism.

## Main results

* `FiniteTypeFoundations.exists_diffeomorph_radial`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- Scaling the fibre coordinate by a positive function, monotone along the rays of the fibres and
`1` outside a compact set, is a diffeomorphism. -/
theorem exists_diffeomorph_radial {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (hπ : ∀ y, π (π y) = π y)
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ y, 0 < μ y)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hμC : ∀ y ∉ C, μ y = 1)
    (hmono : ∀ y, MonotoneOn (fun s : ℝ => μ (y + (s - 1) • π y)) (Ioi 0)) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ y, h y = y + (μ y - 1) • π y := by
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => y + (μ y - 1) • π y with hhd
  have hh : ContDiff ℝ ∞ h := contDiff_id.add ((hμ.sub contDiff_const).smul π.contDiff)
  have hd : ∀ y, HasFDerivAt μ (fderiv ℝ μ y) y := fun y =>
    (hμ.differentiable (by simp) y).hasFDerivAt
  have hnn : ∀ y, 0 ≤ fderiv ℝ μ y (π y) := fun y => by
    have hl : HasDerivAt (fun s : ℝ => y + (s - 1) • π y) (π y) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (π y)).const_add y
    have h1 := (hd y).comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
    have h2 := (hmono y).derivWithin_nonneg (x := 1)
    rwa [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 one_pos),
      show deriv (fun s : ℝ => μ (y + (s - 1) • π y)) 1 = fderiv ℝ μ y (π y) from h1.deriv] at h2
  have hπh : ∀ y, π (h y) = μ y • π y := fun y => by
    show π (y + (μ y - 1) • π y) = _
    rw [map_add, map_smul, hπ, sub_smul, one_smul]
    abel
  have hinj : Injective h := by
    intro y y' e
    have e1 : μ y • π y = μ y' • π y' := by rw [← hπh, ← hπh, e]
    have e2 : y - π y = y' - π y' := by
      have e3 : h y - π (h y) = h y' - π (h y') := by rw [e]
      rw [hπh, hπh] at e3
      simpa [hhd, sub_smul, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using e3
    by_cases h0 : π y = 0
    · have h0' : π y' = 0 := by
        rw [h0, smul_zero] at e1
        exact (smul_eq_zero.1 e1.symm).resolve_left (hpos y').ne'
      simpa [h0, h0'] using e2
    · set c := μ y / μ y' with hc
      have hcpos : 0 < c := div_pos (hpos y) (hpos y')
      have ec : π y' = c • π y := by
        rw [hc, div_eq_inv_mul, mul_smul, e1, inv_smul_smul₀ (hpos y').ne']
      have ey : y' = y + (c - 1) • π y := by
        calc y' = y' - π y' + π y' := (sub_add_cancel _ _).symm
          _ = y - π y + c • π y := by rw [e2, ec]
          _ = _ := by rw [sub_smul, one_smul]; abel
      have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * μ (y + (s - 1) • π y))
          (μ (y + (s - 1) • π y) + s * fderiv ℝ μ (y + (s - 1) • π y) (π y)) s := fun s => by
        have hl : HasDerivAt (fun s : ℝ => y + (s - 1) • π y) (π y) s := by
          simpa using (((hasDerivAt_id s).sub_const 1).smul_const (π y)).const_add y
        simpa [Pi.mul_def] using (hasDerivAt_id s).mul ((hd _).comp_hasDerivAt s hl)
      have hsm : StrictMono fun s : ℝ => s * μ (y + (s - 1) • π y) :=
        strictMono_of_hasDerivAt_pos hderiv fun s => by
          have h1 := hnn (y + (s - 1) • π y)
          rw [map_add, map_smul, hπ, show π y + (s - 1) • π y = s • π y by
            rw [sub_smul, one_smul]; abel, map_smul, smul_eq_mul] at h1
          linarith [hpos (y + (s - 1) • π y)]
      have hc1 : c = 1 := hsm.injective (by
        simp only [← ey, sub_self, zero_smul, add_zero, one_mul]
        rw [hc, div_mul_cancel₀ _ (hpos y').ne'])
      simpa [hc1] using ey.symm
  have hder : ∀ y, Injective (fderiv ℝ h y) := fun y => by
    have hD : fderiv ℝ h y = ContinuousLinearMap.id ℝ _ +
        ((μ y - 1) • π + (fderiv ℝ μ y).smulRight (π y)) :=
      ((hasFDerivAt_id y).add (((hd y).sub_const 1).smul π.hasFDerivAt)).fderiv
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hD] at hv
    simp only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply] at hv
    have hv1 : μ y • π v + fderiv ℝ μ y v • π y = 0 := by
      have := congrArg π hv
      simp only [map_add, map_smul, hπ, map_zero] at this
      rw [sub_smul, one_smul] at this
      rw [← this]
      abel
    have hv2 : π v = v := by
      have : v - π v = 0 := by
        have e : v - π v = (v + ((μ y - 1) • π v + fderiv ℝ μ y v • π y)) -
            (μ y • π v + fderiv ℝ μ y v • π y) := by rw [sub_smul, one_smul]; abel
        rw [e, hv, hv1, sub_zero]
      exact (sub_eq_zero.1 this).symm
    set d := fderiv ℝ μ y v with hdd
    have hv3 : v = (-(d / μ y)) • π y := by
      rw [hv2, add_eq_zero_iff_eq_neg] at hv1
      rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← hv1, inv_smul_smul₀ (hpos y).ne']
    have hv4 : d * (μ y + fderiv ℝ μ y (π y)) = 0 := by
      have : d = -(d / μ y) * fderiv ℝ μ y (π y) := by
        conv_lhs => rw [hdd, hv3, map_smul, smul_eq_mul]
      field_simp [(hpos y).ne'] at this
      linarith
    rw [hv3, (mul_eq_zero.1 hv4).resolve_right (by linarith [hpos y, hnn y])]
    simp
  have hout : ∀ y ∉ C, h y = y := fun y hy => by simp [hhd, hμC y hy]
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective hh
    ⟨hinj, Canon.surjective_of_eq_id_outside hh hder hC hout⟩ hder
  exact ⟨Φ, fun y => congrFun hΦ y⟩

end FiniteTypeFoundations

end
