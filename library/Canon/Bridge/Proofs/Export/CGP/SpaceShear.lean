import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# A shear along a vertical plane

A prescribed shear of the first coordinate against the second along the plane where the second
coordinate vanishes, supported in a thin slab inside the open unit cylinder, is isotopic to the
identity off the wall of the twist and fixes the plane.

## Main results

* `Export.exists_planeShear`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon (IsIsotopicToIdIn twistWall)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A shear `∂₁ ↦ ∂₁ + F ∂₀` along the plane `x₁ = 0`, fixing the plane and the last
coordinate, isotopic to the identity off the wall of the twist. -/
theorem exists_planeShear {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ p : ℝ × ℝ, F p ≠ 0 → |p.1| ≤ 3 / 4 ∧ |p.2| ≤ 3) :
    ∃ h : Space → Space, IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧
      (∀ x, ∃ c : ℝ, h x = x + c • EuclideanSpace.single 0 1) ∧
      (∀ x, h x ≠ x → x 0 ^ 2 + x 1 ^ 2 < 1) ∧
      ∀ x : Space, x 1 = 0 → h x = x ∧ ∀ v : Space,
        fderiv ℝ h x v = v + (v 1 * F (x 0, x 2)) • EuclideanSpace.single 0 1 := by
  have hcs : HasCompactSupport F := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (-(3 / 4) : ℝ)) (b := 3 / 4)).prod
      (isCompact_Icc (a := (-3 : ℝ)) (b := 3))) fun p hp => ?_
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp p h
    exact hp ⟨abs_le.1 h1, abs_le.1 h2⟩
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hF.continuous
  obtain ⟨D, hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv (by simp))
  set ε : ℝ := min (1 / 4) (1 / (2 * (|D| + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε * |D| < 1 := by
    have h := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 4) (1 / (2 * (|D| + 1)))) (abs_nonneg D)
    have h' : 1 / (2 * (|D| + 1)) * |D| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith [abs_nonneg D]
    exact h.trans_lt h'
  set η : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hη0 : ∀ u, ε ≤ |u| → η u = 0 := fun u hu =>
    η.zero_of_le_dist (show η.rOut ≤ dist u 0 by simpa [Real.dist_eq] using hu)
  have hηu : ∀ u, |u * η u| ≤ ε := fun u => by
    by_cases hu : ε ≤ |u|
    · simp [hη0 u hu, hε0.le]
    · rw [abs_mul, abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg u) η.le_one).trans (not_le.1 hu).le
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hFc : ContDiff ℝ ∞ fun x : Space => F (x 0, x 2) := hF.comp ((hc 0).prodMk (hc 2))
  have hk : ContDiff ℝ ∞ fun x : Space => η (x 1) * F (x 0, x 2) :=
    (η.contDiff.comp (hc 1)).mul hFc
  set w : Space → ℝ := fun x => x 1 * (η (x 1) * F (x 0, x 2)) with hwdef
  have hw : ContDiff ℝ ∞ w := (hc 1).mul hk
  have hwB : ∀ x, |w x| ≤ ε * B := fun x => by
    rw [hwdef]
    simp only [← mul_assoc]
    rw [abs_mul]
    exact mul_le_mul (hηu _) (hB (x 0, x 2)) (abs_nonneg _) hε0.le
  set v₀ : Space := EuclideanSpace.single 0 1
  have hpos : ∀ x, 0 < 1 + fderiv ℝ w x v₀ := fun x => by
    have hl : HasDerivAt (fun r : ℝ => w (x + r • v₀))
        (x 1 * (η (x 1) * fderiv ℝ F (x 0, x 2) (1, 0))) 0 := by
      have hb : HasDerivAt (fun r : ℝ => F (x 0 + r, x 2)) (fderiv ℝ F (x 0, x 2) (1, 0)) 0 := by
        have hg : HasDerivAt (fun r : ℝ => (x 0 + r, x 2)) ((1 : ℝ), (0 : ℝ)) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).prodMk (hasDerivAt_const (0 : ℝ) (x 2))
        have h := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
        simpa [Function.comp_def] using h
      refine ((hb.const_mul (η (x 1))).const_mul (x 1)).congr_of_eventuallyEq
        (.of_forall fun r => ?_)
      simp [w, v₀]
    have hu := ((hw.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v₀).unique hl
    rw [hu]
    have h1 : |fderiv ℝ F (x 0, x 2) (1, 0)| ≤ |D| := by
      have h := (fderiv ℝ F (x 0, x 2)).le_opNorm (1, 0)
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      simpa [Prod.norm_def] using (hD (x 0, x 2)).trans (le_abs_self D)
    have h2 : |x 1 * (η (x 1) * fderiv ℝ F (x 0, x 2) (1, 0))| ≤ ε * |D| := by
      rw [← mul_assoc, abs_mul]
      exact mul_le_mul (hηu _) h1 (abs_nonneg _) hε0.le
    linarith [(abs_le.1 h2).1]
  obtain ⟨T, V, hT, hV, hVT, hTV, hT0, hT1, hTv⟩ := Canon.exists_isotopy_along hw hwB v₀ hpos
  set K : Set Space := {x | |x 0| ≤ 3 / 4 ∧ |x 1| ≤ ε ∧ |x 2| ≤ 3}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (hc 0).continuous.abs continuous_const).inter
        ((isClosed_le (hc 1).continuous.abs continuous_const).inter
          (isClosed_le (hc 2).continuous.abs continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 4)).subset fun x hx => ?_
      obtain ⟨h0, h1, h2⟩ := hx
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4))
      simp only [Real.norm_eq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
        pow_le_pow_left₀ (abs_nonneg _) h2 2, pow_le_pow_left₀ hε0.le hε1 2]
  have hKU : K ⊆ twistWallᶜ := fun x ⟨h0, h1, _⟩ hx => by
    have e0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have e1 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans hε1) 2
    rw [sq_abs] at e0 e1
    linarith [hx.1]
  have hfix : ∀ τ, ∀ x ∉ K, T τ x = x := fun τ x hx => by
    obtain ⟨c, hc'⟩ := hTv τ
    have : w x = 0 := by
      by_contra hne
      simp only [hwdef, mul_eq_zero, not_or] at hne
      obtain ⟨h0, h2⟩ := hsupp _ hne.2.2
      exact hx ⟨h0, le_of_lt (not_le.1 fun h => hne.2.1 (hη0 _ h)), h2⟩
    rw [hc', this, zero_smul, smul_zero, add_zero]
  let Φ : ℝ → Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space := fun τ =>
    { toFun := T τ
      invFun := V τ
      left_inv := hVT τ
      right_inv := hTV τ
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hV.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨T 1, ⟨Φ, ?_, ?_, hT0, rfl, K, hK, hKU, hfix⟩, fun x => ⟨w x, hT1 x⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [← contMDiff_iff_contDiff] at hT
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hT
    exact hT
  · rw [← contMDiff_iff_contDiff] at hV
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hV
    exact hV
  · have hxK : x ∈ K := by
      by_contra hn
      exact hx (hfix 1 x hn)
    obtain ⟨h0, h1, -⟩ := hxK
    have e0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have e1 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans hε1) 2
    rw [sq_abs] at e0 e1
    linarith
  · refine ⟨by simp [hT1, hwdef, hx], fun v => ?_⟩
    have hη1 : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      show (0 : ℝ) ≤ ε / 2
      positivity))
    have hp : HasFDerivAt (fun q : Space => q 1) (EuclideanSpace.proj (1 : Fin 3) :
        Space →L[ℝ] ℝ) x := (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
    have hwd := hp.mul (hk.differentiable (by simp) x).hasFDerivAt
    have hd := (hasFDerivAt_id x).add (hwd.smul_const v₀)
    have hd' := hd.congr_of_eventuallyEq (f₁ := T 1) (Eventually.of_forall fun q => hT1 q)
    rw [hd'.fderiv]
    simp only [hx, hη1, zero_smul, zero_add, one_mul, add_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (F _)]
    rfl

end Export

end
