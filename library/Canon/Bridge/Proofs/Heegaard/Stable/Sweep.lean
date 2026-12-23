/-
The isotopy swept out by a family of regular levels in a finite-dimensional space.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The isotopy swept out by a family of regular levels

A smooth family of functions `F (s, ·)`, `0 ≤ s ≤ 1`, which does not depend on `s` outside a ball
and has `0` as a regular value at each time, has all its sublevels carried into each other by a
smooth isotopy of the space that is supported in a slightly larger ball.

## Main results

* `Bridge.HeegaardStable.exists_isotopy_of_regular_family`: that isotopy, with its inverse.
-/

open Set Function Metric
open scoped ContDiff

noncomputable section

namespace Bridge.HeegaardStable

/-- Two solutions on an interval about `0` of an equation with Lipschitz right hand side, equal at
`0`, are equal there. -/
theorem solution_unique_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {K : NNReal} (hV : LipschitzWith K V) {c d : ℝ → E} {r : ℝ}
    (hc : ∀ u ∈ Ioo (-r) r, HasDerivAt c (V (c u)) u)
    (hd : ∀ u ∈ Ioo (-r) r, HasDerivAt d (V (d u)) u) (h0 : c 0 = d 0) {u : ℝ}
    (hu : u ∈ Ioo (-r) r) : c u = d u := by
  have h : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K)
    (fun _ _ => hV.lipschitzOnWith) h (fun t ht => ⟨hc t ht, mem_univ _⟩)
    (fun t ht => ⟨hd t ht, mem_univ _⟩) h0 hu

/-- If a function grows at a rate proportional to itself on an interval, its sign is the same at
both ends. -/
theorem sign_iff_of_hasDerivAt_mul {g a : ℝ → ℝ} (ha : Continuous a) (hg : Continuous g)
    (h : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (a u * g u) u) :
    (g 1 < 0 ↔ g 0 < 0) ∧ (g 1 = 0 ↔ g 0 = 0) := by
  set A : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, a s
  have hA : ∀ u, HasDerivAt A (a u) u := fun u =>
    (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun u => (hA u).continuousAt
  have hk := constant_of_has_deriv_right_zero (f := fun u => g u * Real.exp (-A u)) (a := 0)
    (b := 1) (hg.mul (Real.continuous_exp.comp hAc.neg)).continuousOn fun u hu => by
      refine (((h u hu).mul (hA u).neg.exp).congr_deriv ?_).hasDerivWithinAt
      ring
  have hk1 := hk 1 (right_mem_Icc.2 zero_le_one)
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  simp only [hA0, neg_zero, Real.exp_zero, mul_one] at hk1
  have hp := Real.exp_pos (-A 1)
  refine ⟨⟨fun h1 => ?_, fun h0 => ?_⟩, ⟨fun h1 => ?_, fun h0 => ?_⟩⟩
  · rw [← hk1]; exact mul_neg_of_neg_of_pos h1 hp
  · by_contra! h1
    linarith [mul_nonneg h1 hp.le]
  · rw [← hk1, h1, zero_mul]
  · rw [← hk1] at h0
    exact (mul_eq_zero.1 h0).resolve_right hp.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sweeping by a regular family.** Let `F (s, p)` be smooth, independent of `s` for `p` outside
the ball of radius `R`, with `0` a regular value of each `F (s, ·)`, `0 ≤ s ≤ 1`. Then a smooth
family of diffeomorphisms of the space, the identity at time `0` and outside the ball of radius
`R + 1`, carries at time `1` the negative, zero and positive sets of `F (0, ·)` to those of
`F (1, ·)`. -/
theorem exists_isotopy_of_regular_family {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : 0 < R) (hout : ∀ s p, R < ‖p‖ → F (s, p) = F (0, p))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, F (s, p) = 0 → fderiv ℝ (fun q => F (s, q)) p ≠ 0) :
    ∃ ψ χ : ℝ → E → E, ContDiff ℝ ∞ (uncurry ψ) ∧ ContDiff ℝ ∞ (uncurry χ) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ t p, χ t (ψ t p) = p) ∧ (∀ t p, ψ t (χ t p) = p) ∧
      (∀ t p, R + 1 ≤ ‖p‖ → ψ t p = p) ∧
      ∀ p, (F (1, ψ 1 p) < 0 ↔ F (0, p) < 0) ∧ (F (1, ψ 1 p) = 0 ↔ F (0, p) = 0) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set G : ℝ × E → ℝ := fun z => F (σ z.1, z.2) with hGdef
  have hG : ContDiff ℝ ∞ G := hF.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  set Ds : ℝ × E → ℝ := fun z => fderiv ℝ G z (1, 0)
  have hDs : ContDiff ℝ ∞ Ds := hD.clm_apply contDiff_const
  set N : ℝ × E → E := fun z =>
    (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hN : ContDiff ℝ ∞ N :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hD.clm_comp contDiff_const)
  have hNv : ∀ z v, inner ℝ (N z) v = fderiv ℝ G z (0, v) := fun z v => by
    simp [N, InnerProductSpace.toDual_symm_apply]
  set den : ℝ × E → ℝ := fun z => ‖N z‖ ^ 2 + G z ^ 2
  have hden : ContDiff ℝ ∞ den := (hN.norm_sq ℝ).add (hG.pow 2)
  have hdpos : ∀ z, 0 < den z := fun z => by
    by_contra! hle
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖N z‖) (sq_nonneg (G z))).1
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine hreg _ (hσI z.1) z.2 ((pow_eq_zero_iff two_ne_zero).1 h2) ?_
    have hc : HasFDerivAt (fun q => F (σ z.1, q))
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E)) z.2 := by
      have hG' : HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) :=
        (hG.differentiable (by simp) z).hasFDerivAt
      exact hG'.comp (f := fun q => ((z.1, q) : ℝ × E)) z.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    rw [hc.fderiv]
    ext v
    have h0 : N z = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    simpa [h0] using (hNv z v).symm
  have hDs0 : ∀ z : ℝ × E, R < ‖z.2‖ → Ds z = 0 := fun z hz => by
    have hG' : HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) :=
      (hG.differentiable (by simp) z).hasFDerivAt
    have h1 : HasDerivAt (fun u => G (u, z.2)) (Ds z) z.1 :=
      hG'.comp_hasDerivAt (f := fun u => ((u, z.2) : ℝ × E)) z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    have h2 : HasDerivAt (fun u => G (u, z.2)) 0 z.1 := by
      refine (hasDerivAt_const z.1 (F (0, z.2))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun u => hout _ _ hz
    exact h1.unique h2
  -- the field
  let χ₀ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
  set W : ℝ × E → E := fun z => (β z.1 * (-(χ₀ z.2 * Ds z) / den z)) • N z
  have hW : ContDiff ℝ ∞ W :=
    ((β.contDiff.comp contDiff_fst).mul
      ((((χ₀.contDiff.comp contDiff_snd).mul hDs).neg).div hden fun z => (hdpos z).ne')).smul hN
  have hW0 : ∀ z : ℝ × E, 5 ≤ |z.1| ∨ R + 1 ≤ ‖z.2‖ → W z = 0 := by
    rintro z (hz | hz)
    · simp [W, β.zero_of_le_dist (x := z.1) (by simpa [Real.dist_eq] using hz)]
    · simp [W, χ₀.zero_of_le_dist (x := z.2) (by simpa [dist_eq_norm] using hz)]
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).prod
      (isCompact_closedBall (0 : E) (R + 1))) fun z hz => hW0 z ?_
    by_contra! h
    exact hz ⟨abs_le.1 h.1.le, mem_closedBall_zero_iff.2 h.2.le⟩
  obtain ⟨K₁, hK₁⟩ := hW.lipschitzWith_of_hasCompactSupport hWc (by simp)
  obtain ⟨K₀, hK₀⟩ := (β.contDiff (n := (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
    β.hasCompactSupport (by simp)
  obtain ⟨C, hC⟩ := hW.continuous.bounded_above_of_compact_support hWc
  set V : ℝ × E → ℝ × E := fun z => (β z.1, W z)
  have hV : LipschitzWith _ V := (hK₀.comp LipschitzWith.prod_fst).prodMk hK₁
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦd⟩ :=
    Canon.exists_smoothFlow (L := Real.toNNReal (max 1 C)) hV
      (fun z => by
        refine le_trans ?_ (Real.le_coe_toNNReal _)
        rw [Prod.norm_def]
        refine max_le ?_ ((hC z).trans (le_max_right _ _))
        rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]
        exact β.le_one.trans (le_max_left _ _))
      ((β.contDiff.comp contDiff_fst).prodMk hW)
  have hβ1 : ∀ u : ℝ, |u| ≤ 4 → β u = 1 := fun u hu =>
    β.one_of_mem_closedBall (by simpa [Real.dist_eq] using hu)
  have hfst : ∀ z : ℝ × E, |z.1| ≤ 1 → ∀ u, |u| ≤ 1 → (Φ u z).1 = z.1 + u := fun z hz u hu => by
    refine solution_unique_of_lipschitzWith (V := fun x => β x) hK₀ (r := 2)
      (c := fun t => (Φ t z).1) (d := fun t => z.1 + t) (fun t _ => ?_)
      (fun t ht => ?_) (by simp [hΦ0])
      ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hΦd z t)
    · rw [hβ1 (z.1 + t) (abs_le.2 ⟨by linarith [(abs_le.1 hz).1, ht.1],
        by linarith [(abs_le.1 hz).2, ht.2]⟩)]
      simpa using (hasDerivAt_id t).const_add z.1
  have hfix : ∀ p : E, R + 1 ≤ ‖p‖ → ∀ u, |u| ≤ 1 → Φ u (0, p) = (u, p) := fun p hp u hu => by
    refine solution_unique_of_lipschitzWith hV (r := 2) (fun t _ => hΦd _ t)
      (d := fun t => (t, p)) (fun t ht => ?_) (by simp [hΦ0])
      ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
    have : V (t, p) = (1, 0) := by
      simp only [V]
      rw [hW0 _ (.inr hp), hβ1 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    rw [this]
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  have hσabs : ∀ t, |σ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hσI t).1], (hσI t).2⟩
  have hpair : ∀ t p, Φ (σ t) (0, p) = (σ t, (Φ (σ t) (0, p)).2) := fun t p =>
    Prod.ext (by simpa using hfst (0, p) (by simp) _ (hσabs t)) rfl
  refine ⟨fun t p => (Φ (σ t) (0, p)).2, fun t q => (Φ (-σ t) (σ t, q)).2, ?_, ?_, fun p => ?_,
    fun t p => ?_, fun t q => ?_, fun t p hp => ?_, fun p => ?_⟩
  · exact contDiff_snd.comp (hΦ.comp ((hσ.comp contDiff_fst).prodMk
      (contDiff_const.prodMk contDiff_snd)))
  · exact contDiff_snd.comp (hΦ.comp ((hσ.comp contDiff_fst).neg.prodMk
      ((hσ.comp contDiff_fst).prodMk contDiff_snd)))
  · simp [σ, hΦ0]
  · show (Φ (-σ t) (σ t, (Φ (σ t) (0, p)).2)).2 = p
    rw [← hpair, ← hΦadd, neg_add_cancel, hΦ0]
  · have h : Φ (-σ t) (σ t, q) = (0, (Φ (-σ t) (σ t, q)).2) :=
      Prod.ext (by simpa using hfst (σ t, q) (hσabs t) (-σ t) (by rw [abs_neg]; exact hσabs t)) rfl
    show (Φ (σ t) (0, (Φ (-σ t) (σ t, q)).2)).2 = q
    rw [← h, ← hΦadd, add_neg_cancel, hΦ0]
  · show (Φ (σ t) (0, p)).2 = p
    rw [hfix p hp _ (hσabs t)]
  · -- the sign is kept along the orbit of `(0, p)`
    set g : ℝ → ℝ := fun u => G (Φ u (0, p))
    have hc : Continuous fun u => Φ u (0, p) :=
      hΦ.continuous.comp (continuous_id.prodMk continuous_const)
    set a : ℝ → ℝ := fun u => Ds (Φ u (0, p)) * G (Φ u (0, p)) / den (Φ u (0, p))
    have ha : Continuous a :=
      ((hDs.continuous.mul hG.continuous).div hden.continuous fun z => (hdpos z).ne').comp hc
    have hd : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (a u * g u) u := by
      intro u hu
      set z := Φ u (0, p) with hz
      have hz1 : z.1 = u := by
        simpa using hfst (0, p) (by simp) u (abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩)
      have hVz : V z = (1, (-(χ₀ z.2 * Ds z) / den z) • N z) := by
        simp only [V, W]
        rw [hβ1 z.1 (by rw [hz1]; exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
          one_mul]
      refine ((hG.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt u
        (hΦd (0, p) u)).congr_deriv ?_
      rw [show Φ u (0, p) = z from rfl, hVz]
      set k : ℝ := -(χ₀ z.2 * Ds z) / den z with hk
      have hsplit : ((1, k • N z) : ℝ × E) = ((1, 0) : ℝ × E) + k • ((0, N z) : ℝ × E) := by
        simp
      rw [hsplit, map_add, map_smul, ← hNv, real_inner_self_eq_norm_sq]
      show Ds z + k • ‖N z‖ ^ 2 = Ds z * G z / den z * G z
      rw [smul_eq_mul, hk]
      have hne := (hdpos z).ne'
      rcases le_or_gt ‖z.2‖ R with hzR | hzR
      · rw [χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hzR)]
        field_simp
        ring
      · simp [hDs0 z hzR]
    have key := sign_iff_of_hasDerivAt_mul ha (hG.continuous.comp hc) hd
    have e0 : g 0 = F (0, p) := by simp [g, G, σ, hΦ0]
    have e1 : g 1 = F (1, (Φ (σ 1) (0, p)).2) := by
      have h11 : (Φ 1 (0, p)).1 = 1 := by simpa using hfst (0, p) (by simp) 1 (by simp)
      simp [g, G, σ, h11]
    rw [← e1, ← e0]
    exact key

end Bridge.HeegaardStable

end
