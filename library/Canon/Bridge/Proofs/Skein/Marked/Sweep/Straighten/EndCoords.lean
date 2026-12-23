/-
The coordinates of a tangle near its ends over a boundary circle, read by depth.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.CollarChart
import Canon.Lemmas.Analysis.EndInverse
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Ends read by depth

Near an end over the boundary circle of a collar an arc of a tangle is the graph of a path in the
wall over the depth: the depth grows with nonzero speed and can be taken as the parameter.

## Main results

* `Skein.MarkedBridge.IsCollarStrip.exists_depthCoords`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The time at distance `τ` from the end `b` of an arc. -/
theorem endDist_mem (b : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cond b (1 - τ) τ ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact hτ
  · exact ⟨sub_nonneg.2 hτ.2, sub_le_self 1 hτ.1⟩

/-- The time at distance zero from an end is the time of the end. -/
theorem endDist_zero (b : Bool) : cond b (1 - (0 : ℝ)) 0 = endTime b := by
  cases b <;> simp [endTime]

/-- **An end read by depth.**  Up to the time `η` from an end over the circle the arc is a path
over increasing depths, and up to the depth `ε` it is the graph of `X`, at the time `lam r` from
the end for the depth `r`. -/
theorem IsCollarStrip.exists_depthCoords (h : IsCollarStrip S π)
    {α : Canon.Skein.StatedTangle S.punctured} {p : α.End} {x : ℝ × ℝ}
    (hx : arcCurve α p.1 (endTime p.2) = wallMap π 0 x) :
    ∃ (lam : ℝ → ℝ) (X : ℝ → ℝ × ℝ) (η ε : ℝ), 0 < η ∧ η ≤ 1 / 4 ∧ 0 < ε ∧
      ContDiff ℝ ∞ lam ∧ lam 0 = 0 ∧ 0 < deriv lam 0 ∧ ContDiff ℝ ∞ X ∧ X 0 = x ∧
      (∀ r ∈ Icc 0 ε, lam r ∈ Icc 0 η ∧
        arcCurve α p.1 (cond p.2 (1 - lam r) (lam r)) = wallMap π r (X r)) ∧
      ∀ τ ∈ Icc 0 η, ∀ r y, r ∈ Icc 0 ε →
        arcCurve α p.1 (cond p.2 (1 - τ) τ) = wallMap π r y → τ = lam r := by
  obtain ⟨j, b⟩ := p
  have hcurve : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (arcCurve α j) (Icc 0 1) :=
    (contMDiff_inclMap (U := S.punctured)).comp_contMDiffOn
      (α.toTangle.contMDiffOn_arcCurve j)
  have hmem := Canon.Skein.endTime_mem b
  have htrans : EuclideanSpace.proj (0 : Fin 2) (mfderivWithin 𝓘(ℝ) (𝓡∂ 2)
      (fun t => (arcCurve α j t).1) (Icc 0 1) (endTime b) (1 : ℝ)) ≠ 0 := by
    have hd := ((hcurve _ hmem).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h1 := (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ))
      (arcCurve α j (endTime b))).comp_hasMFDerivWithinAt (endTime b) hd
    rw [show (fun t => (arcCurve α j t).1) = Prod.fst ∘ arcCurve α j from rfl,
      h1.mfderivWithin (uniqueDiffOn_Icc zero_lt_one _ hmem).uniqueMDiffWithinAt]
    have e : arcVelocity (arcCurve α j) (endTime b) =
        arcVelocity (fun u => (α.arc j u).proj) (endTime b) :=
      arcVelocity_inclMap hmem
        ((α.toTangle.contMDiffOn_arcCurve j _ hmem).mdifferentiableWithinAt (by simp))
    show (arcVelocity (arcCurve α j) (endTime b)).1 0 ≠ 0
    rw [e]
    exact α.isTangleBand.transverse j b
  obtain ⟨η₁, c, hη₁, hc, hce, hcd, hcc⟩ := h.exists_curveCoords hmem
    (contMDiff_fst.comp_contMDiffOn hcurve) (θ := x.1) (congrArg Prod.fst hx) htrans
  obtain ⟨H, hH, hHe⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hcurve))
  let rev : ℝ → ℝ := fun τ => cond b (1 - τ) τ
  have hrev : ContDiff ℝ ∞ rev := by cases b <;> simp only [rev, cond_false, cond_true] <;> fun_prop
  let ρ : ℝ → ℝ := fun τ => (c (rev τ)).2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_snd.comp (hc.comp hrev)
  have hrev0 : rev 0 = endTime b := endDist_zero b
  have hρ0 : ρ 0 = 0 := by simp only [ρ, hrev0, hce]
  have hρd : deriv ρ 0 ≠ 0 := by
    have hd : HasDerivAt rev (cond b (-1) 1) 0 := by
      cases b
      · exact hasDerivAt_id 0
      · exact (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : DifferentiableAt ℝ (fun t => (c t).2) (rev 0) :=
      ((contDiff_snd.comp hc).differentiable (by simp)) _
    rw [show ρ = (fun t => (c t).2) ∘ rev from rfl, (h2.hasDerivAt.comp 0 hd).deriv, hrev0]
    exact mul_ne_zero hcd (by cases b <;> norm_num)
  have hpath : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ η₁ → c (rev τ) ∈ stripDomain ∧
      arcCurve α j (rev τ) = wallMap π (ρ τ) ((c (rev τ)).1, H (rev τ)) := by
    intro τ hτ hτη
    have ht := endDist_mem b hτ
    obtain ⟨h1, h2⟩ := hcc _ ht (by
      cases b <;> simpa [rev, endTime, abs_of_nonneg hτ.1] using hτη)
    exact ⟨h1, Prod.ext h2 (hHe ht).symm⟩
  -- the depth grows near the end
  have hnn : ∀ τ ∈ Icc 0 (min η₁ 1), 0 ≤ ρ τ := fun τ hτ =>
    (hpath τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ (hτ.2.trans (min_le_left _ _))).1.2.1
  have hρpos : 0 < deriv ρ 0 := by
    refine lt_of_le_of_ne ?_ hρd.symm
    by_contra hneg
    obtain ⟨σ, hσ, hσm⟩ := ((MonotoneInterpolation.eventually_pos_of_deriv_pos
      (f := fun τ => -ρ τ) ((hρ.differentiable (by simp)) 0).neg (by simp [hρ0])
      (by rw [deriv.fun_neg]; linarith [not_le.1 hneg])).and
        (Ioc_mem_nhdsGT (lt_min hη₁ one_pos))).exists
    linarith [hnn σ ⟨hσm.1.le, hσm.2⟩]
  obtain ⟨e, he, hpos⟩ := Metric.eventually_nhds_iff.1
    (((hρ.continuous_deriv (by simp)).tendsto 0).eventually_const_lt hρpos)
  set η := min (min η₁ (e / 2)) (1 / 4)
  have hη : 0 < η := lt_min (lt_min hη₁ (half_pos he)) (by norm_num)
  have hmono : StrictMonoOn ρ (Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) hρ.continuous.continuousOn fun τ hτ => ?_
    rw [interior_Icc] at hτ
    refine hpos ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    linarith [hτ.2, (min_le_left _ _ : η ≤ min η₁ (e / 2)), min_le_right η₁ (e / 2)]
  have hsub : ∀ τ ∈ Icc 0 η, τ ∈ Icc (0 : ℝ) 1 ∧ τ ≤ η₁ := fun τ hτ =>
    ⟨⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (by norm_num))⟩,
      hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨lam, ε, hε, hlam, hlam0, hlamd, hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_rightInverse_of_nonneg hη hρ hρ0
      (fun τ hτ => (hpath τ (hsub τ hτ).1 (hsub τ hτ).2).1.2.1) hρd
  refine ⟨lam, fun r => ((c (rev (lam r))).1, H (rev (lam r))), η, min ε 1, hη, min_le_right _ _,
    lt_min hε one_pos, hlam, hlam0, hlamd, (contDiff_fst.comp (hc.comp (hrev.comp hlam))).prodMk
      (hH.comp (hrev.comp hlam)), ?_, fun r hr => ?_, fun τ hτ r y hr e' => ?_⟩
  · simp only [hlam0, hrev0, hce]
    exact Prod.ext rfl ((hHe hmem).trans (congrArg Prod.snd hx))
  · obtain ⟨h1, h2⟩ := hinv r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    refine ⟨h1, ?_⟩
    have := (hpath _ (hsub _ h1).1 (hsub _ h1).2).2
    rwa [h2] at this
  · obtain ⟨h1, h2⟩ := hinv r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    obtain ⟨hm, hp⟩ := hpath τ (hsub τ hτ).1 (hsub τ hτ).2
    refine hmono.injOn hτ h1 ?_
    rw [h2]
    have e2 : π ((c (rev τ)).1, ρ τ) = π (y.1, r) := congrArg Prod.fst (hp.symm.trans e')
    exact ((h.strip.eq_iff _ hm _ ⟨trivial, hr.1,
      hr.2.trans_lt ((min_le_right _ _).trans_lt one_lt_two)⟩).1 e2).1

end Skein.MarkedBridge
