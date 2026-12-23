import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetOps

/-!
# The orientation of a surface followed by a cylinder

In whiskering on the right the framing of the cylinder is pushed forward by the sliding and then
changed by multiples of the height component along the curve. This keeps the determinant, so the
oriented surface is the horizontal composite with the oriented cylinder.

## Main results

* `CobordismLow.FramedTwoBordism.IsWhiskerRight.oriented`: the oriented 2-bordism of a whiskering on
  the right is a horizontal composite with a cylinder.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- The differential of undoing a slide in time. -/
theorem hasFDerivAt_unshear {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (q : SurfaceSpace) :
    HasFDerivAt (fun x ↦ unshear c x)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
        (((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)) -
            (deriv c q.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
          ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))) q := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  exact h1.prodMk ((((hasFDerivAt_fst (𝕜 := ℝ)).comp q h2).sub
    (((hc.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q h1)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp q h2))

namespace FramedSurface

/-- A frame of a slid cylinder which differs from the pushed forward framing by multiples of the
height component in the time direction is positive. -/
theorem hasSign_shearFrame {S : FramedSurface} (hS : S.IsHeightInvariant) {c μ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) {q : SurfaceSpace}
    (hw : Canon.IsTangentFrame (S.orientation.shear c hc).carrier q (S.shearFrame c μ q)) :
    (S.orientation.shear c hc).HasSign q (S.shearFrame c μ q) 1 := by
  set e : Canon.SurfaceAmbient ≃ₜ Canon.SurfaceAmbient :=
    Canon.planeProd Canon.BordismAmbient (Canon.timeShearPlane c hc)
  set r := unshear c q
  have hr : r ∈ S.carrier := (Canon.SignedSubmanifold.mem_shear _ hc q).1 hw.1
  obtain ⟨γ, σ, hγ⟩ := (S.orientedCurve hS).exists_hasSign (hS.mem_iff 0 r |>.1 hr)
  have hE := (S.orientedCurve hS).hasSign_cylinderFrame hγ r.1
  rw [cylinder_orientedCurve hS] at hE
  obtain ⟨A, hA, hAe⟩ := S.orientation.isSubmanifold.exists_frameComb
    (S.orientation.isTangentFrame hE) (S.orientation.isTangentFrame (hasSign_frame hr))
  have hsgn : detSign A.det = σ := by
    rcases hA.lt_or_gt with h | h
    · have := Canon.SignedSubmanifold.hasSign_unique (hasSign_frame (S := S) hr)
        (hAe ▸ S.orientation.hasSign_of_det_neg hE h)
      rw [detSign_of_neg h, this, neg_neg] at *
    · have := Canon.SignedSubmanifold.hasSign_unique (hasSign_frame (S := S) hr)
        (hAe ▸ S.orientation.hasSign_of_det_pos hE h)
      rw [detSign_of_pos h, ← this]
  set d := deriv c q.1
  set k := (μ (q.2.1 - c q.1) - 1) * d
  set E : Fin 2 → SurfaceSpace := ![(1, (d, 0)), (0, ((γ 0).1, (γ 0).2))]
  have hdE : ∀ i, fderiv ℝ e.symm q (E i) = Canon.cylinderFrame γ i := fun i ↦ by
    have he : (e.symm : SurfaceSpace → SurfaceSpace) = fun x ↦ unshear c x := rfl
    rw [he, (hasFDerivAt_unshear hc q).fderiv]
    fin_cases i <;> simp [E, d, Canon.cylinderFrame, Prod.ext_iff]
  have hEs : (S.orientation.shear c hc).HasSign q E σ := by
    rw [Canon.SignedSubmanifold.shear, Canon.SignedSubmanifold.hasSign_transport]
    have he : fderiv ℝ e.symm q ∘ E = Canon.cylinderFrame γ := funext hdE
    change S.orientation.HasSign r (fderiv ℝ e.symm q ∘ E) σ
    rw [he]
    exact hE
  have hv : ∀ i, S.frame r i = A i 0 • ((1 : ℝ), (0 : ℝ × Ambient)) + A i 1 • ((0 : ℝ), γ 0) :=
    fun i ↦ by
      rw [congrFun hAe i]
      simp [Canon.frameComb, Canon.cylinderFrame, Fin.sum_univ_two]
  have hwE : ∀ i, S.shearFrame c μ q i =
      (A i 0 • E 0 + A i 1 • E 1) + (A i 0 * k) • ((0 : ℝ), ((1 : ℝ), (0 : Ambient))) := fun i ↦ by
    change S.frame r i + _ = _
    rw [show S.frame (unshear c q) i = S.frame r i from rfl, hv i]
    simp [E, k, d, Prod.ext_iff]
    ring
  obtain ⟨y, hy⟩ : ∃ y : ℝ, k • ((0 : ℝ), ((1 : ℝ), (0 : Ambient))) = y • E 1 := by
    by_cases hk : k = 0
    · exact ⟨0, by simp [hk]⟩
    obtain ⟨i, hi⟩ : ∃ i, A i 0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (by simp [Matrix.det_fin_two, h])
    obtain ⟨B, -, hB⟩ := (S.orientation.shear c hc).isSubmanifold.exists_frameComb
      ((S.orientation.shear c hc).isTangentFrame hEs) hw
    have h := (congrFun hB i).symm.trans (hwE i)
    simp only [Canon.frameComb, Fin.sum_univ_two] at h
    have h0 : B i 0 = A i 0 := by simpa [E] using congrArg Prod.fst h
    refine ⟨(B i 1 - A i 1) / A i 0, ?_⟩
    rw [h0] at h
    have h' : (A i 0 * k) • ((0 : ℝ), ((1 : ℝ), (0 : Ambient))) = (B i 1 - A i 1) • E 1 := by
      rw [sub_smul, eq_sub_iff_add_eq]
      exact add_left_cancel (a := A i 0 • E 0) (by rw [h]; abel)
    rw [div_eq_inv_mul, ← smul_smul _ (B i 1 - A i 1), ← h', smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hi, one_mul]
  set B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![A 0 0, A 0 1 + A 0 0 * y; A 1 0, A 1 1 + A 1 0 * y]
  have hBe : S.shearFrame c μ q = Canon.frameComb B E := funext fun i ↦ by
    rw [hwE i, mul_smul, hy, smul_smul]
    fin_cases i <;> simp [B, Canon.frameComb, Fin.sum_univ_two, add_smul, add_assoc]
  have hBd : B.det = A.det := by
    simp [B, Matrix.det_fin_two]
    ring
  rw [hBe]
  rcases hA.lt_or_gt with h | h
  · rw [detSign_of_neg h] at hsgn
    have := (S.orientation.shear c hc).hasSign_of_det_neg hEs (hBd ▸ h)
    rwa [← hsgn, neg_neg] at this
  · rw [detSign_of_pos h] at hsgn
    have := (S.orientation.shear c hc).hasSign_of_det_pos hEs (hBd ▸ h)
    rwa [← hsgn] at this

end FramedSurface

namespace FramedTwoBordism

variable {X Y Z : FramedPoints}

/-- The oriented 2-bordism of a whiskering on the right is a horizontal composite with a
cylinder. -/
theorem IsWhiskerRight.oriented {A B : FramedBordism X Y} {S : FramedTwoBordism A B}
    {L : FramedBordism Y Z} {U : FramedTwoBordism (A.comp L) (B.comp L)}
    (h : IsWhiskerRight S L U) :
    Canon.TwoBordism.IsHorizComp S.oriented (Canon.TwoBordism.id L.oriented)
      (U.oriented.copy (A.oriented_comp L) (B.oriented_comp L)) := by
  obtain ⟨c, μ, η, hη, hc, -, -, hS, hl, hr⟩ := h
  obtain ⟨K, hK⟩ := hc.exists_eq
  obtain ⟨δ, hδ, hL, -⟩ := L.exists_collar
  set ζ := min η δ
  refine ⟨c, ⟨hc.contDiff, hc.nonneg, K, hK⟩, ζ, lt_min hη hδ, ?_, ?_, ?_, ?_⟩
  · rw [← Y.orientation_sheet]
    exact hS.orientation.mono fun q (hq : c q.1 - ζ < q.2.1) ↦
      show c q.1 - η < q.2.1 by linarith [min_le_left η δ]
  · change Canon.SignedSubmanifold.AgreeOn _ (L.oriented.toSubmanifold.cylinder.shear _ _) _
    rw [L.cylinder_oriented, ← Canon.SignedSubmanifold.shear_sheet Y.orientedPoints hc.contDiff]
    refine (Canon.SignedSubmanifold.AgreeOn.shear _ (Y.orientation_sheet ▸ hL.orientation)
      hc.contDiff).mono
      fun q (hq : q.2.1 < c q.1 + ζ) ↦ ?_
    change q.2.1 - c q.1 < δ
    linarith [min_le_right η δ]
  · rw [Canon.TwoBordism.copy_toSubmanifold]
    exact hl.orientation.mono fun q (hq : q.2.1 < c q.1 + ζ) ↦
      show q.2.1 < c q.1 + η by linarith [min_le_left η δ]
  · rw [Canon.TwoBordism.copy_toSubmanifold]
    change Canon.SignedSubmanifold.AgreeOn _ U.toSurface.orientation
      (L.oriented.toSubmanifold.cylinder.shear c hc.contDiff)
    rw [L.cylinder_oriented]
    have hopen : IsOpen (Canon.rightOfCurve fun s ↦ c s - η) :=
      Canon.isOpen_rightOfCurve (hc.contDiff.continuous.sub continuous_const)
    refine (agreeOn_orientation hopen (fun q hq ↦ ?_) fun q hq hqU ↦ ?_).mono
      fun q (hq : c q.1 - ζ < q.2.1) ↦ show c q.1 - η < q.2.1 by linarith [min_le_left η δ]
    · rw [Canon.SignedSubmanifold.mem_shear]
      exact (hr q hq).1
    · rw [(hr q hq).2]
      refine hasSign_shearFrame L.isHeightInvariant hc.contDiff ?_
      rw [← (hr q hq).2]
      refine (Canon.isTangentFrame_congr (mem_of_superset (hopen.mem_nhds hq) fun p hp ↦ ?_)).1
        (U.toSurface.isTangentFrame q hqU)
      rw [mem_ofPred_eq, Canon.SignedSubmanifold.mem_shear]
      exact (hr p hp).1

end FramedTwoBordism

end CobordismLow
