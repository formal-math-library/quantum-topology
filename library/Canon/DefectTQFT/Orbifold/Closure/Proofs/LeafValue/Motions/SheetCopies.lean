/-
The copies on the two sheets of a motion of the screen.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayMotion

/-!
# A motion of the screen on both sheets

A motion of the depth, the place across and the time of the screen, supported at small times of
the screen, is copied to the two sheets by affine times, one before the middle time and one after
it.  The copies together are one motion of the cube.

## Main definitions

* `FurtherProofs.Orbifold.sheetPoint`: a point with its time changed affinely.

## Main results

* `FurtherProofs.Orbifold.exists_screenCopy`: the copy on one sheet.
* `FurtherProofs.Orbifold.exists_sheetCopies`: the two copies in one motion.
-/

open Set Filter Function Topology RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- A point with the time `α + β v` for its time `v`. -/
def sheetPoint (α β : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1, y.2.1, α + β * y.2.2)

/-- Its inverse is again one. -/
theorem sheetPoint_symm {α β : ℝ} (hβ : β ≠ 0) (y : ℝ × ℝ × ℝ) :
    sheetPoint α β (sheetPoint (-α / β) β⁻¹ y) = y ∧
      sheetPoint (-α / β) β⁻¹ (sheetPoint α β y) = y := by
  refine ⟨?_, ?_⟩ <;> refine Prod.ext rfl (Prod.ext rfl ?_) <;>
    simp only [sheetPoint] <;> field_simp <;> ring

theorem contDiff_sheetPoint (α β : ℝ) : ContDiff ℝ ∞ (sheetPoint α β) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd.snd)))

theorem fderiv_sheetPoint (α β : ℝ) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sheetPoint α β) y v = (v.1, v.2.1, β * v.2.2) := by
  have h : HasFDerivAt (sheetPoint α β) _ y :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fst.prodMk
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).snd.const_mul β).const_add α))
  rw [h.fderiv]
  simp

/-- **The copy of a motion of the screen on one sheet.** -/
theorem exists_screenCopy {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hSc : IsCompact S)
    (h0 : ∀ y, G 0 y = y) (hid : ∀ t, ∀ y ∉ S, G t y = y) (hi : ∀ t, Injective (G t))
    (hd : ∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
      (fderiv ℝ (G t) y (0, 0, 1)))
    {α β : ℝ} (hβ : β ≠ 0) (hS : sheetPoint α β '' S ⊆ openCube) :
    ∃ (C : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => C z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ y, C 0 y = y) ∧ (∀ t, ∀ y ∉ K, C t y = y) ∧ (∀ t, Injective (C t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (C t) y (1, 0, 0)) (fderiv ℝ (C t) y (0, 1, 0))
        (fderiv ℝ (C t) y (0, 0, 1))) ∧
      K = sheetPoint α β '' S ∧
      ∀ t y, C t y = sheetPoint α β (G t (sheetPoint (-α / β) β⁻¹ y)) := by
  set Θ := sheetPoint α β
  set Ξ := sheetPoint (-α / β) β⁻¹
  have hGt : ∀ t, Differentiable ℝ (G t) := fun t =>
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hΘ : Differentiable ℝ Θ := (contDiff_sheetPoint α β).differentiable (by simp)
  have hΞ : Differentiable ℝ Ξ := (contDiff_sheetPoint _ _).differentiable (by simp)
  refine ⟨fun t y => Θ (G t (Ξ y)), Θ '' S,
    (contDiff_sheetPoint α β).comp (hG.comp (contDiff_fst.prodMk
      ((contDiff_sheetPoint _ _).comp contDiff_snd))),
    hSc.image (contDiff_sheetPoint α β).continuous, hS, fun y => ?_, fun t y hy => ?_,
    fun t y y' e => ?_, fun t y => ?_, rfl, fun t y => rfl⟩
  · simp only [h0, Θ, Ξ, (sheetPoint_symm hβ y).1]
  · show Θ (G t (Ξ y)) = y
    rw [hid t _ fun h => hy ⟨_, h, (sheetPoint_symm hβ y).1⟩]
    exact (sheetPoint_symm hβ y).1
  · have e₁ := congrArg Ξ e
    simp only [Θ, Ξ, (sheetPoint_symm hβ _).2] at e₁
    have e₂ := congrArg (sheetPoint α β) (hi t e₁)
    rwa [(sheetPoint_symm hβ y).1, (sheetPoint_symm hβ y').1] at e₂
  · have hder : HasFDerivAt (fun y => Θ (G t (Ξ y))) ((fderiv ℝ Θ (G t (Ξ y))).comp
        ((fderiv ℝ (G t) (Ξ y)).comp (fderiv ℝ Ξ y))) y :=
      (hΘ _).hasFDerivAt.comp y ((hGt t _).hasFDerivAt.comp y (hΞ y).hasFDerivAt)
    rw [hder.fderiv]
    have h := hd t (Ξ y)
    have e : ((0 : ℝ), (0 : ℝ), β⁻¹ * 1) = β⁻¹ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    simp only [ContinuousLinearMap.comp_apply, Θ, Ξ, fderiv_sheetPoint, mul_zero, e, map_smul]
    generalize fderiv ℝ (G t) (sheetPoint (-α / β) β⁻¹ y) (1, 0, 0) = a at h ⊢
    generalize fderiv ℝ (G t) (sheetPoint (-α / β) β⁻¹ y) (0, 1, 0) = b at h ⊢
    generalize fderiv ℝ (G t) (sheetPoint (-α / β) β⁻¹ y) (0, 0, 1) = c at h ⊢
    refine h.trans_eq ?_
    simp only [det3, Prod.smul_mk, smul_eq_mul]
    field_simp

/-- **The copies on the two sheets in one motion**: before and after the middle time it is the
copy of that sheet. -/
theorem exists_sheetCopies {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)} {b : ℝ}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hSc : IsCompact S)
    (hS : S ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Icc (-b) b)
    (h0 : ∀ y, G 0 y = y) (hid : ∀ t, ∀ y ∉ S, G t y = y) (hi : ∀ t, Injective (G t))
    (hd : ∀ t y, 0 < det3 (fderiv ℝ (G t) y (1, 0, 0)) (fderiv ℝ (G t) y (0, 1, 0))
      (fderiv ℝ (G t) y (0, 0, 1)))
    {α β : Bool → ℝ} (hβ : ∀ c, β c ≠ 0)
    (hrange : ∀ c, ∀ v ∈ Icc (-b) b, α c + β c * v ∈ Ioo 0 1 ∧
      0 < outward c * (α c + β c * v - 1 / 2)) :
    ∃ (C : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => C z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ y, C 0 y = y) ∧ (∀ t, ∀ y ∉ K, C t y = y) ∧ (∀ t, Injective (C t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (C t) y (1, 0, 0)) (fderiv ℝ (C t) y (0, 1, 0))
        (fderiv ℝ (C t) y (0, 0, 1))) ∧
      (∀ y : ℝ × ℝ × ℝ, (∀ c, b < |(y.2.2 - α c) / β c|) → C 1 =ᶠ[𝓝 y] id) ∧
      ∀ (c : Bool) (y : ℝ × ℝ × ℝ), 0 < outward c * (y.2.2 - 1 / 2) →
        C 1 =ᶠ[𝓝 y] fun z => sheetPoint (α c) (β c) (G 1 (sheetPoint (-α c / β c) (β c)⁻¹ z)) := by
  have hin : ∀ c, sheetPoint (α c) (β c) '' S ⊆ openCube := fun c => by
    rintro _ ⟨⟨d, u, v⟩, hy, rfl⟩
    obtain ⟨hd', hu, hv⟩ := hS hy
    exact ⟨⟨hd', hu⟩, (hrange c v hv).1⟩
  obtain ⟨C₁, K₁, s₁, c₁, k₁, z₁, i₁, j₁, d₁, eK₁, e₁⟩ :=
    exists_screenCopy hG hSc h0 hid hi hd (hβ false) (hin false)
  obtain ⟨C₂, K₂, s₂, c₂, k₂, z₂, i₂, j₂, d₂, eK₂, e₂⟩ :=
    exists_screenCopy hG hSc h0 hid hi hd (hβ true) (hin true)
  obtain ⟨C, K, hC, hKc, hK, hC0, hCid, hCi, hCd, hCe, -⟩ :=
    exists_motion_comp s₁ s₂ ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ z₁ z₂ i₁ i₂ j₁ j₂ d₁ d₂
  have hsign : ∀ c, ∀ y ∈ sheetPoint (α c) (β c) '' S, 0 < outward c * (y.2.2 - 1 / 2) := by
    rintro c _ ⟨⟨d, u, v⟩, hy, rfl⟩
    exact (hrange c v (hS hy).2.2).2
  have hoff : ∀ c (z : ℝ × ℝ × ℝ), b < |(z.2.2 - α c) / β c| →
      z ∉ sheetPoint (α c) (β c) '' S := by
    rintro c _ hz ⟨⟨d, u, v⟩, hy, rfl⟩
    simp only [sheetPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ (hβ c)] at hz
    exact hz.not_ge (abs_le.2 (hS hy).2.2)
  refine ⟨C, K, hC, hKc, hK, hC0, hCid, hCi, hCd, fun y hy => ?_, fun c y hy => ?_⟩
  · have ho : ∀ c : Bool, ∀ᶠ z in 𝓝 y, z ∉ sheetPoint (α c) (β c) '' S := fun c => by
      filter_upwards [(((continuous_snd.comp continuous_snd).sub continuous_const).div_const
        (β c)).abs.continuousAt.eventually (eventually_gt_nhds (hy c))] with z hz
      exact hoff c z hz
    filter_upwards [ho false, ho true] with z hf ht
    rw [hCe, i₁ 1 z (eK₁ ▸ hf), i₂ 1 z (eK₂ ▸ ht)]
    rfl
  filter_upwards [((continuous_const.mul ((continuous_snd.comp continuous_snd).sub
    continuous_const))).continuousAt.eventually (eventually_gt_nhds hy)] with z hz
  rw [hCe]
  cases c
  · have hn : C₁ 1 z ∉ K₂ := fun h => by
      have h₂ := hsign true _ (eK₂ ▸ h)
      have hz' : C₁ 1 z ∈ K₁ ∨ C₁ 1 z = z := by
        by_cases hm : C₁ 1 z ∈ K₁
        · exact .inl hm
        · exact .inr (j₁ 1 (i₁ 1 _ hm))
      rcases hz' with hm | hm
      · have h₁ := hsign false _ (eK₁ ▸ hm)
        simp [outward] at h₁ h₂
        linarith
      · rw [hm] at h₂
        simp [outward] at h₂ hz
        linarith
    rw [i₂ 1 _ hn, e₁]
  · have hn : z ∉ K₁ := fun h => by
      have h₁ := hsign false _ (eK₁ ▸ h)
      simp [outward] at h₁ hz
      linarith
    rw [i₁ 1 _ hn, e₂]

end FurtherProofs.Orbifold

end
