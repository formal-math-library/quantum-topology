/-
Placements of the sheet model preserve orientation.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetCover
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orientation of the placements

Fibre maps of positive scale are joined to the identity by such maps, so their Jacobians are
positive; hence so is that of the map from one placed model to another.

## Main results

* `FarFloer.HaydenSundberg.det_fderiv_sheetMove_pos`.
* `FarFloer.HaydenSundberg.BoreMoves.det_fderiv_placement_comp_pos`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Jacobian at the end of a family of invertible maps from the identity is positive. -/
theorem det_fderiv_pos_of_family {F : ℝ × E3 → E3} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ x, F (0, x) = x)
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ G : E3 → E3, ContDiff ℝ ∞ G ∧ ∀ x, G (F (s, x)) = x) (x : E3) :
    0 < (fderiv ℝ (fun y => F (1, y)) x).det := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he : ∀ s, fderiv ℝ (fun y => F (s, y)) x =
      (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3) := fun s =>
    ((hF.differentiable hn (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  have hcont : Continuous fun s => (fderiv ℝ (fun y => F (s, y)) x).det := by
    simp only [he]
    exact ContinuousLinearMap.continuous_det.comp (((hF.continuous_fderiv hn).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
  have h1 : (fderiv ℝ (fun y => F (0, y)) x).det = 1 := by
    rw [show (fun y => F (0, y)) = id from funext h0, fderiv_id]
    exact LinearMap.det_id
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (fderiv ℝ (fun y => F (s, y)) x).det ≠ 0 := fun s hs hd => by
    obtain ⟨G, hG, hl⟩ := hinv s hs
    have hcomp := (hG.differentiable hn (F (s, x))).hasFDerivAt.comp x
      ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable hn x).hasFDerivAt
    rw [show G ∘ (F ∘ fun y => (s, id y)) = id from funext hl] at hcomp
    have h := congrArg ContinuousLinearMap.det (hcomp.unique (hasFDerivAt_id x))
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h
    rw [show LinearMap.det (fderiv ℝ (F ∘ fun y => (s, id y)) x : E3 →ₗ[ℝ] E3) = 0 from hd,
      mul_zero] at h
    exact zero_ne_one h
  by_contra hn'
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    ⟨not_lt.1 hn', by rw [h1]; exact zero_le_one⟩
  exact hne s hs hzero

/-- **A fibre map with positive scale has positive Jacobian.** -/
theorem det_fderiv_sheetMove_pos {X : ℝ → ℝ} {c : ℂ} {l : ℝ → ℂ} {r θ : ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
    (hr0 : ∀ u, 0 < r u) (x : E3) : 0 < (fderiv ℝ (sheetMove X c l r θ) x).det := by
  let F : ℝ × E3 → E3 := fun p => (sheetCoord X).symm ((sheetCoord X p.2).1,
    c + (p.1 : ℂ) * l (sheetCoord X p.2).1 +
      ((1 - p.1 + p.1 * r (sheetCoord X p.2).1 : ℝ) : ℂ) *
        Complex.exp (((p.1 * θ (sheetCoord X p.2).1 : ℝ) : ℂ) * Complex.I) *
          ((sheetCoord X p.2).2 - c))
  have hF : ContDiff ℝ ∞ F := by
    have hq := (contDiff_sheetCoord hX).comp (contDiff_snd (E := ℝ) (F := E3))
    have hu := contDiff_fst.comp hq
    have hof : ∀ {f : ℝ × E3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p : ℂ) :=
      fun hf => Complex.ofRealCLM.contDiff.comp hf
    exact (contDiff_sheetCoord_symm hX).comp (hu.prodMk ((contDiff_const.add
      ((hof contDiff_fst).mul (hl.comp hu))).add (((hof ((contDiff_const.sub contDiff_fst).add
        (contDiff_fst.mul (hr.comp hu)))).mul ((hof (contDiff_fst.mul (hθ.comp hu))).mul
          contDiff_const).cexp).mul ((contDiff_snd.comp hq).sub contDiff_const))))
  have hstage : ∀ s y, F (s, y) = sheetMove X c (fun u => (s : ℂ) * l u)
      (fun u => 1 - s + s * r u) (fun u => s * θ u) y := fun s y => rfl
  have h0 : ∀ y, F (0, y) = y := fun y => by simp [F]
  have h := det_fderiv_pos_of_family hF h0 (fun s hs => by
    have hpos : ∀ u, 0 < 1 - s + s * r u := fun u => by
      rcases hs.1.eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith [mul_pos e (hr0 u), hs.2]
    obtain ⟨-, -, G, hG, hG', -⟩ := sheetMove_spec (c := c) hX
      (contDiff_const.mul hl : ContDiff ℝ ∞ fun u => (s : ℂ) * l u)
      (contDiff_const.add (contDiff_const.mul hr) : ContDiff ℝ ∞ fun u => 1 - s + s * r u)
      (contDiff_const.mul hθ : ContDiff ℝ ∞ fun u => s * θ u) fun u => (hpos u).ne'
    exact ⟨G, hG, fun y => by rw [hstage]; exact hG' y⟩) x
  have h1 : (fun y => F (1, y)) = sheetMove X c l r θ := funext fun y => by
    rw [hstage]
    simp
  rwa [h1] at h

namespace BoreMoves

variable {S : SheetData} (M₀ M₁ : BoreMoves S)

/-- A placement has positive Jacobian on the model region. -/
theorem det_fderiv_placement_pos (H : S.IsGood) {ι : E3 → E3} (hout : EqOn ι id S.outerSet)
    (hbore : ∀ i, EqOn ι (M₀.move i) (S.boreSet i)) {x : E3} (hx : x ∈ S.modelRegion) :
    0 < (fderiv ℝ ι x).det := by
  rcases hx with hx | hx
  · rw [(hout.eventuallyEq_of_mem (H.isOpen_outerSet.mem_nhds hx)).fderiv_eq, fderiv_id]
    exact zero_lt_one.trans_eq LinearMap.det_id.symm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [((hbore i).eventuallyEq_of_mem
      ((SheetData.IsGood.isOpen_boreSet i).mem_nhds hi)).fderiv_eq]
    exact det_fderiv_sheetMove_pos H.contDiff_X (M₀.contDiff_l i) (M₀.contDiff_r i)
      (M₀.contDiff_θ i) (M₀.r_pos i) x

/-- **From one placed model to another the Jacobian is positive.** -/
theorem det_fderiv_placement_comp_pos (H : S.IsGood) {ι₀ ι₀' ι₁ : E3 → E3}
    (hout₀ : EqOn ι₀ id S.outerSet) (hbore₀ : ∀ i, EqOn ι₀ (M₀.move i) (S.boreSet i))
    (hout₁ : EqOn ι₁ id S.outerSet) (hbore₁ : ∀ i, EqOn ι₁ (M₁.move i) (S.boreSet i))
    (h₀ : ∀ x ∈ S.modelRegion, ι₀' (ι₀ x) = x ∧ ContDiffAt ℝ ∞ ι₀ x)
    (h₁ : ∀ x ∈ S.modelRegion, ContDiffAt ℝ ∞ ι₁ x) {y : E3}
    (hy : y ∈ ι₀ '' S.modelRegion) (hs : ContDiffAt ℝ ∞ ι₀' y) :
    0 < (fderiv ℝ (ι₁ ∘ ι₀') y).det := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hA := ((h₀ x hx).2.differentiableAt hn).hasFDerivAt
  have hB := (hs.differentiableAt hn).hasFDerivAt
  have hC : HasFDerivAt ι₁ (fderiv ℝ ι₁ x) (ι₀' (ι₀ x)) := by
    rw [(h₀ x hx).1]
    exact ((h₁ x hx).differentiableAt hn).hasFDerivAt
  have hopen : IsOpen S.modelRegion :=
    H.isOpen_outerSet.union (isOpen_iUnion fun i => SheetData.IsGood.isOpen_boreSet i)
  have hid : HasFDerivAt id ((fderiv ℝ ι₀' (ι₀ x)).comp (fderiv ℝ ι₀ x)) x :=
    (hB.comp x hA).congr_of_eventuallyEq ((hopen.eventually_mem hx).mono fun z hz =>
      (h₀ z hz).1.symm)
  have hdet := congrArg ContinuousLinearMap.det (hid.unique (hasFDerivAt_id x))
  rw [(hC.comp (ι₀ x) hB).fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet ⊢
  refine mul_pos (det_fderiv_placement_pos M₁ H hout₁ hbore₁ hx) (pos_of_mul_pos_left
    (lt_of_lt_of_eq one_pos hdet.symm) (le_of_lt (det_fderiv_placement_pos M₀ H hout₀ hbore₀ hx)))

end BoreMoves

end FarFloer.HaydenSundberg

end
