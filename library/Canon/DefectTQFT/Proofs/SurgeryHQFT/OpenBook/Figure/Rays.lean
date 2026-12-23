/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Axis
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Regular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign

/-!
# The time along the rays of a drawn system

In a drawn system the time of a ray after straightening is affine, and with the stretch from the
window of its flip back to the time of the face it runs over the times of the ray in the system.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.rayTime`: the time of a spider next to a face.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.faceSpan`: from the window to the time of a face.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.eventually_spider_ray`: a spider along a ray.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsDrawn.image_time_eq`: the times of a ray.
-/

open Set Filter Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ}

/-- The time of a spider in the coordinates of a face. -/
def rayTime (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ) (j : Fin 4)
    (z : ℝ × ℝ × ℝ) : ℝ :=
  windowTime F k (S (slot f.order (TetraSystem.inward j z.1 z.2.1 z.2.2)))

/-- The time at which a spider meets a face. -/
def windowEdge (f : Flip (Vertex n) N) (F k : ℕ) (j : Fin 4) : ℝ :=
  (k + 1 / 2 - sense f j * (MoveBall.rate / 12)) / F

/-- The times between the edge of the window of a flip and the time `L` of a face. -/
def faceSpan (f : Flip (Vertex n) N) (F k : ℕ) (j : Fin 4) (L : ℝ) : Set ℝ :=
  if sense f j = 1 then Icc L (windowEdge f F k j) else Icc (windowEdge f F k j) L

theorem sense_lowerFace (f : Flip (Vertex n) N) (b : Bool) :
    sense f (lowerFace f.order b) = 1 := by
  cases b <;> simp [sense, lowerFace, DualModel.isUpper, outward]

theorem sense_upperFace (f : Flip (Vertex n) N) (b : Bool) :
    sense f (upperFace f.order b) = -1 := by
  cases b <;> simp [sense, upperFace, DualModel.isUpper, outward]

theorem sense_eq_or (f : Flip (Vertex n) N) (j : Fin 4) : sense f j = 1 ∨ sense f j = -1 :=
  abs_eq zero_le_one |>.1 (abs_sense f j)

theorem sense_mul_rise_pos (f : Flip (Vertex n) N) (r : Ratios) (j : Fin 4) :
    0 < sense f j * MoveBall.rise (slope r) (f.order.symm j) := by
  rw [rise_slope, sense]
  have := r.pos (f.order.symm j)
  cases DualModel.isUpper (f.order.symm j) <;> simp [outward] <;> positivity

section Ray

variable (f : Flip (Vertex n) N) {r : Ratios} {δ : ℝ} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F k : ℕ}
  {j : Fin 4}

/-- After straightening the time along a ray is affine. -/
theorem rayTime_axis (hS : IsStraightening (slope r) δ S) {s : ℝ} (hs : s ∈ Icc 0 δ) :
    rayTime f S F k j (0, 0, s) = windowEdge f F k j +
      MoveBall.rate / 4 * MoveBall.rise (slope r) (f.order.symm j) / F * s := by
  have h := hS.slot_inward f.order r j (x := (0, 0, s)) (by simp [hS.pos.le]) hs.1 hs.2
  simp only at h
  obtain ⟨u', v', hu, hv, he⟩ := exists_slot_inward f.order j 0 0
  obtain rfl : u' = 0 := abs_eq_zero.1 (le_antisymm (by simpa using hu) (abs_nonneg _))
  obtain rfl : v' = 0 := abs_eq_zero.1 (le_antisymm (by simpa using hv) (abs_nonneg _))
  simp only [rayTime]
  rw [h, rayPoint, he]
  have hz : (TetraSystem.inward (f.order.symm j) 0 0 0).2.2 = -sense f j / 3 := by
    rw [TetraSystem.inward_zero_zero, sub_zero, one_smul, DualModel.leg_snd_snd]
    simp only [DualModel.height, sense]
    cases DualModel.isUpper (f.order.symm j) <;> simp [outward] <;> norm_num
  simp [windowTime, windowEdge, MoveBall.along, hz]
  ring

theorem contDiff_rayTime (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (rayTime f S F k j) := by
  have := contDiff_slot f.order
  unfold rayTime windowTime TetraSystem.inward
  fun_prop

/-- The time of a spider runs along a ray in the sense of the face. -/
theorem sense_mul_fderiv_rayTime_pos (hS : IsStraightening (slope r) δ S) (hF : 0 < F) {s : ℝ}
    (hs : s ∈ Ioo 0 δ) :
    0 < sense f j * fderiv ℝ (rayTime f S F k j) (0, 0, s) (0, 0, 1) := by
  have h₁ := ((contDiff_rayTime f (F := F) (k := k) (j := j) hS.contDiff).differentiable (by simp)
    ((0 : ℝ), (0 : ℝ), s)).hasFDerivAt.comp_hasDerivAt_of_eq s (hasDerivAt_axis s) rfl
  have h₂ : HasDerivAt (fun x => rayTime f S F k j (0, 0, x))
      (MoveBall.rate / 4 * MoveBall.rise (slope r) (f.order.symm j) / F) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      fun x hx => rayTime_axis f hS (Ioo_subset_Icc_self hx))
    simpa using ((hasDerivAt_id s).const_mul _).const_add (windowEdge f F k j)
  rw [h₁.unique h₂]
  have := sense_mul_rise_pos f r j
  have : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
  rw [show ∀ e ρ G : ℝ, e * (MoveBall.rate / 4 * ρ / G) = MoveBall.rate / 4 * (e * ρ) / G by
    intros; ring]
  positivity

/-- The times of a spider on a ray are in its window. -/
theorem abs_rayTime_lt (hS : IsStraightening (slope r) δ S) (hF : 0 < F) {s : ℝ}
    (hs : s ∈ Icc 0 (17 / 200 : ℝ)) :
    |(F : ℝ) * rayTime f S F k j (0, 0, s) - (k + 1 / 2)| < 1 / 10 := by
  have hin : TetraSystem.inward j 0 0 s ∈ MoveBall.solid := fun i => by
    rw [← TetraSystem.faceDiffeo_apply j (0, 0, s)]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨q, rfl⟩
    · rw [TetraSystem.bary_faceDiffeo_self]
      linarith [hs.1]
    · rw [TetraSystem.bary_faceDiffeo_succAbove]
      fin_cases q <;> simp [TetraSystem.faceWeights] <;> linarith [hs.2]
  have hv := hS.bijOn.mapsTo (slot_mem_solid f.order hin)
  simp only [rayTime, windowTime]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hF.ne'), add_sub_cancel_left]
  generalize S (slot f.order (TetraSystem.inward j 0 0 s)) = v at hv
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  simp [DualModel.bary] at h₀ h₁ h₂ h₃
  rw [abs_lt]
  simp only [MoveBall.rate]
  constructor <;> linarith

/-- **Along a ray a spider** is the coordinates about the strand at its time. -/
theorem eventually_spider_ray {c : ℝ → Fin n → ℂ} (hS : IsStraightening (slope r) δ S)
    (hF : 0 < F)
    (hcut : IsCut r (flipCorner (c ((k + 1 / 2) / F)) f))
    (hwindow : ∀ t : ℝ, |(F : ℝ) * t - (k + 1 / 2)| ≤ 1 / 10 → c t = c ((k + 1 / 2) / F))
    {s : ℝ} (hs : s ∈ Ioo 0 δ) (hs' : s ≤ 17 / 200) :
    spider (c ((k + 1 / 2) / F)) f S F k ∘ TetraSystem.faceDiffeo j =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), s)]
      laneMap c (faceCorners f j) ∘ fun z => (z.1, z.2.1, rayTime f S F k j z) := by
  have e₁ : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), |z.1| + |z.2.1| ≤ δ ∧ z.2.2 ∈ Icc 0 δ := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => |z.1| + |z.2.1|)
        continuous_const).mem_nhds (show |(0 : ℝ)| + |(0 : ℝ)| < δ by simp [hS.pos]),
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds hs.1 hs.2)] with z h₁ h₂
    exact ⟨le_of_lt h₁, h₂⟩
  have e₂ : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s),
      |(F : ℝ) * rayTime f S F k j z - (k + 1 / 2)| < 1 / 10 :=
    (((continuousAt_const.mul (contDiff_rayTime f hS.contDiff).continuous.continuousAt).sub
      continuousAt_const).abs).eventually
      (eventually_lt_nhds (abs_rayTime_lt f hS hF ⟨hs.1.le, hs'⟩))
  filter_upwards [e₁, e₂] with z h₁ h₂
  refine (spider_inward hcut hS _ _ j h₁.1 h₁.2).trans ?_
  simp only [laneMap, comp_apply]
  rw [hwindow _ h₂.le]
  rfl

end Ray

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {𝒯 : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {Ψ : ℝ × ℝ × ℝ → V.carrier} {c : ℝ → Fin n → ℂ} {l : List (Flip (Vertex n) N)}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {idx : Fin 𝒯.card ≃ Fin l.length}
  {τ : Fin 𝒯.card × Fin 4 → ℝ × ℝ × ℝ → ℝ} {L d : Fin 𝒯.card × Fin 4 → ℝ}

/-- **The times of a ray** are the span of its face and the times of its spider. -/
theorem IsDrawn.image_time_eq (hD : IsDrawn 𝒯 Ψ c l S idx τ L d) (a : Fin 𝒯.card × Fin 4)
    {r : Ratios} {δ : ℝ} (hS : IsStraightening (slope r) δ (S (idx a.1))) (hdδ : d a < δ) :
    (fun s => τ a (0, 0, s)) '' Icc 0 (d a) =
      faceSpan l[(idx a.1).1] l.length (idx a.1).1 a.2 (L a) ∪ (fun s =>
        rayTime l[(idx a.1).1] (S (idx a.1)) l.length (idx a.1).1 a.2 (0, 0, s)) '' Ioc 0 (d a) := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 (idx a.1).pos
  have hrate : (0 : ℝ) < MoveBall.rate ∧ MoveBall.rate ≤ 1 / 50 := by norm_num [MoveBall.rate]
  set f := l[(idx a.1).1] with hf
  set W := fun s : ℝ => rayTime f (S (idx a.1)) l.length (idx a.1).1 a.2 (0, 0, s) with hW
  set e := sense f a.2 with he
  set ρ := MoveBall.rise (slope r) (f.order.symm a.2)
  set E := windowEdge f l.length (idx a.1).1 a.2 with hE
  have hd0 := (hD.reach a).1
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, abs_sense, one_mul]
  have hpos : 0 < MoveBall.rate / 4 * (e * ρ) / l.length := by
    have := sense_mul_rise_pos f r a.2
    have := hrate.1
    positivity
  have hlin : ∀ s ∈ Icc 0 (d a), e * W s = e * E + MoveBall.rate / 4 * (e * ρ) / l.length * s :=
    fun s hs => by
      show e * rayTime f _ _ _ _ _ = _
      rw [rayTime_axis f hS ⟨hs.1, hs.2.trans hdδ.le⟩]
      ring
  have hlev : e * L a ≤ e * E := by
    have hl := hD.level_mem a
    simp only [← hf, ← he] at hl
    simp only [hE, windowEdge, ← he]
    rcases sense_eq_or f a.2 with h | h <;> rw [← he] at h <;> rw [h] at hl ⊢
    · rw [if_pos rfl] at hl
      rw [one_mul, one_mul, le_div_iff₀ hF]
      have := (le_div_iff₀ hF).1 hl.2
      linarith [hrate.2]
    · rw [if_neg (by norm_num)] at hl
      rw [neg_one_mul, neg_one_mul, neg_le_neg_iff, div_le_iff₀ hF]
      have := (div_le_iff₀ hF).1 hl.1
      linarith [hrate.2]
  have hW' : (fun s => e * W s) '' Ioc 0 (d a) = Ioc (e * E) (e * W (d a)) := by
    rw [hlin _ (right_mem_Icc.2 hd0.le),
      image_congr fun s hs => (hlin s (Ioc_subset_Icc_self hs)).trans (add_comm _ _),
      image_affine_Ioc hpos]
    congr 1 <;> ring
  have hEd : e * E ≤ e * W (d a) := by
    rw [hlin _ (right_mem_Icc.2 hd0.le)]
    exact le_add_of_nonneg_right (mul_nonneg hpos.le hd0.le)
  have hτd : τ a (0, 0, d a) = W (d a) := hD.time_reach a
  have hz : τ a (0, 0, 0) = L a := by simpa [← Prod.zero_eq_mk] using hD.time_zero a
  have hmono := hD.strictMonoOn_time a
  have hcont : ContinuousOn (fun s => e * τ a (0, 0, s)) (Icc 0 (d a)) := fun s hs =>
    (((hD.contDiffAt_time a s hs).self_of_nhds.continuousAt.comp
      (f := fun x : ℝ => ((0 : ℝ), (0 : ℝ), x)) (x := s)
      (by fun_prop)).const_mul _).continuousWithinAt
  have himage : (fun s => e * τ a (0, 0, s)) '' Icc 0 (d a) =
      Icc (e * L a) (e * E) ∪ (fun s => e * W s) '' Ioc 0 (d a) := by
    rw [hW', Icc_union_Ioc_eq_Icc hlev hEd]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · have := hmono.monotoneOn (left_mem_Icc.2 hd0.le) hs hs.1
        simpa [hz, ← hf, ← he] using this
      · have := hmono.monotoneOn hs (right_mem_Icc.2 hd0.le) hs.2
        simpa [hτd, ← hf, ← he] using this
    · have := intermediate_value_Icc hd0.le hcont
      simpa [hz, hτd] using this
  have key := congrArg (fun A => (fun x => e * x) '' A) himage
  simp only [image_union, image_image, ← mul_assoc, hee, one_mul] at key
  rw [key]
  congr 1
  rw [faceSpan, ← hE, ← he]
  rcases sense_eq_or f a.2 with h | h <;> rw [← he] at h <;> rw [h]
  · simp
  · rw [if_neg (by norm_num)]
    simp

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
