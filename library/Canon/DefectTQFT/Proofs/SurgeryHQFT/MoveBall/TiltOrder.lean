/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltPlumb
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TurnSamples

/-!
# The order along the direction of a band

In the band of a position the pairing of a plane point with the direction is the form of the
position, so a row there is ordered as soon as the forms of the places of its branches increase.
A leg stays between its coupon and the middle of its face, short of a share it is short of that
part of the offset and beyond it beyond, and on its way a point of the ray is that share of the
shadow away from the middle of the quadrilateral.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.along_sub_band`: pairings in a band.
* `DefectTQFT.MoveBall.PatternPlan.legOffset_mem_face`: the range of an offset.
* `DefectTQFT.MoveBall.PatternPlan.plane_ray`: a point of the ray in the plane.
* `DefectTQFT.MoveBall.PatternPlan.offset_lt_of_lt_share`,
  `DefectTQFT.MoveBall.PatternPlan.lt_offset_of_share_lt`: short of a share and beyond it.
* `DefectTQFT.MoveBall.PatternPlan.isRowOf_tilt_of_strictMono`: rows from increasing pairings.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {k : Fin 5} {j : Fin 4}

/-- The pairing with the direction of a difference. -/
theorem along_sub (b : Bands) (z : ℝ) (p q : ℝ × ℝ) :
    b.along z (p - q) = b.along z p - b.along z q := by
  simp only [Bands.along, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **In the band of a position** the pairing is the form of the position. -/
theorem along_sub_band (ht : plan.IsTurning) {l : Fin 5} {z : ℝ}
    (hz : |z - middleLevel l| ≤ 1 / 25) (p : ℝ × ℝ) :
    (bands ht).along z p =
      planForm (plan.across l) (p - place l 0) + planForm (plan.across l) (place l 0) := by
  have hd : (bands ht).dirAt z = plan.across l := by
    rw [(bands ht).dirAt_band (k := bandPos.symm l) (by rwa [bandHeight_symm])]
    simp [bands]
  simp only [Bands.along, hd, planForm, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The offset of a leg is the form of its place less the middle. -/
theorem legOffset_eq (u : ℝ) : plan.legOffset k j u =
    planForm (plan.across (plan.places.symm k))
      (((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) -
        place (plan.places.symm k) 0) :=
  rfl

/-- **Along the ray** a leg is that share of the shadow away from the middle. -/
theorem plane_ray {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1) :
    ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) =
      place (plan.places.symm k) 0 + rayShare (shareAt u) • plan.faceShift k j := by
  have hm : shareAt u ∈ Icc (0 : ℝ) 1 :=
    squeezedShare_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h := plan.place_straighten_ray k j hm
  have e : plan.cellSpace k (leg j u) = cellMap plan.tiltMap (plan.places.symm k)
      (shareAt u • leg (faceSlot plan.places k j) 1) := by
    rw [DualModel.leg_eq_smul hu.1, cellSpace_ray, shareAt, squeezedShare]
    ring_nf
  simp only [e, cellMap, layerMap, h, Prod.mk.eta]

theorem rayShare_shareAt_one : rayShare (shareAt 1) = 1 := by
  rw [shareAt_one]
  exact rayShare_of_ge (by norm_num [shiftBound]) le_rfl

/-- **A leg is between its coupon and the middle of its face.** -/
theorem legOffset_mem_face (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {M : ℝ}
    (hM : ∀ i, |plan.faceOffset k i| ≤ M) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    plan.legOffset k j u ∈ Icc (min (-(3 / 50 * M)) (plan.faceOffset k j))
      (max (3 / 50 * M) (plan.faceOffset k j)) := by
  have := legOffset_mem_Icc (j := j) hc hs hM hu (v := 1) ⟨by norm_num, le_rfl⟩
  rwa [rayShare_shareAt_one, one_mul] at this

/-- **Short of a share** a leg is short of that part of the offset of its face. -/
theorem offset_lt_of_lt_share (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {M T c : ℝ}
    (hM : ∀ i, |plan.faceOffset k i| ≤ M) (hT : 3 / 50 * M < T)
    (hF : T = c * plan.faceOffset k j) (hc₁ : c < 199 / 200) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ∈ Icc (15 / 17 : ℝ) 1) (he : shareAt v = c) : plan.legOffset k j u < T := by
  have hle := (legOffset_mem_Icc (j := j) hc hs hM ⟨hu, huv.le⟩ hv).2
  rw [he, rayShare_of_le hc₁.le, ← hF, max_eq_right hT.le] at hle
  refine hle.lt_of_ne fun e => ?_
  obtain ⟨-, e'⟩ := (legOffset_eq_iff_share hc hs hM (lt_of_lt_of_le hT (le_abs_self T)) hF hc₁
    ⟨hu, huv.le.trans hv.2⟩).1 e
  exact (strictMono_shareAt huv).ne (e'.trans he.symm)

/-- **Beyond a share** a leg is beyond that part of the offset of its face. -/
theorem lt_offset_of_share_lt {T c : ℝ} (hT : 0 < T) (hF : T = c * plan.faceOffset k j)
    (hc₀ : 0 < c) {u v : ℝ} (hv : 4 / 5 ≤ v) (huv : v < u) (hu : u ≤ 1) (he : shareAt v = c) :
    T < plan.legOffset k j u := by
  have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨hv.trans huv.le, hu⟩
  have h := (strictMono_shareAt huv).trans_le (shareAt_le_rayShare (shareAt_pos_mem hu4).2)
  rw [he] at h
  have hF0 : 0 < plan.faceOffset k j := by
    rcases le_or_gt (plan.faceOffset k j) 0 with h' | h'
    · nlinarith
    · exact h'
  rw [legOffset_ray hu4, hF]
  exact mul_lt_mul_of_pos_right h hF0

variable {P : Finset (Fin 5)} (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {σ i : Bool}
  {ht : plan.IsTurning} {E : EndTurns}
  {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)
  (hseen : ∀ c, ∀ u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c,
    ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c.1) (leg c.2 u))).2.1 =
      (bands ht).shape.sidePlace (plan.cellSpace (missed P i c.1) (leg c.2 u)))

/-- The plane point of a branch at a parameter. -/
def tiltPlane (a : TiltIndex ho σ i) (u : ℝ) : ℝ × ℝ :=
  ((plan.cellSpace (missed P i (tiltLeg ho a).1) (leg (tiltLeg ho a).2 u)).1,
    (plan.cellSpace (missed P i (tiltLeg ho a).1) (leg (tiltLeg ho a).2 u)).2.1)

include hseen in
/-- **Rows from increasing pairings**: at the points of the branches at a height the pairings
with the direction increase. -/
theorem isRowOf_tilt_of_strictMono {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) {n : ℕ}
    (e : Fin n → TiltIndex ho σ i)
    (hcross : ∀ a, (tiltBranch ho hc hs hrun h (e a)).Crosses (columnLevel z))
    (hoff : ∀ b, b ∉ range e → columnLevel z ∉ Icc (tiltBranch ho hc hs hrun h b).bottom
      (tiltBranch ho hc hs hrun h b).top)
    (hmono : ∀ u : Fin n → ℝ, (∀ a, u a ∈ tiltTimes ho cut (e a) ∧
        plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 (u a) = z) →
      StrictMono fun a => (bands ht).along z (tiltPlane ho (e a) (u a))) :
    h.drawing.IsRowOf (columnLevel z) (tiltBranch ho hc hs hrun h ∘ e) := by
  refine isRowOf_tilt ho hc hs hrun h hseen hz e hcross hoff
    fun a a' haa u hu u' hu' hz₁ hz₂ => ?_
  have hex : ∀ b, ∃ v, v ∈ tiltTimes ho cut (e b) ∧
      plan.legZ (missed P i (tiltLeg ho (e b)).1) (tiltLeg ho (e b)).2 v = z := fun b => by
    obtain ⟨⟨s, hs', hz'⟩, -⟩ := hcross b
    obtain ⟨v, hv, -, hpt⟩ := exists_point_tiltBranch ho hc hs hrun h (e b) hs'
    simp only [Diagram.Branch.height] at hz'
    rw [hpt] at hz'
    exact ⟨v, hv, strictMono_columnLevel.injective hz'⟩
  choose v hv using hex
  have hne : a ≠ a' := haa.ne
  have key := hmono (update (update v a u) a' u') fun b => by
    rcases eq_or_ne b a' with rfl | hb
    · simpa using And.intro hu' hz₂
    rcases eq_or_ne b a with rfl | hb'
    · simpa [update_of_ne hb] using And.intro hu hz₁
    simpa [update_of_ne hb, update_of_ne hb'] using hv b
  have := key haa
  simp only [update_self, update_of_ne hne] at this
  rw [along_sub]
  simp only [tiltPlane] at this
  linarith

end DefectTQFT.MoveBall.PatternPlan

end
