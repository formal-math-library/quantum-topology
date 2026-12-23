/-
The order of the places of the strands and of the side legs in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayLines
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCorners
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideScreen

/-!
# The order across in the ray frame

The place across follows the ray of a triangle monotonically from the place of its strand, and
neighbours in a layer share the ends of their side legs.  So beyond two fifths of the way a side
leg has left the place of its own triangle and is short of the next one of its layer.

This file is a lemma library.

## Main results

* `FurtherProofs.Orbifold.layerTilted_sharedEnd`: neighbours share the end across.
* `FurtherProofs.Orbifold.eventually_rayOrder`: the order, with a small room.
-/

open Set Filter Topology RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- At an end of its side legs the ray coordinate is that of the straight point. -/
theorem layerTilted_sideEnd (x : RegionIndex g) (right : Bool) :
    layerTilted x (outward right / 2) =
      fanRay (g + 2) (layerFoot x (sideEnd (regionAbove x) right)) := by
  have hD : outward (regionAbove x) * (sideEnd (regionAbove x) right).1 = -(1 / 3) := by
    cases regionAbove x <;> norm_num [sideEnd, outward]
  rw [fanRay_layerFoot x (by rw [hD]; norm_num) (layerFoot_high x (by rw [hD]; norm_num)
    (by cases right <;> norm_num [sideEnd, outward])), hD]
  simp only [sideEnd]
  congr 1
  ring

/-- **Neighbours in a layer share the ends of their side legs across.** -/
theorem layerTilted_sharedEnd {x x' : RegionIndex g} {right : Bool} {l : Fin 3}
    (h : regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
      some (x', l)) :
    layerTilted x' (outward right / 2) = layerTilted x (outward right / 2) := by
  obtain ⟨habove, -, -, hbase, -⟩ := sideEdge_across h
  rw [layerTilted_sideEnd, layerTilted_sideEnd, habove]
  congr 1
  simp only [layerFoot, hbase]

/-- **The place across grows along the ray** towards the side of the ray. -/
theorem strictMonoOn_layerTilted (x : RegionIndex g) :
    StrictMonoOn (fun r => outward x.isLeft * fanHeight (g + 2) (layerTilted x r))
      (Icc (-1) 1) := by
  have hd : ∀ r ∈ Icc (-1 : ℝ) 1, ∃ d > 0,
      HasDerivAt (fun r => outward x.isLeft * fanHeight (g + 2) (layerTilted x r)) d r := by
    intro r hr
    obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_layerTilted x (abs_le.2 hr)
    refine ⟨_, ?_, ((((hd.sub_const _).const_mul _).const_mul _).add_const _).const_mul _⟩
    rw [show ∀ a b : ℝ, outward x.isLeft * (a * (b * d)) = a * b * (outward x.isLeft * d) from
      fun a b => by ring]
    exact mul_pos (mul_pos (by norm_num) (Coordinates.straightScale_pos _)) hpos
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨d, -, h⟩ := hd r hr
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, hpos, h⟩ := hd r (interior_subset hr)
    exact h.deriv ▸ hpos

/-- A side leg goes away from the place of its triangle towards its side. -/
theorem rayPlace_lt_side (x : RegionIndex g) (right : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    outward (right == x.isLeft) * fanHeight (g + 2) (layerTilted x (outward right * a)) <
      outward (right == x.isLeft) * fanHeight (g + 2) (layerTilted x (outward right * b)) := by
  have hm := strictMonoOn_layerTilted x
  cases right
  · have := hm (a := -b) (b := -a) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
    cases hl : x.isLeft <;> simp [hl, outward] at this ⊢ <;> linarith
  · have := hm (a := a) (b := b) ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ hab
    cases hl : x.isLeft <;> simp [hl, outward] at this ⊢ <;> linarith

/-- **Beyond two fifths a side leg is between its triangle and the next of the layer.** -/
theorem side_between (x : RegionIndex g) (right : Bool) {r : ℝ}
    (hr : r ∈ Icc (2 / 5 : ℝ) (1 / 2)) :
    0 < outward (right == x.isLeft) *
        (fanHeight (g + 2) (layerTilted x (outward right * r)) - rayPlace (.inl x)) ∧
      ((regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome →
        ∀ x', layerOf x' = layerOf x → x' ≠ x →
          0 < |fanHeight (g + 2) (layerTilted x (outward right * r)) - rayPlace (.inl x')| ∧
            (fanHeight (g + 2) (layerTilted x (outward right * r)) < rayPlace (.inl x') ↔
              rayPlace (.inl x) < rayPlace (.inl x'))) := by
  set out := (right == x.isLeft) with hout
  set u := fanHeight (g + 2) (layerTilted x (outward right * r))
  have h₀ : outward out * rayPlace (.inl x) < outward out * u := by
    have := rayPlace_lt_side x right le_rfl (show 0 < r by linarith [hr.1]) (by linarith [hr.2])
    rwa [mul_zero, ← rayPlace_eq_tilted] at this
  refine ⟨by linarith, fun hsome x'' hlayer hne => ?_⟩
  have hidx : (out == x.isLeft) = right := by
    rw [hout]
    cases right <;> cases x.isLeft <;> rfl
  have hrim : ¬ IsRim x out := by
    rw [IsRim, hidx]
    exact Option.isSome_iff_ne_none.1 hsome
  obtain ⟨x', l, hacross, -, -, -, hnear⟩ := exists_neighbour hrim
  rw [hidx] at hacross
  have h₁ : outward out * u < outward out * rayPlace (.inl x') := by
    have hopp : (right == x'.isLeft) = !out := by
      obtain ⟨-, -, hL, -⟩ := sideEdge_across hacross
      cases hl : x.isLeft <;> cases hl' : x'.isLeft <;> cases right <;>
        simp [hl, hl', outward, hout] at hL ⊢ <;> linarith
    have h := rayPlace_lt_side x' right le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have he := rayPlace_lt_side x right (a := r) (b := 1 / 2) (by linarith [hr.1])
    rw [mul_zero, ← rayPlace_eq_tilted, mul_one_div, layerTilted_sharedEnd hacross, hopp] at h
    rw [← hout, mul_one_div] at he
    have he' : outward out * u ≤
        outward out * fanHeight (g + 2) (layerTilted x (outward right / 2)) := by
      rcases hr.2.eq_or_lt with e | e
      · simp only [u, e, mul_one_div, le_refl]
      · exact (he e (by norm_num)).le
    cases hb : out <;> simp [hb, outward] at h he' ⊢ <;> linarith
  have hpne : rayPlace (.inl x'') ≠ rayPlace (.inl x) := fun e => by
    have := rayGap_sep (show (.inl x'' : RegionStrand g) ≠ .inl x by simpa using hne)
    rw [e, sub_self, abs_zero] at this
    linarith [rayGap_pos g]
  rw [abs_pos, sub_ne_zero]
  rcases hnear x'' hlayer with h | h
  · have h' : outward out * rayPlace (.inl x'') < outward out * u := by
      rw [mul_sub] at h
      linarith
    refine ⟨fun e => by rw [e] at h'; exact h'.false, ?_⟩
    cases hb : out <;> simp [hb, outward] at h h' h₀ ⊢
    · exact iff_of_true h' (h.lt_of_ne (Ne.symm hpne))
    · exact iff_of_false h'.le.not_gt h.not_gt
  · have h' : outward out * u < outward out * rayPlace (.inl x'') := by
      rw [mul_sub] at h
      linarith
    refine ⟨fun e => by rw [e] at h'; exact h'.false, ?_⟩
    cases hb : out <;> simp [hb, outward] at h h' h₀ ⊢
    · exact iff_of_false h'.le.not_gt (h'.trans h₀).le.not_gt
    · exact iff_of_true h' (h₀.trans h')

/-- **The order of the places with a small room**: side legs beyond two fifths keep off the
places in their layer by twice the room, a triangle at a rim is the outermost of its layer, and
near the middle of its rays a leg keeps within the room of its place. -/
theorem eventually_rayOrder (g : ℕ) : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    w < rayGap g ∧
    (∀ (x : RegionIndex g) (right : Bool), ∀ r ∈ Icc (2 / 5 : ℝ) (1 / 2),
      2 * w < outward (right == x.isLeft) *
          (fanHeight (g + 2) (layerTilted x (outward right * r)) - rayPlace (.inl x)) ∧
      ((regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome →
        ∀ x', layerOf x' = layerOf x → x' ≠ x →
          2 * w < |fanHeight (g + 2) (layerTilted x (outward right * r)) - rayPlace (.inl x')| ∧
            (fanHeight (g + 2) (layerTilted x (outward right * r)) < rayPlace (.inl x') ↔
              rayPlace (.inl x) < rayPlace (.inl x')))) ∧
    (∀ (x : RegionIndex g) (right : Bool),
      regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
        ∀ x' : RegionIndex g, layerOf x' = layerOf x →
          0 ≤ outward (right == x.isLeft) * (rayPlace (.inl x) - rayPlace (.inl x'))) ∧
    ∀ x : RegionIndex g, ∀ᶠ r in 𝓝 (0 : ℝ),
      |fanHeight (g + 2) (layerTilted x r) - rayPlace (.inl x)| < w := by
  have hat : ∀ (x : RegionIndex g) {r : ℝ}, |r| ≤ 1 →
      ContinuousAt (fun r => fanHeight (g + 2) (layerTilted x r)) r := fun x r hr => by
    obtain ⟨d, hd, -⟩ := exists_hasDerivAt_layerTilted x hr
    exact ((((hd.sub_const _).const_mul _).const_mul _).add_const _).continuousAt
  have hcont : ∀ (x : RegionIndex g) (right : Bool),
      ContinuousOn (fun r => fanHeight (g + 2) (layerTilted x (outward right * r)))
        (Icc (2 / 5 : ℝ) (1 / 2)) := fun x right r hr => by
    refine ((hat x ?_).comp_of_eq (f := fun r => outward right * r) (by fun_prop) rfl
      ).continuousWithinAt
    cases right <;> simp [outward, abs_of_pos (show 0 < r by linarith [hr.1])] <;> linarith [hr.2]
  have hsmall : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (2 / 5 : ℝ) (1 / 2)) →
      (∀ r ∈ Icc (2 / 5 : ℝ) (1 / 2), 0 < f r) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (2 / 5 : ℝ) (1 / 2), 2 * w < f r := fun hf hpos => by
    obtain ⟨e, he, hef⟩ := isCompact_Icc.exists_forall_le' hf hpos
    filter_upwards [Ioo_mem_nhdsGT (half_pos he)] with w hw r hr
    linarith [hef r hr, hw.2]
  have hown : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ a : RegionIndex g × Bool, ∀ r ∈ Icc (2 / 5 : ℝ) (1 / 2),
      2 * w < outward (a.2 == a.1.isLeft) *
        (fanHeight (g + 2) (layerTilted a.1 (outward a.2 * r)) - rayPlace (.inl a.1)) :=
    eventually_all.2 fun a => hsmall
      (continuousOn_const.mul ((hcont a.1 a.2).sub continuousOn_const))
      fun r hr => (side_between a.1 a.2 hr).1
  have hoth : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ a : {a : RegionIndex g × Bool × RegionIndex g //
      (regionAcross a.1
        (bif a.2.1 then leftIdx (regionAbove a.1) else rightIdx (regionAbove a.1))).isSome ∧
      layerOf a.2.2 = layerOf a.1 ∧ a.2.2 ≠ a.1}, ∀ r ∈ Icc (2 / 5 : ℝ) (1 / 2),
      2 * w < |fanHeight (g + 2) (layerTilted a.1.1 (outward a.1.2.1 * r)) -
        rayPlace (.inl a.1.2.2)| :=
    eventually_all.2 fun a => hsmall ((hcont _ _).sub continuousOn_const).abs
      fun r hr => ((side_between _ _ hr).2 a.2.1 _ a.2.2.1 a.2.2.2).1
  filter_upwards [hown, hoth, Ioo_mem_nhdsGT (rayGap_pos g)] with w h₁ h₂ hw
  refine ⟨hw.2, fun x right r hr => ⟨h₁ (x, right) r hr, fun hs x' hl hne => ?_⟩,
    fun x right hnone x' hl => ?_, fun x => ?_⟩
  · exact ⟨h₂ ⟨(x, right, x'), hs, hl, hne⟩ r hr, ((side_between x right hr).2 hs x' hl hne).2⟩
  · have hrim : IsRim x (right == x.isLeft) := by
      rw [IsRim, show ((right == x.isLeft) == x.isLeft) = right by
        cases right <;> cases x.isLeft <;> rfl]
      exact hnone
    have := rim_outermost hrim x' hl
    rw [mul_sub] at this ⊢
    linarith
  · have hc := (hat x (show |(0 : ℝ)| ≤ 1 by norm_num)).sub
      (continuousAt_const (y := rayPlace (.inl x)))
    refine hc.abs.eventually_lt continuousAt_const ?_
    simpa [← rayPlace_eq_tilted] using hw.1

end FurtherProofs.Orbifold

end
