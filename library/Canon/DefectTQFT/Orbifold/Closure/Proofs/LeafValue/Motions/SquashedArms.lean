/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.ArcPieces
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCorners

/-!
# The arms of a squashed triangle

The side leg of a triangle rises from the coupon towards its side, across once it has left the
room of the triangle: up to the end it shares with the neighbour, or at a rim up to the nearest
cut on the left and up to the place after all strands on the right.

## Main definitions

* `FurtherProofs.Orbifold.IsArm`: the part of a side leg in a run.

## Main results

* `FurtherProofs.Orbifold.exists_crossing`: a level that is only crossed upwards is crossed once.
* `FurtherProofs.Orbifold.exists_arm`: every side leg has its arm.
* `FurtherProofs.Orbifold.rim_left`, `rim_right`: the legs at the rims.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-! ### Levels that are crossed once -/

/-- A strict monotone function from a sign of the derivative. -/
theorem strictMonoOn_of_sign {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) (h : ∀ t ∈ Ioo a b, 0 < c * deriv f t) :
    StrictMonoOn (fun t => c * f t) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_const.mul fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [deriv_const_mul _ (hf t (Ioo_subset_Icc_self ht))]
  exact h t ht

/-- **A level that is only crossed upwards is crossed once.** -/
theorem exists_crossing {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) (ha : f a < v) (hb : v ≤ f b)
    (h : ∀ t ∈ Icc a b, f t = v → 0 < deriv f t) :
    ∃ θ ∈ Ioc a b, f θ = v ∧ (∀ t ∈ Ico a θ, f t < v) ∧ ∀ t ∈ Ioc θ b, v < f t := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  -- a point after a crossing is above the level
  have after : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s = v → s < t → v < f t := by
    intro s hs t ht e hst
    by_contra hn
    -- the first later time not above the level
    have hslope : ∀ᶠ x in 𝓝[>] s, v < f x := by
      have hd := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (lt_irrefl s)).1
        (hf s hs).hasDerivAt.hasDerivWithinAt
      filter_upwards [hd.eventually (eventually_gt_nhds (h s hs e)), self_mem_nhdsWithin]
        with x hx (hsx : s < x)
      rw [slope_def_field, e] at hx
      have := (div_pos_iff_of_pos_right (sub_pos.2 hsx)).1 hx
      linarith
    obtain ⟨x₁, hx₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hslope
    set x₀ := (s + min x₁ t) / 2 with hx₀
    have hsm : s < min x₁ t := lt_min hx₁ hst
    have hx₀s : s < x₀ := by simp only [hx₀]; linarith
    have hx₀t : x₀ < t := by simp only [hx₀]; linarith [min_le_right x₁ t]
    have hfx₀ : v < f x₀ := hsub ⟨hx₀s, by simp only [hx₀]; linarith [min_le_left x₁ t]⟩
    set S := Icc x₀ t ∩ f ⁻¹' Iic v
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc (hs.1.trans hx₀s.le) ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨c, hcS, hmin⟩ := hS.exists_isLeast ⟨t, ⟨hx₀t.le, le_rfl⟩, not_lt.1 hn⟩
    have hxc : x₀ < c := lt_of_le_of_ne hcS.1.1 fun e' => hcS.2.not_gt (e' ▸ hfx₀)
    have hcI : c ∈ Icc a b := ⟨(hs.1.trans hx₀s.le).trans hcS.1.1, hcS.1.2.trans ht.2⟩
    have hfc : f c = v := by
      refine le_antisymm hcS.2 (not_lt.1 fun hlt => ?_)
      obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' hxc.le
        (hc.mono (Icc_subset_Icc (hs.1.trans hx₀s.le) hcI.2)) ⟨hlt.le, hfx₀.le⟩
      have : c ≤ z := hmin ⟨⟨hz.1, hz.2.trans hcS.1.2⟩, hz'.le⟩
      exact hlt.ne (by rw [le_antisymm this hz.2, hz'])
    have hd := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio c) (lt_irrefl c)).1
      (hf c hcI).hasDerivAt.hasDerivWithinAt
    obtain ⟨x, hx, hxl, hxx⟩ := ((hd.eventually (eventually_gt_nhds (h c hcI hfc))).and
      ((eventually_mem_nhdsWithin (s := Iio c) (a := c)).and
        (Ioo_mem_nhdsLT hxc))).exists
    rw [slope_def_field, hfc] at hx
    have hxc' : x - c < 0 := sub_neg.2 hxl
    have : f x < v := by
      by_contra hh
      exact absurd hx (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) hxc'.le))
    have : c ≤ x := hmin ⟨⟨hxx.1.le, (hxx.2.le).trans hcS.1.2⟩, this.le⟩
    exact absurd hxl (not_lt.2 this)
  obtain ⟨θ, hθ, eθ⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb⟩
  have hne : a < θ := lt_of_le_of_ne hθ.1 fun e => ha.ne (by rw [e, eθ])
  refine ⟨θ, ⟨hne, hθ.2⟩, eθ, fun t ht => ?_, fun t ht =>
    after θ hθ t ⟨hθ.1.trans ht.1.le, ht.2⟩ eθ ht.1⟩
  by_contra hn
  obtain ⟨c, hc', ec⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hθ.2))) ⟨ha.le, not_lt.1 hn⟩
  exact (after c ⟨hc'.1, (hc'.2.trans ht.2.le).trans hθ.2⟩ θ hθ ec (hc'.2.trans_lt ht.2)).ne' eθ

/-! ### The arms -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- Near the place of a strand one is between the first and the last place. -/
theorem mem_range_of_near {s : RegionStrand g} {a : ℝ} (h : |a - rayPlace s| ≤ P.gap) :
    a ∈ Icc P.first P.last := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  exact ⟨by linarith [P.first_lt s], by linarith [P.lt_last s]⟩

/-- A side leg starts in the room of its triangle. -/
theorem start_mem (x : RegionIndex g) (c out : Bool) :
    (P.leg x c (outLeg x out) 0).2.1 ∈ Icc P.first P.last :=
  P.mem_range_of_near ((P.side_start x c out).2.le.trans P.room_lt.le)

/-- Before the cut of its layer nothing of a leg shows. -/
theorem cutTime_lt (i : Fin 2) : P.cutTime i < P.high i ∧ P.lev < P.cutTime i := by
  refine ⟨(P.times i).1.trans (P.times i).2.1, ?_⟩
  fin_cases i
  · exact P.lev_lt
  · exact P.lev_lt.trans (((P.times 0).1.trans (P.times 0).2.1).trans P.high_lt)

/-- The sheet time of a point between the middle and the described end is in the figure. -/
theorem window_of_sheet {c : Bool} {z : ℝ} (h₀ : 0 ≤ sheetTime c z) (h₁ : sheetTime c z ≤ P.fin) :
    z ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
  unfold sheetTime at h₀ h₁
  cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul]
    at h₀ h₁ <;> constructor <;> linarith

/-- **The part of a side leg in a run**: up to `te` it rises towards its side, moving across once
out of the room of its triangle, and it is not past its end across. -/
structure IsArm (x : RegionIndex g) (c out : Bool) (te : ℝ) : Prop where
  mem : te ∈ Ioc (0 : ℝ) 1
  rises : ∀ t ∈ Icc 0 te, 0 < outward out * outward c * (deriv (P.leg x c (outLeg x out)) t).2.2
  across : ∀ t ∈ Icc 0 te, |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)| < P.room ∨
    P.room ≤ outward out * ((P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)) ∧
      ((P.leg x c (outLeg x out) t).2.1 ∈ Icc P.first P.last →
        0 < outward out * (deriv (P.leg x c (outLeg x out)) t).2.1)
  time : ∀ t ∈ Icc 0 te, P.cutTime (layerOf x) ≤ sheetTime c (P.leg x c (outLeg x out) t).2.2 ∧
    sheetTime c (P.leg x c (outLeg x out) t).2.2 < P.high (layerOf x)
  stop_inner : ¬ IsRim x out → te = 1
  stop_left : IsRim x false → out = false →
    (P.leg x c (outLeg x out) te).2.1 < P.first ∧
      sheetTime c (P.leg x c (outLeg x out) te).2.2 = P.cutTime (layerOf x)
  stop_right : IsRim x true → out = true → (P.leg x c (outLeg x out) te).2.1 = P.last
  covers : ∀ t ∈ Icc (0 : ℝ) 1, (IsRim x out → if out then (P.leg x c (outLeg x out) t).2.1 ≤ P.last
    else P.cutTime (layerOf x) ≤ sheetTime c (P.leg x c (outLeg x out) t).2.2) → t ≤ te

/-- A side leg is smooth at the times in the window. -/
theorem leg_smooth {x : RegionIndex g} {c : Bool} {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (P.leg x c j t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) :
    ContDiffAt ℝ ∞ (P.leg x c j) t :=
  (P.leg_shows x c j t ⟨ht, h⟩).1

/-- A height with a nonzero derivative is differentiable. -/
theorem differentiableAt_of_ne {x : RegionIndex g} {c : Bool} {j : Fin 4} {t : ℝ}
    (h : (deriv (P.leg x c j) t).2.2 ≠ 0) : DifferentiableAt ℝ (P.leg x c j) t := by
  by_contra hn
  exact h (by rw [deriv_zero_of_not_differentiableAt hn]; rfl)

omit P in
/-- The derivative of a component of a path. -/
theorem hasDerivAt_components {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => (γ s).2.1) (deriv γ t).2.1 t ∧
      HasDerivAt (fun s => (γ s).2.2) (deriv γ t).2.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt)⟩

/-- **The leg at the left rim** falls to the cut beyond all strands, and on to the middle. -/
theorem rim_left {x : RegionIndex g} (c : Bool) (hx : IsRim x false) :
    ∃ te ∈ Ioo (0 : ℝ) 1,
      sheetTime c (P.leg x c (outLeg x false) te).2.2 = P.cutTime (layerOf x) ∧
      (∀ t ∈ Icc te 1, (P.leg x c (outLeg x false) t).2.1 < P.first ∧
        sheetTime c (P.leg x c (outLeg x false) t).2.2 ∈ Icc 0 (P.cutTime (layerOf x)) ∧
        (te < t → sheetTime c (P.leg x c (outLeg x false) t).2.2 < P.cutTime (layerOf x))) ∧
      (∀ t ∈ Icc 0 te, P.cutTime (layerOf x) ≤ sheetTime c (P.leg x c (outLeg x false) t).2.2 ∧
        sheetTime c (P.leg x c (outLeg x false) t).2.2 < P.high (layerOf x) ∧
        (t < te → P.cutTime (layerOf x) < sheetTime c (P.leg x c (outLeg x false) t).2.2)) ∧
      ∀ t ∈ Icc 0 te, |(P.leg x c (outLeg x false) t).2.1 - rayPlace (.inl x)| < P.room ∨
        P.room ≤ outward false * ((P.leg x c (outLeg x false) t).2.1 - rayPlace (.inl x)) ∧
          ((P.leg x c (outLeg x false) t).2.1 ∈ Icc P.first P.last →
            0 < outward false * (deriv (P.leg x c (outLeg x false)) t).2.1) := by
  obtain ⟨s₁, hs₁, hA, hB, hfall⟩ := P.rim_shape x c false hx
  simp only [Bool.false_eq_true, if_false] at hB hfall
  set L := P.leg x c (outLeg x false)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ L t := fun t ht =>
    P.differentiableAt_of_ne fun h0 => by
      have := hfall t ht
      rw [show (deriv L t).2.2 = 0 from h0] at this
      simp at this
  have hanti : StrictMonoOn (fun t => -outward c * (L t).2.2) (Icc 0 1) := by
    refine strictMonoOn_of_sign (fun t ht => (hasDerivAt_components (hd t ht)).2.differentiableAt)
      fun t ht => ?_
    rw [(hasDerivAt_components (hd t (Ioo_subset_Icc_self ht))).2.deriv]
    linarith [hfall t (Ioo_subset_Icc_self ht)]
  have hs : ∀ t, sheetTime c (L t).2.2 = -(-outward c * (L t).2.2) - outward c / 2 := fun t => by
    unfold sheetTime
    ring
  have h1 : sheetTime c (L 1).2.2 = 0 := by
    obtain ⟨e, e'⟩ := P.rim_meet x false hx
    have : (L 1).2.2 = 1 / 2 := by
      cases c
      · simp only [L]; rw [e, e']
      · exact e'
    simp [sheetTime, this]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h0 : sheetTime c (L 0).2.2 ∈ Ioo (P.low (layerOf x)) (P.high (layerOf x)) :=
    P.side_time x c false 0 h01.1 (P.start_mem x c false)
  have hpos : 0 < P.cutTime (layerOf x) := P.lev_pos.trans (P.cutTime_lt _).2
  have hcont : ContinuousOn (fun t => sheetTime c (L t).2.2) (Icc 0 1) := by
    unfold sheetTime
    have hh : ContinuousOn (fun t => (L t).2.2) (Icc 0 1) :=
      fun t ht => (hasDerivAt_components (hd t ht)).2.continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hh.sub continuousOn_const)
  obtain ⟨te, hte, ete⟩ := intermediate_value_Icc' zero_le_one hcont
    (show P.cutTime (layerOf x) ∈ Icc (sheetTime c (L 1).2.2) (sheetTime c (L 0).2.2) from
      ⟨h1.le.trans hpos.le, ((P.times _).1.trans h0.1).le⟩)
  have hte₀ : te ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hte.1.lt_of_ne ?_, hte.2.lt_of_ne ?_⟩
    · intro e; rw [← e] at ete; linarith [h0.1, (P.times (layerOf x)).1]
    · intro e; rw [e] at ete; linarith
  have mono : ∀ {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → t ≤ t' →
      sheetTime c (L t').2.2 ≤ sheetTime c (L t).2.2 := fun {t t'} ht ht' hle => by
    have := hanti.monotoneOn ht ht' hle
    simp only [hs] at this ⊢
    linarith
  have hfirst : ∀ t ∈ Icc te 1, (L t).2.1 < P.first := fun t ht => by
    by_contra hn
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hte.1.trans ht.1, ht.2⟩
    have hle : (L t).2.1 ≤ P.last := by
      rcases le_total t s₁ with h | h
      · rcases hA t ⟨htI.1, h⟩ with h' | ⟨h', -⟩
        · linarith [(abs_lt.1 h').2, P.lt_last (.inl x), P.room_lt]
        · simp only [outward, Bool.false_eq_true, if_false] at h'
          linarith [P.lt_last (.inl x), P.gap_pos, P.room_pos]
      · exact absurd (hB t ⟨h, ht.2⟩) hn
    have := (P.side_time x c false t htI ⟨not_lt.1 hn, hle⟩).1
    linarith [mono hte htI ht.1, (P.times (layerOf x)).1]
  refine ⟨te, hte₀, ete, fun t ht => ⟨hfirst t ht, ⟨?_, ?_⟩, fun hlt => ?_⟩,
    fun t ht => ⟨?_, ?_, fun hlt => ?_⟩, fun t ht => ?_⟩
  · exact h1.ge.trans (mono ⟨hte.1.trans ht.1, ht.2⟩ h01.2 ht.2)
  · exact ete ▸ mono hte ⟨hte.1.trans ht.1, ht.2⟩ ht.1
  · have := hanti hte ⟨hte.1.trans ht.1, ht.2⟩ hlt
    have e := hs t
    have e' := hs te
    simp only at this ete e e'
    linarith
  · exact ete ▸ mono ⟨ht.1, ht.2.trans hte.2⟩ hte ht.2
  · exact (mono h01.1 ⟨ht.1, ht.2.trans hte.2⟩ ht.1).trans_lt h0.2
  · have := hanti ⟨ht.1, ht.2.trans hte.2⟩ hte hlt
    have e := hs t
    have e' := hs te
    simp only at this ete e e'
    linarith
  · rcases le_total t s₁ with h | h
    · exact (hA t ⟨ht.1, h⟩).imp_right fun h' => ⟨h'.1, fun _ => h'.2⟩
    · have hlt := hB t ⟨h, ht.2.trans hte.2⟩
      refine .inr ⟨?_, fun hr => absurd hlt hr.1.not_gt⟩
      have := P.first_lt (.inl x)
      simp only [outward, Bool.false_eq_true, if_false]
      linarith [P.room_lt]


/-- **The leg at the right rim** rises to the last place, turns beyond it, comes down to the
height it had there while still moving across, and falls to the middle. -/
theorem rim_right {x : RegionIndex g} (c : Bool) (hx : IsRim x true) :
    ∃ tL t₀ tR : ℝ, 0 < tL ∧ tL < t₀ ∧ t₀ < tR ∧ tR < 1 ∧
      (P.leg x c (outLeg x true) tL).2.1 = P.last ∧
      (P.leg x c (outLeg x true) tR).2.2 = (P.leg x c (outLeg x true) tL).2.2 ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward c * (deriv (P.leg x c (outLeg x true)) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward c * (deriv (P.leg x c (outLeg x true)) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (P.leg x c (outLeg x true) t).2.2) t₀ ≠ 0 ∧
      (∀ t ∈ Icc 0 tR, |(P.leg x c (outLeg x true) t).2.1 - rayPlace (.inl x)| < P.room ∨
        P.room ≤ outward true * ((P.leg x c (outLeg x true) t).2.1 - rayPlace (.inl x)) ∧
          0 < outward true * (deriv (P.leg x c (outLeg x true)) t).2.1) ∧
      (∀ t ∈ Ico 0 tL, (P.leg x c (outLeg x true) t).2.1 < P.last) ∧
      (∀ t ∈ Ioc tL 1, P.last < (P.leg x c (outLeg x true) t).2.1) ∧
      (∀ t ∈ Icc 0 tR, P.cutTime (layerOf x) < sheetTime c (P.leg x c (outLeg x true) t).2.2 ∧
        sheetTime c (P.leg x c (outLeg x true) t).2.2 < P.high (layerOf x)) ∧
      ∀ t ∈ Icc tR 1, sheetTime c (P.leg x c (outLeg x true) t).2.2 ∈
        Icc 0 (sheetTime c (P.leg x c (outLeg x true) tR).2.2) := by
  obtain ⟨s₁, hs₁, hA, hB, t₀, ht₀, hlast, hhigh, hup, hdown, hturn, hclause⟩ :=
    P.rim_shape x c true hx
  simp only [if_true] at hB
  set L := P.leg x c (outLeg x true)
  set i := layerOf x
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc : ContinuousOn L (Icc 0 1) := P.leg_continuous x c _
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → (deriv L t).2.2 ≠ 0 := fun t ht hne h0 => by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [h0] using hup t ⟨ht.1, h⟩
    · simpa [h0] using hdown t ⟨h, ht.2⟩
  set F : ℝ → ℝ := fun t => sheetTime c (L t).2.2 with hF
  have hFc : ContinuousOn F (Icc 0 1) := by
    simp only [hF, sheetTime]
    exact continuousOn_const.mul (hc.snd.snd.sub continuousOn_const)
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → deriv F t = outward c * (deriv L t).2.2 :=
    fun t ht hne' => by
      have := (hasDerivAt_components (P.differentiableAt_of_ne (hne t ht hne'))).2
      exact ((this.sub_const (1 / 2 : ℝ)).const_mul (outward c)).deriv
  have hmono : StrictMonoOn F (Icc 0 t₀) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hFc.mono (Icc_subset_Icc le_rfl (ht₀.2.trans hs₁.2).le)) fun t ht => by
      rw [interior_Icc] at ht
      rw [hFd t ⟨ht.1.le, (ht.2.trans (ht₀.2.trans hs₁.2)).le⟩ ht.2.ne]
      exact hup t ⟨ht.1.le, ht.2⟩
  have hanti : StrictAntiOn F (Icc t₀ 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (hFc.mono (Icc_subset_Icc ht₀.1.le le_rfl)) fun t ht => by
      rw [interior_Icc] at ht
      rw [hFd t ⟨ht₀.1.le.trans ht.1.le, ht.2.le⟩ ht.1.ne']
      exact hdown t ⟨ht.1, ht.2.le⟩
  -- the crossing of the last place
  have hbase := P.start_mem x c true
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, (ht₀.2.trans hs₁.2).le⟩
  have hmax : ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ F t₀ := fun t ht => by
    rcases le_total t t₀ with h | h
    · exact hmono.monotoneOn ⟨ht.1, h⟩ ⟨ht₀.1.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, ht₀I.2⟩ ⟨h, ht.2⟩ h
  have hsm : ∀ t ∈ Icc (0 : ℝ) s₁, (L t).2.1 = P.last →
      0 < (deriv L t).2.1 := fun t ht e => by
    rcases hA t ht with h | ⟨-, h⟩
    · rw [e] at h
      linarith [(abs_lt.1 h).2, P.lt_last (.inl x), P.room_lt]
    · simpa [outward] using h
  have hF1 : F 1 = 0 := by
    obtain ⟨e, e'⟩ := P.rim_meet x true hx
    have : (L 1).2.2 = 1 / 2 := by
      cases c
      · simp only [L]; rw [e, e']
      · exact e'
    simp [hF, sheetTime, this]
  have hF0 : P.low i < F 0 := (P.side_time x c true 0 h01.1 hbase).1
  have hwin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F t ∧ F t < P.high i := fun t ht => by
    refine ⟨?_, (hmax t ht).trans_lt hhigh⟩
    rcases le_total t t₀ with h | h
    · linarith [hmono.monotoneOn ⟨le_rfl, ht₀.1.le⟩ ⟨ht.1, h⟩ ht.1, (P.times i).1,
        (P.cutTime_lt i).2, P.lev_pos]
    · exact hF1.ge.trans (hanti.antitoneOn ⟨h, ht.2⟩ ⟨ht₀I.2, le_rfl⟩ ht.2)
  have hsmooth : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ L t := fun t ht =>
    (P.leg_smooth ht (P.window_of_sheet (hwin t ht).1
      ((hwin t ht).2.trans (P.times i).2.2).le)).differentiableAt (by simp)
  have hlt : (L 0).2.1 < P.last := by
    linarith [(abs_lt.1 (P.side_start x c true).2).2, P.lt_last (.inl x), P.room_lt]
  obtain ⟨tL, htL, eL, hbelow, habove⟩ := exists_crossing (f := fun t => (L t).2.1) (v := P.last)
    hs₁.1.le (fun t ht => (hasDerivAt_components
      (hsmooth t ⟨ht.1, ht.2.trans hs₁.2.le⟩)).1.differentiableAt) hlt
    (hB s₁ ⟨le_rfl, hs₁.2.le⟩).le fun t ht e => by
      rw [(hasDerivAt_components (hsmooth t ⟨ht.1, ht.2.trans hs₁.2.le⟩)).1.deriv]
      exact hsm t ht e
  have htL₀ : tL < t₀ := by
    refine not_le.1 fun h => ?_
    rcases h.eq_or_lt with h | h
    · exact hlast.ne' (h ▸ eL)
    · exact hlast.not_gt (hbelow t₀ ⟨ht₀.1.le, h⟩)
  have hbeyond : ∀ t ∈ Ioc tL 1, P.last < (L t).2.1 := fun t ht => by
    rcases le_total s₁ t with h | h
    · exact hB t ⟨h, ht.2⟩
    · exact habove t ⟨ht.1, h⟩
  have hFL : F 0 < F tL ∧ F tL < F t₀ :=
    ⟨hmono ⟨le_rfl, ht₀.1.le⟩ ⟨htL.1.le, htL₀.le⟩ htL.1,
      hmono ⟨htL.1.le, htL₀.le⟩ ⟨ht₀.1.le, le_rfl⟩ htL₀⟩
  have hFs : F s₁ < F tL := hclause tL ⟨htL.1.le, htL₀.le⟩ eL
  obtain ⟨tR, htR, eR⟩ := intermediate_value_Icc' ht₀.2.le
    (hFc.mono (Icc_subset_Icc ht₀.1.le hs₁.2.le)) ⟨hFs.le, hFL.2.le⟩
  have htR' : t₀ < tR ∧ tR < s₁ :=
    ⟨htR.1.lt_of_ne fun e => hFL.2.ne (by rw [e, eR]),
      htR.2.lt_of_ne fun e => hFs.ne (by rw [← e, eR])⟩
  have hlow : ∀ t ∈ Icc 0 tR, P.low i < F t := fun t ht => by
    rcases le_total t t₀ with h | h
    · exact hF0.trans_le (hmono.monotoneOn ⟨le_rfl, ht₀.1.le⟩ ⟨ht.1, h⟩ ht.1)
    · have := hanti.antitoneOn ⟨h, ht.2.trans (htR'.2.trans hs₁.2).le⟩
        ⟨htR'.1.le, (htR'.2.trans hs₁.2).le⟩ ht.2
      linarith [hFL.1]
  refine ⟨tL, t₀, tR, htL.1, htL₀, htR'.1, htR'.2.trans hs₁.2, eL, ?_, hup, hdown, hturn,
    fun t ht => hA t ⟨ht.1, ht.2.trans htR'.2.le⟩, hbelow, hbeyond, fun t ht => ⟨?_, ?_⟩,
    fun t ht => ⟨?_, ?_⟩⟩
  · simp only [hF, sheetTime] at eR
    exact sub_left_injective (mul_left_cancel₀ (by cases c <;> simp [outward]) eR)
  · exact (P.times i).1.trans (hlow t ht)
  · exact (hwin t ⟨ht.1, ht.2.trans (htR'.2.trans hs₁.2).le⟩).2
  · exact (hwin t ⟨(ht₀.1.trans htR'.1).le.trans ht.1, ht.2⟩).1
  · exact hanti.antitoneOn ⟨htR'.1.le, (htR'.2.trans hs₁.2).le⟩ ⟨htR'.1.le.trans ht.1, ht.2⟩ ht.1

/-- **Every side leg has its arm.** -/
theorem exists_arm (x : RegionIndex g) (c out : Bool) : ∃ te, P.IsArm x c out te := by
  by_cases hr : IsRim x out
  · cases out
    · obtain ⟨te, hte, e, hafter, hbefore, hA⟩ := P.rim_left c hr
      obtain ⟨_, -, -, -, hfall⟩ := P.rim_shape x c false hr
      refine ⟨te, ⟨hte.1, hte.2.le⟩, fun t ht => ?_, hA,
        fun t ht => ⟨(hbefore t ht).1, (hbefore t ht).2.1⟩, fun h => absurd hr h,
        fun _ _ => ⟨(hafter te ⟨le_rfl, hte.2.le⟩).1, e⟩, fun _ h => absurd h Bool.false_ne_true,
        fun t ht hcond => ?_⟩
      · simp only [Bool.false_eq_true, if_false] at hfall
        have := hfall t ⟨ht.1, ht.2.trans hte.2.le⟩
        simp only [outward, Bool.false_eq_true, if_false] at this ⊢
        linarith
      · by_contra hn
        have hge : P.cutTime (layerOf x) ≤ sheetTime c (P.leg x c (outLeg x false) t).2.2 := by
          simpa using hcond hr
        exact ((hafter t ⟨(not_le.1 hn).le, ht.2⟩).2.2 (not_le.1 hn)).not_ge hge
    · obtain ⟨tL, t₀, tR, h₁, h₂, h₃, h₄, eL, -, hup, -, -, hA, -, hbeyond, htime, -⟩ :=
        P.rim_right c hr
      have hsub : ∀ t ∈ Icc 0 tL, t ∈ Icc 0 tR := fun t ht =>
        ⟨ht.1, ht.2.trans (h₂.trans h₃).le⟩
      refine ⟨tL, ⟨h₁, ((h₂.trans h₃).trans h₄).le⟩, fun t ht => ?_,
        fun t ht => (hA t (hsub t ht)).imp_right fun h => ⟨h.1, fun _ => h.2⟩,
        fun t ht => ⟨(htime t (hsub t ht)).1.le, (htime t (hsub t ht)).2⟩, fun h => absurd hr h,
        fun _ h => absurd h (Bool.false_ne_true).symm, fun _ _ => eL, fun t ht hcond => ?_⟩
      · simpa [outward] using hup t ⟨ht.1, ht.2.trans_lt h₂⟩
      · by_contra hn
        exact (hbeyond t ⟨not_le.1 hn, ht.2⟩).not_ge (by simpa using hcond hr)
  · obtain ⟨x', l, hx', -⟩ := exists_neighbour hr
    obtain ⟨-, hj₁, hj₂⟩ := P.side_join x c out x' l hx'
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    set L := P.leg x c (outLeg x out)
    have hj : (L 1).2.1 ∈ Icc P.first P.last := by
      have := P.first_lt (.inl x); have := P.first_lt (.inl x')
      have := P.lt_last (.inl x); have := P.lt_last (.inl x')
      have := P.room_pos; have := P.gap_pos
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hj₁ hj₂ <;>
        constructor <;> linarith
    -- inside the range across the times are those of the layer
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ L t := fun t ht =>
      P.differentiableAt_of_ne fun h0 => by
        have := (P.side_climbs x c out hr t ht).2
        rw [h0] at this
        simp at this
    have hrange : ∀ t ∈ Icc (0 : ℝ) 1, (L t).2.1 ∈ Icc P.first P.last := by
      intro t ht
      rcases (P.side_climbs x c out hr t ht).1 with h | ⟨h, -⟩
      · exact P.mem_range_of_near (h.le.trans P.room_lt.le)
      -- out of the room it is not beyond the end
      have hle : outward out * (L t).2.1 ≤ outward out * (L 1).2.1 := by
        obtain ⟨θ, hθ, -, hb, hab⟩ := exists_crossing (f := fun t => outward out * (L t).2.1)
          (a := 0) (b := 1) (v := outward out * (L 1).2.1) zero_le_one
          (fun t ht => (hasDerivAt_components (hd t ht)).1.differentiableAt.const_mul _)
          (by
            have := (abs_lt.1 (P.side_start x c out).2)
            cases out <;> simp [outward] at hj₁ ⊢ <;> linarith)
          le_rfl fun t ht e => by
            rw [deriv_const_mul _ (hasDerivAt_components (hd t ht)).1.differentiableAt,
              (hasDerivAt_components (hd t ht)).1.deriv]
            rcases (P.side_climbs x c out hr t ht).1 with h | ⟨-, h⟩
            · have := abs_lt.1 h
              cases out <;> simp [outward] at hj₁ e <;> linarith
            · exact h
        have e1 : θ = 1 := by
          refine le_antisymm hθ.2 (not_lt.1 fun e1 => ?_)
          exact (hab 1 ⟨e1, le_rfl⟩).false
        rcases ht.2.eq_or_lt with h' | h'
        · rw [h']
        · exact (hb t ⟨ht.1, e1 ▸ h'⟩).le
      have := P.first_lt (.inl x); have := P.lt_last (.inl x)
      have := P.room_pos; have := P.gap_pos; have := hj.1; have := hj.2
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h hle <;>
        constructor <;> linarith
    refine ⟨1, ⟨one_pos, le_rfl⟩, fun t ht => (P.side_climbs x c out hr t ht).2,
      fun t ht => (P.side_climbs x c out hr t ht).1.imp_right fun h => ⟨h.1, fun _ => h.2⟩,
      fun t ht => ?_, fun _ => rfl, fun h e => absurd (e ▸ h) hr, fun h e => absurd (e ▸ h) hr,
      fun t ht _ => ht.2⟩
    obtain ⟨h₁, h₂⟩ := P.side_time x c out t ht (hrange t ht)
    exact ⟨((P.times _).1.trans h₁).le, h₂⟩

end SquashedPicture

end FurtherProofs.Orbifold

end
