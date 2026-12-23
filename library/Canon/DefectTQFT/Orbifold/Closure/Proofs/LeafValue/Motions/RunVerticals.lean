/-
The legs at the strand of their crossing after the squash.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunCrossing

/-!
# The legs at their strands

After the squash the two legs at the strand of a triangle go straight away from the coupon or turn
once under the bound of the turns, as the corner says.  At each height the corners keep their
order.  A point that has left the depth of its layer is at the crossing, between the sides.

## Main results

* `FurtherProofs.Orbifold.RunSetting.vertical_straight`: an unbent leg at the strand.
* `FurtherProofs.Orbifold.RunSetting.vertical_bent`: a bent one.
* `FurtherProofs.Orbifold.RunSetting.leg_left`: left corners are left of right ones.
* `FurtherProofs.Orbifold.RunSetting.stem_inner`: the stem is nearest to the middle.
* `FurtherProofs.Orbifold.RunSetting.leg_depth`: the depths.
* `FurtherProofs.Orbifold.RunSetting.box_mem`: the rectangle of a coupon and its attachments.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- The upper corner of a leg at the strand on the screen, by whether it is bent. -/
theorem outward_twistCorner_bent {g : ℕ} (x : RegionIndex g) :
    (outward (twistCorner x.isLeft (oldLeg x)).1 =
      if isBent (regionAbove x) x.isLeft (oldLeg x) then -1 else 1) ∧
    outward (twistCorner x.isLeft (freshLeg x)).1 =
      if isBent (regionAbove x) x.isLeft (freshLeg x) then 1 else -1 := by
  rw [(outward_twistCorner x).2.1, (outward_twistCorner x).2.2, isBent_old, isBent_fresh]
  cases regionAbove x <;> cases x.isLeft <;> simp

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon}

namespace StraightenedPicture

/-- Up to the tip the place from the strand is that on the moved screen. -/
theorem across_eq (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    P.across x c j t - rayPlace (.inl x) = crossingAcross x P.G (P.twist x) j t := by
  have e := (P.leg_across x c j t ht).self_of_nhds
  simp only at e
  rw [across, e, add_sub_cancel_left]

/-- A leg at the strand is within the comparisons all the way up to the tip. -/
theorem strand_screen (x : RegionIndex g) (c : Bool) {j : Fin 4}
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    |crossingAcross x P.G (P.twist x) j t| ≤ 2 * P.room := by
  have := P.strand_place x c j hj t ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  rw [← across_eq x c j ht, across]
  linarith [P.room_pos]

/-- The time of a sheet falls with the level. -/
theorem level_anti (c : Bool) : StrictAntiOn (P.level c) (Icc (-(1 / 4)) (1 / 12)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s hs => (P.level_smooth c s hs).continuousAt.continuousWithinAt)
    fun s hs => P.level_deriv c s (interior_subset hs)

/-- Where the levels are compared the velocity of the time is a negative multiple of theirs. -/
theorem exists_deriv_sheet (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) (hU : |crossingAcross x P.G (P.twist x) j t| ≤ 2 * P.room) :
    ∃ D : ℝ, D < 0 ∧ deriv (P.sheet x c j) t =
      D * deriv (crossingLevel x P.G (P.twist x) P.K j) t := by
  obtain ⟨hS, hev⟩ := P.leg_level x c j t ht hU
  refine ⟨_, P.level_deriv c _ hS, ?_⟩
  have hd : DifferentiableAt ℝ (crossingLevel x P.G (P.twist x) P.K j) t :=
    (hasDerivAt_crossingLevel (((P.shape x).contDiffAt j t
      ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩).differentiableAt (by simp)).hasDerivAt).2.differentiableAt
  exact hev.deriv_eq.trans
    (((P.level_smooth c _ hS).differentiableAt (by simp)).hasDerivAt.comp t hd.hasDerivAt).deriv

/-- A turn is before the tip. -/
theorem turn_lt_tip {x : RegionIndex g} {j : Fin 4} (hj : j = oldLeg x ∨ j = freshLeg x) {t₀ : ℝ}
    (hsmall : ∀ t ∈ Icc 0 t₀, |crossingLevel x P.G (P.twist x) P.K j t| < P.m) :
    t₀ < P.tip := by
  refine not_le.1 fun h => ?_
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hsmall P.tip ⟨by linarith [P.tip_mem.1], h⟩)
  obtain ⟨h₃, h₄⟩ := P.strand_tip x
  rcases hj with rfl | rfl <;> linarith [P.m_le]

end StraightenedPicture

namespace RunSetting

variable {S : RunSetting P}

/-- The height from the height counted from the strand. -/
theorem height_eq_scaled (x : RegionIndex g) (c : Bool) (j : Fin 4) (t : ℝ) :
    S.height x c j t = S.centreLevel x - S.ε * (P.q - P.p) * S.scaled x c j t := by
  rw [scaled, mul_div_cancel₀ _ S.unit_pos.ne', sub_sub_cancel]

/-- **Where the level is small the height counted from the strand is the level.** -/
theorem scaled_small (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hu : |P.across x c j t - rayPlace (.inl x)| ≤ 3 / 2 * P.room)
    (hl : |crossingLevel x P.G (P.twist x) P.K j t| ≤ 1 / 24) :
    S.scaled x c j t = crossingLevel x P.G (P.twist x) P.K j t := by
  rw [S.scaled_eq x c j ht hu, (S.readLevel_mono x c).2 _ (abs_le.1 hl)]

/-- The sign of a leg at the strand in height, up to the tip. -/
theorem exists_deriv_strand (x : RegionIndex g) (c : Bool) {j : Fin 4}
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    ∃ D : ℝ, D < 0 ∧ deriv (S.height x c j) t =
      D * deriv (crossingLevel x P.G (P.twist x) P.K j) t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  obtain ⟨D, hD, e⟩ := S.deriv_height_flat x c j ht' (by
    have := P.strand_place x c j hj t ht'
    simp only [StraightenedPicture.across]
    linarith [P.room_pos])
  obtain ⟨D', hD', e'⟩ :=
    StraightenedPicture.exists_deriv_sheet x c j ht (StraightenedPicture.strand_screen x c hj ht)
  exact ⟨D * D', mul_neg_of_pos_of_neg hD hD', by rw [e, e', mul_assoc]⟩

/-- Beyond the tip the old leg falls and the fresh one rises. -/
theorem strand_beyond (x : RegionIndex g) (c : Bool) {t : ℝ} (ht : t ∈ Icc P.tip 1) :
    deriv (S.height x c (oldLeg x)) t < 0 ∧ 0 < deriv (S.height x c (freshLeg x)) t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [P.tip_mem.1, ht.1], ht.2⟩
  have key : ∀ j, j = oldLeg x ∨ j = freshLeg x →
      ∃ D : ℝ, 0 < D ∧ deriv (S.height x c j) t = D * deriv (P.sheet x c j) t :=
    fun j hj => S.deriv_height_flat x c j ht' (by
      have := P.strand_place x c j hj t ht'
      simp only [StraightenedPicture.across]
      linarith [P.room_pos])
  obtain ⟨D, hD, e⟩ := key _ (.inl rfl)
  obtain ⟨D', hD', e'⟩ := key _ (.inr rfl)
  rw [e, e']
  exact ⟨mul_neg_of_pos_of_neg hD (P.old_falls x c t ht), mul_pos hD' (P.fresh_rises x c t ht)⟩

/-- The sign beyond the tip, by the corner. -/
theorem strand_beyond_corner (x : RegionIndex g) (c : Bool) {j : Fin 4}
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc P.tip 1) :
    (isBent (regionAbove x) x.isLeft j = false →
      outward (twistCorner x.isLeft j).1 * deriv (S.height x c j) t < 0) ∧
    (isBent (regionAbove x) x.isLeft j = true →
      0 < outward (twistCorner x.isLeft j).1 * deriv (S.height x c j) t) := by
  obtain ⟨h₁, h₂⟩ := strand_beyond (S := S) x c ht
  obtain ⟨e₁, e₂⟩ := outward_twistCorner_bent x
  rcases hj with rfl | rfl <;> constructor <;> intro hb
  · rw [e₁, hb, if_neg Bool.false_ne_true]; linarith
  · rw [e₁, hb, if_pos rfl]; linarith
  · rw [e₂, hb, if_neg Bool.false_ne_true]; linarith
  · rw [e₂, hb, if_pos rfl]; linarith

/-- A point with its place between the first and the last is compared. -/
theorem isCompared (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : (S.leg x c j t).2.1 ∈ Icc S.first S.last) : IsCompared x (S.window x c) j t := by
  refine ⟨ht, ?_⟩
  rintro out rfl
  exact ⟨ht, by rwa [← S.leg_place x c _ ht]⟩

/-- **A point under the bound of the turns is between the sides of the run.** -/
theorem between_sides (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (hZ : |S.scaled x c j t| < P.m) (out : Bool) {t' : ℝ} (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hu : (S.leg x c (outLeg x out) t').2.1 ∈ Icc S.first S.last)
    (hroom : P.room ≤ |(S.leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)|) :
    0 < outward out * outward c *
      ((S.leg x c (outLeg x out) t').2.2 - (S.leg x c j t).2.2) := by
  rw [S.leg_place x c _ ht'] at hroom
  have hfar := ((isCrossingRun hS x c).side (P.shape x) P.room_pos
    ((isCompared x c _ ht' hu).2 out rfl)).2 hroom
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hZ
  rw [← half_add_sheetTime c (S.leg x c (outLeg x out) t').2.2,
    ← half_add_sheetTime c (S.leg x c j t).2.2]
  simp only [← height.eq_def, height_eq_scaled]
  have hu := S.unit_pos
  have hc : outward c * outward c = 1 := by cases c <;> simp [outward]
  have key : 0 < outward out * (S.scaled x c j t - S.scaled x c (outLeg x out) t') := by
    cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hfar ⊢ <;> linarith
  nlinarith [mul_pos hu key]

/-- **An unbent leg at the strand goes straight up or down.** -/
theorem vertical_straight (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hj : j = oldLeg x ∨ j = freshLeg x) (hb : cornerBent T sl c x (legCorner x c j) = false) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward (legCorner x c j).1 * (deriv (S.leg x c j) t).2.2 := by
  intro t ht
  obtain ⟨hk, hcb⟩ := corner_screen T sl x c j
  rw [hcb] at hb
  rw [(S.exists_deriv_height x c j ht).2.1, ← mul_assoc, hk]
  rcases le_or_gt t P.tip with htt | htt
  · obtain ⟨D, hD, e⟩ := exists_deriv_strand (S := S) x c hj ⟨ht.1, htt⟩
    have h := ((P.shape x).straight j hb t ht
      (StraightenedPicture.strand_screen x c hj ⟨ht.1, htt⟩)).2
    rw [e]
    linarith [mul_neg_of_neg_of_pos hD h]
  · linarith [(strand_beyond_corner (S := S) x c hj ⟨htt.le, ht.2⟩).1 hb]

/-- The bound of the coupon is within the levels that are kept. -/
theorem lam_le (S : RunSetting P) (x : RegionIndex g) : P.lam x / 20 ≤ 1 / 24 := by
  linarith [(S.coupon_fits x).2.1, S.ρ_turn, S.ρ_pos, P.m_le]

/-- **A bent leg at the strand turns once, at the crossing.** -/
theorem vertical_bent (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hj : j = oldLeg x ∨ j = freshLeg x) (hb : cornerBent T sl c x (legCorner x c j) = true) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      (∀ t ∈ Ico 0 t₀, 0 < outward (legCorner x c j).1 * (deriv (S.leg x c j) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward (legCorner x c j).1 * (deriv (S.leg x c j) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (S.leg x c j t).2.2) t₀ ≠ 0 ∧
      (∀ t ∈ Icc 0 t₀, ∀ out, ∀ t' ∈ Icc (0 : ℝ) 1,
        (S.leg x c (outLeg x out) t').2.1 ∈ Icc S.first S.last →
        P.room ≤ |(S.leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)| →
          0 < outward out * outward c *
            ((S.leg x c (outLeg x out) t').2.2 - (S.leg x c j t).2.2)) ∧
      ∀ j', (legCorner x c j').2 = (legCorner x c j).2 → ∀ t ∈ Ioc t₀ 1,
        ∀ t' ∈ Icc 0 (if j' = j then t₀ else 1), (S.leg x c j' t').2.1 ∈ Icc S.first S.last →
          (S.leg x c j' t').2.2 = (S.leg x c j t).2.2 →
            outward (legCorner x c j).2 * (S.leg x c j' t').2.1 <
              outward (legCorner x c j).2 * (S.leg x c j t).2.1 := by
  obtain ⟨hk, hcb⟩ := corner_screen T sl x c j
  rw [hcb] at hb
  obtain ⟨t₀, ht₀, hup, hdown, h2, hsm, hclear, hfar⟩ := (P.shape x).bent j hb
  have htip := StraightenedPicture.turn_lt_tip hj hsm
  obtain ⟨hbef, -, haft⟩ := (isCrossingRun hS x c).bent (P.shape x) P.room_pos P.m_pos.le P.m_le
    (S.lam_le x) hb ⟨ht₀.1.le, htip.le⟩ hsm hclear hfar
  have h01 : ∀ t ∈ Icc 0 t₀, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans ht₀.2.le⟩
  refine ⟨t₀, ht₀, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht out t' ht' hu hr => between_sides hS x c j (hbef t ht).2 out ht' hu hr,
    fun j' hj' t ht t' ht' hu e => ?_⟩
  · have ht' := h01 t (Ico_subset_Icc_self ht)
    obtain ⟨D, hD, e⟩ := exists_deriv_strand (S := S) x c hj ⟨ht.1, (ht.2.trans htip).le⟩
    rw [(S.exists_deriv_height x c j ht').2.1, ← mul_assoc, hk, e]
    linarith [mul_neg_of_neg_of_pos hD (hup t ht)]
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
    rw [(S.exists_deriv_height x c j ht').2.1, ← mul_assoc, hk]
    rcases le_or_gt t P.tip with htt | htt
    · obtain ⟨D, hD, e⟩ := exists_deriv_strand (S := S) x c hj ⟨ht'.1, htt⟩
      rw [e]
      linarith [mul_pos_of_neg_of_neg hD (hdown t ht)]
    · linarith [(strand_beyond_corner (S := S) x c hj ⟨htt.le, ht.2⟩).2 hb]
  · -- about the turn the time is affine in the level
    have hlt := (hsm t₀ ⟨ht₀.1.le, le_rfl⟩).trans_le P.m_le
    have hcont : ContinuousAt (crossingLevel x P.G (P.twist x) P.K j) t₀ :=
      (hasDerivAt_crossingLevel (((P.shape x).contDiffAt j t₀
        (Ioo_subset_Icc_self ht₀)).differentiableAt (by simp)).hasDerivAt).2.continuousAt
    have hev : (fun t => (S.leg x c j t).2.2) =ᶠ[𝓝 t₀] fun t =>
        (1 / 2 + outward c * S.centreLevel x) - outward c * (S.ε * (P.q - P.p)) *
          crossingLevel x P.G (P.twist x) P.K j t := by
      filter_upwards [Ioo_mem_nhds ht₀.1 htip, hcont.abs.eventually (eventually_lt_nhds hlt)]
        with t ht hl
      rw [← half_add_sheetTime c (S.leg x c j t).2.2, ← height.eq_def, height_eq_scaled,
        scaled_small x c j (Ioo_subset_Icc_self ht) (by
          have := P.strand_place x c j hj t ⟨ht.1.le, ht.2.le.trans P.tip_mem.2.le⟩
          simp only [StraightenedPicture.across]
          linarith [P.room_pos]) hl.le]
      ring
    rw [hev.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hd : ∀ a k : ℝ, ∀ f : ℝ → ℝ, deriv (fun t => a - k * f t) = fun t => -(k * deriv f t) :=
      fun a k f => funext fun t => by rw [deriv_const_sub, deriv_const_mul_field]
    rw [hd, deriv.fun_neg, deriv_const_mul_field]
    simp only [ne_eq, neg_eq_zero, mul_eq_zero, not_or]
    exact ⟨⟨by cases c <;> simp [outward], S.ε_pos.ne', (sub_pos.2 P.p_lt).ne'⟩, h2⟩
  · have ht'01 : t' ∈ Icc (0 : ℝ) 1 := by
      refine ⟨ht'.1, ?_⟩
      split_ifs at ht'
      exacts [ht'.2.trans ht₀.2.le, ht'.2]
    have := haft j' hj' t ht t' ht' (isCompared x c j' ht'01 hu) (by simp [scaled, height, e])
    rw [S.leg_place x c j' ht'01, S.leg_place x c j ⟨ht₀.1.le.trans ht.1.le, ht.2⟩]
    change outward (FieldTheoryResults.Orbifold.isRight j) * P.across x c j' t' <
      outward (FieldTheoryResults.Orbifold.isRight j) * P.across x c j t
    linarith

/-- **A left corner is left of a right one at each height.** -/
theorem leg_left (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) (j j' : Fin 4)
    (hj : (legCorner x c j).2 = false) (hj' : (legCorner x c j').2 = true) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (S.leg x c j t).2.1 ∈ Icc S.first S.last →
      (S.leg x c j' t').2.1 ∈ Icc S.first S.last →
        (S.leg x c j t).2.2 = (S.leg x c j' t').2.2 →
          (S.leg x c j t).2.1 < (S.leg x c j' t').2.1 := by
  intro t ht t' ht' hu hu' e
  have := (isCrossingRun hS x c).left (P.shape x) P.room_pos P.m_pos.le P.m_le hj hj'
    (isCompared x c j ht hu) (isCompared x c j' ht' hu') (by simp [scaled, height, e])
  rw [S.leg_place x c j ht, S.leg_place x c j' ht']
  linarith

/-- **The stem is nearer the middle than all else at its strand.** -/
theorem stem_inner (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hj : j ≠ oldLeg x) : ∀ t ∈ Icc (0 : ℝ) 1,
    |(S.leg x c j t).2.1 - rayPlace (.inl x)| ≤ P.room →
      sheetTime c (S.leg x c (oldLeg x) 1).2.2 < sheetTime c (S.leg x c j t).2.2 := by
  intro t ht hu
  rw [S.leg_place x c j ht] at hu
  rw [← height.eq_def, ← height.eq_def, ← scaled_lt_iff]
  have hR := isCrossingRun hS x c
  have h₁ : 1 / 24 < S.scaled x c (oldLeg x) 1 :=
    ((hR.strand _ (.inl rfl) 1 (right_mem_Icc.2 zero_le_one)).2 P.tip_mem.2).1 rfl
  refine lt_of_le_of_lt ?_ h₁
  have side : ∀ out, |P.across x c (outLeg x out) t - rayPlace (.inl x)| ≤ P.room →
      S.scaled x c (outLeg x out) t ≤ 1 / 24 := fun out hu => by
    have htt : t ≤ P.tip := not_lt.1 fun h => by linarith [hR.side_far out t ht h, P.room_pos]
    have hU2 := (StraightenedPicture.across_eq x c _ ⟨ht.1, htt⟩ ▸ hu).trans
      (show P.room ≤ 2 * P.room by linarith [P.room_pos])
    have hle := hR.abs_level_le ⟨ht.1, htt⟩ (hu.trans (by linarith [P.room_pos]))
      ((P.shape x).side_level _ t ht hU2).1.le
    rw [scaled_small x c _ ⟨ht.1, htt⟩ (hu.trans (by linarith [P.room_pos])) hle]
    exact (abs_le.1 hle).2
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  exacts [absurd rfl hj,
    ((hR.strand_height (P.shape x) P.room_pos P.m_pos.le P.m_le ht).2.le).trans P.m_le,
    side _ hu, side _ hu]

/-- A leg at the strand keeps to the half of its sheet. -/
theorem strand_sheet_pos (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) {j : Fin 4}
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < P.sheet x c j t := by
  have hcont : ∀ a b, 0 ≤ a → b ≤ 1 → ContinuousOn (P.sheet x c j) (Icc a b) :=
    fun a b ha hb s hs => by
      have := (P.leg_differentiable x c j s ⟨ha.trans hs.1, hs.2.trans hb⟩).continuousAt
      refine ContinuousAt.continuousWithinAt ?_
      unfold StraightenedPicture.sheet sheetTime
      fun_prop
  have hp : 0 < P.p := P.lev_pos.trans P.lev_lt
  rcases hj with rfl | rfl
  · rcases le_or_gt t P.tip with htt | htt
    · have := (P.middle_band x c _ (leg_ne x).1 t ⟨ht.1, htt⟩).1
      exact hp.trans this
    · have hanti : AntitoneOn (P.sheet x c (oldLeg x)) (Icc t 1) :=
        (strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont _ _ ht.1 le_rfl) fun s hs =>
          P.old_falls x c s ⟨htt.le.trans (interior_subset hs).1, (interior_subset hs).2⟩)
          |>.antitoneOn
      exact (P.lev_pos.trans (P.lev_lt_top x c)).trans_le
        (hanti (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2)
  · have key : ∀ s ∈ Icc 0 P.tip, 0 < P.sheet x c (freshLeg x) s := fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans P.tip_mem.2.le⟩
      obtain ⟨hmem, hev⟩ := P.leg_level x c _ s hs
        (StraightenedPicture.strand_screen x c (.inr rfl) hs)
      have hZ := ((isCrossingRun hS x c).strand_height (P.shape x) P.room_pos P.m_pos.le P.m_le
        hs').2
      rw [S.scaled_eq x c _ hs (by
        have := P.strand_place x c _ (.inr rfl) s hs'
        simp only [StraightenedPicture.across]
        linarith [P.room_pos])] at hZ
      have hm : P.m ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := ⟨by linarith [P.m_pos], P.m_le⟩
      have hm' : P.m ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      obtain ⟨hmono, hid⟩ := S.readLevel_mono x c
      rw [← hid _ hm] at hZ
      have := StraightenedPicture.level_anti (P := P) c hmem hm' ((hmono.lt_iff_lt hmem hm').1 hZ)
      rw [P.level_eq c _ hm] at this
      have he : P.sheet x c (freshLeg x) s = _ := hev.self_of_nhds
      rw [he]
      nlinarith [P.p_lt, hm.2]
    rcases le_or_gt t P.tip with htt | htt
    · exact key t ⟨ht.1, htt⟩
    · have hmono : StrictMonoOn (P.sheet x c (freshLeg x)) (Icc P.tip t) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (hcont _ _ (by linarith [P.tip_mem.1]) ht.2) fun s hs =>
          P.fresh_rises x c s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩
      exact (key P.tip ⟨by linarith [P.tip_mem.1], le_rfl⟩).trans
        (hmono (left_mem_Icc.2 htt.le) (right_mem_Icc.2 htt.le) htt)

/-- **Away from its own crossing a leg meets no turning of depths.** -/
theorem other_crossing (S : RunSetting P) (x : RegionIndex g) (c : Bool) (j : Fin 4)
    {x' : RegionIndex g} (hne : x' ≠ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (layerOf x' = layerOf x → 2 * S.ρ < |P.across x c j t - rayPlace (.inl x')|) ∧
      (2 * S.ρ < |P.across x c j t - rayPlace (.inl x')| ∨
        ∃ c', sheetTime c' (P.leg x c j t).2.2 ∈ Icc P.p P.q) := by
  have hsep := P.gap_sep (.inl x') (.inl x) fun h => hne (Sum.inl_injective h)
  have hρ := S.ρ_room
  have hstrand : j = oldLeg x ∨ j = freshLeg x →
      2 * S.ρ < |P.across x c j t - rayPlace (.inl x')| := fun hj => by
    have h₁ := P.strand_place x c j hj t ht
    have h₂ := abs_sub_le (rayPlace (.inl x' : RegionStrand g)) (P.across x c j t)
      (rayPlace (.inl x))
    rw [abs_sub_comm (rayPlace (.inl x' : RegionStrand g)) (P.across x c j t)] at h₂
    simp only [StraightenedPicture.across] at h₂ ⊢
    linarith [P.room_lt, P.room_pos]
  have hside : ∀ out, (layerOf x' = layerOf x →
      2 * S.ρ < |P.across x c (outLeg x out) t - rayPlace (.inl x')|) ∧
        (2 * S.ρ < |P.across x c (outLeg x out) t - rayPlace (.inl x')| ∨
          ∃ c', sheetTime c' (P.leg x c (outLeg x out) t).2.2 ∈ Icc P.p P.q) := fun out => by
    refine ⟨fun hl => by
      linarith [StraightenedPicture.side_apart (P := P) x c out hl hne ht, P.room_pos], ?_⟩
    rcases le_or_gt t P.tip with htt | htt
    · exact .inr ⟨c, Ioo_subset_Icc_self (P.side_band x c out ⟨ht.1, htt⟩)⟩
    by_cases hx : IsRim x out
    · left
      have h := (P.side_rim x c out hx t ⟨htt.le, ht.2⟩).2 (.inl x')
      have h₁ := le_abs_self (outward out * (P.across x c (outLeg x out) t - rayPlace (.inl x')))
      have h₂ := le_abs_self (outward out * (rayPlace (.inl x') - 1 / 2))
      rw [abs_mul, abs_outward, one_mul] at h₁ h₂
      have := straightScale_pos (g + 2)
      simp only [StraightenedPicture.across] at h₁ ⊢
      linarith [P.room_lt, P.room_pos]
    · exact .inr ⟨c, (P.side_across x c out hx t ⟨htt.le, ht.2⟩).2⟩
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  exacts [⟨fun _ => hstrand (.inl rfl), .inl (hstrand (.inl rfl))⟩,
    ⟨fun _ => hstrand (.inr rfl), .inl (hstrand (.inr rfl))⟩, hside _, hside _]

/-- **A point of a leg keeps the depth of its layer or is at the crossing, between the sides.** -/
theorem leg_depth (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      layerSide (layerOf x) * (1 / 2 - (S.leg x c j t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∨
        |(S.leg x c j t).2.1 - rayPlace (.inl x)| < P.room ∧ ∀ out, ∀ t' ∈ Icc (0 : ℝ) 1,
          (S.leg x c (outLeg x out) t').2.1 ∈ Icc S.first S.last →
          P.room ≤ |(S.leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)| →
            0 < outward out * outward c *
              ((S.leg x c (outLeg x out) t').2.2 - (S.leg x c j t).2.2) := by
  intro t ht
  by_cases hnear : |P.across x c j t - rayPlace (.inl x)| ≤ 2 * S.ρ ∧
      ∃ c', |runBandTime P.p P.q c' (P.leg x c j t).2.2| ≤ 2 * S.ρ
  · obtain ⟨hu, c', hT⟩ := hnear
    have hroom : |P.across x c j t - rayPlace (.inl x)| < P.room := hu.trans_lt S.ρ_room
    refine .inr ⟨by rwa [S.leg_place x c j ht], fun out t' ht' hu' hr =>
      between_sides hS x c j ?_ out ht' hu' hr⟩
    have hpos : 0 < P.sheet x c j t := by
      have side : ∀ out, |P.across x c (outLeg x out) t - rayPlace (.inl x)| < P.room →
          0 < P.sheet x c (outLeg x out) t := fun out h => by
        have htt : t ≤ P.tip := not_lt.1 fun hlt => by
          linarith [(isCrossingRun hS x c).side_far out t ht hlt, P.room_pos]
        exact (P.lev_pos.trans P.lev_lt).trans (P.side_band x c out ⟨ht.1, htt⟩).1
      rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
      exacts [strand_sheet_pos hS x c (.inl rfl) ht, strand_sheet_pos hS x c (.inr rfl) ht,
        side _ hroom, side _ hroom]
    have hband : sheetTime c' (P.leg x c j t).2.2 ∈ Icc P.p P.q :=
      (abs_runBandTime_le P.p_lt c' _).1 (hT.trans (by linarith [S.ρ_turn, P.m_le]))
    obtain rfl : c' = c := by
      by_contra hne
      have h₁ := hband.1
      have h₂ := P.lev_pos
      have h₃ := P.lev_lt
      simp only [StraightenedPicture.sheet] at hpos
      cases c <;> cases c' <;> first | exact hne rfl |
        (simp [sheetTime, outward] at h₁ hpos; linarith)
    refine lt_of_le_of_lt (le_of_eq_of_le (congrArg abs ?_) hT) S.ρ_turn
    rw [scaled, (S.height_band x c' j ht hband).1, (S.flat_about x (hu.trans (by
      linarith [S.ρ_room, P.room_pos]))).2, centreLevel, bandLevel, runBandTime,
      StraightenedPicture.sheet, div_eq_div_iff S.unit_pos.ne' (sub_pos.2 P.p_lt).ne']
    ring
  · left
    have hd : (S.leg x c j t).1 = (P.leg x c j t).1 := by
      refine S.run.depth (layerOf x) _ (S.leg_box x c j ht) (fun x' hx' => ?_) fun x' hx' =>
        (S.other_crossing x c j (fun h => hx' (h ▸ rfl)) ht).2
      by_cases hxx : x' = x
      · subst hxx
        simp only [not_and_or, not_le, not_exists] at hnear
        exact hnear
      · exact .inl ((S.other_crossing x c j hxx ht).1 hx')
    rw [hd]
    exact P.leg_depth x c j t ht

/-- **One upright rectangle carries the attachments.** -/
theorem box_mem (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) :
    (S.box x c, coupon x c) ∈ (E.map S.move).2 ∧ ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      Icc l r ⊆ Ioo (rayPlace (.inl x) - P.room) (rayPlace (.inl x) + P.room) ∧
      (S.box x c = fun a => (((1 : ℝ) / 2 : ℝ), l + (r - l) * a.1.1, lo + (hi - lo) * a.1.2)) ∧
        ∀ j, (∃ u ∈ Ioo l r,
            S.leg x c j 0 = (1 / 2, u, bif (legCorner x c j).1 then hi else lo)) ∧
          ∀ t ∈ Ioc (0 : ℝ) 1, (S.leg x c j t).2 ∉ Icc l r ×ˢ Icc lo hi := by
  have hlam := P.lam_pos x
  have hu := S.unit_pos
  set b := couponAcross (P := P) x 1 with hb
  have hlin : ∀ a, couponAcross (P := P) x a = b * (2 * a - 1) := fun a => by
    simp only [hb, couponAcross]
    ring
  have hb0 : 0 < b := by
    have hs : raySlope x ≠ 0 := fun h => by simpa [h] using (raySlope_pos x).1
    have : 0 < |raySlope x| := abs_pos.2 hs
    rw [hb, couponAcross]
    norm_num
    positivity
  have hb9 : b ≤ 9 / 20 * (|raySlope x| * P.lam x) :=
    (le_abs_self _).trans (abs_couponAcross_le (P := P) x (right_mem_Icc.2 zero_le_one))
  have hbroom : b < P.room := by
    have h0 : 0 ≤ |raySlope x| * P.lam x := mul_nonneg (abs_nonneg _) hlam.le
    linarith [S.coupon_room x]
  set z₀ := 1 / 2 + outward c * S.centreLevel x
  set d := S.ε * (P.q - P.p) * (P.lam x / 20) with hd
  have hd0 : 0 < d := mul_pos hu (by positivity)
  have happ : ∀ a ∈ unitSquare, S.move (straightBox x c (P.lam x) P.p P.q a) =
      (1 / 2, rayPlace (.inl x) + b * (2 * a.1 - 1), z₀ + d * (2 * a.2 - 1)) := fun a ha => by
    rw [S.box_apply x c ha, hlin]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [z₀, hd]
    ring
  refine ⟨⟨_, (P.box_mem x c).1, rfl⟩, rayPlace (.inl x) - b, rayPlace (.inl x) + b, z₀ - d,
    z₀ + d, by linarith, by linarith, Icc_subset_Ioo (by linarith) (by linarith), ?_, fun j => ?_⟩
  · funext a
    rw [box, Function.comp_apply, (P.box_mem x c).2, happ _ a.2]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  obtain ⟨a, ha, e⟩ := P.leg_start x c j
  have hstart : S.leg x c j 0 = (1 / 2, rayPlace (.inl x) + b * (2 * a - 1),
      bif (legCorner x c j).1 then z₀ + d else z₀ - d) := by
    rw [leg, Function.comp_apply, e, happ _ ⟨Ioo_subset_Icc_self ha, by
      cases (legCorner x c j).1 <;> simp⟩]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    cases (legCorner x c j).1 <;> simp <;> ring
  refine ⟨⟨_, ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩, hstart⟩, ?_⟩
  rintro t ht ⟨hv, hT⟩
  have ht' := Ioc_subset_Icc_self ht
  have hU : |P.across x c j t - rayPlace (.inl x)| ≤ b := by
    rw [← S.leg_place x c j ht', abs_le]
    constructor <;> linarith [hv.1, hv.2]
  obtain ⟨hk, hcb⟩ := corner_screen T sl x c j
  -- an unbent leg has gone on from the height of its edge
  have hrise : isBent (regionAbove x) x.isLeft j = false →
      outward (legCorner x c j).1 * outward c * S.height x c j 0 <
        outward (legCorner x c j).1 * outward c * S.height x c j t := fun hnb => by
    have strand : j = oldLeg x ∨ j = freshLeg x →
        StrictMonoOn (fun s => outward (legCorner x c j).1 * outward c * S.height x c j s)
          (Icc 0 t) := fun hj => by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs =>
        ((S.exists_deriv_height x c j ⟨hs.1, hs.2.trans ht'.2⟩).2.2.1.continuousAt.const_mul
          _).continuousWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht'.2⟩
      rw [deriv_const_mul_field, mul_assoc, ← (S.exists_deriv_height x c j hs').2.1]
      exact vertical_straight x c j hj (hcb.trans hnb) s hs'
    have side : ∀ out, j = outLeg x out →
        StrictMonoOn (fun s => outward (legCorner x c j).1 * outward c * S.height x c j s)
          (Icc 0 t) := by
      rintro out rfl
      rw [hk, (outward_twistCorner x).1 out, neg_neg]
      refine side_sense hS x c out ⟨ht', ?_⟩
      obtain ⟨h₁, h₂⟩ := abs_le.1 hU
      exact ⟨by linarith [S.profile.first_lt (.inl x), P.room_lt],
        by linarith [S.profile.lt_last (.inl x), P.room_lt]⟩
    rcases crossingLeg_cases x j with hj | hj | hj | hj
    exacts [strand (.inl hj) (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1,
      strand (.inr hj) (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1,
      side _ hj (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1,
      side _ hj (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1]
  have h0 : (S.leg x c j 0).2.2 = bif (legCorner x c j).1 then z₀ + d else z₀ - d := by rw [hstart]
  rw [← half_add_sheetTime c (S.leg x c j t).2.2, ← height.eq_def] at hT
  rw [← half_add_sheetTime c (S.leg x c j 0).2.2, ← height.eq_def] at h0
  obtain ⟨hT₁, hT₂⟩ := hT
  cases hnb : isBent (regionAbove x) x.isLeft j
  · have hr := hrise hnb
    cases hlc : (legCorner x c j).1 <;> simp only [hlc, cond_true, cond_false] at h0 hr <;>
      simp only [outward, Bool.false_eq_true, if_false, if_true] at hr <;>
      cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hr h0 hT₁ hT₂ <;>
      linarith
  obtain ⟨t₀, ht₀, -, -, -, hsm, hclear, hfar⟩ := (P.shape x).bent j hnb
  have hj : j = oldLeg x ∨ j = freshLeg x := by
    rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, absurd (isBent_out x false ▸ hnb) Bool.noConfusion,
      absurd (isBent_out x true ▸ hnb) Bool.noConfusion]
  have hZ : |S.scaled x c j t| ≤ P.lam x / 20 := by
    have : |S.centreLevel x - S.height x c j t| ≤ d := by
      simp only [z₀] at hT₁ hT₂
      cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hT₁ hT₂ <;>
        rw [abs_le] <;> constructor <;> linarith
    rw [scaled, abs_div, abs_of_pos hu, div_le_iff₀ hu]
    exact this.trans_eq (mul_comm _ _)
  have := ((isCrossingRun hS x c).bent (P.shape x) P.room_pos P.m_pos.le P.m_le (S.lam_le x) hnb
    ⟨ht₀.1.le, (StraightenedPicture.turn_lt_tip hj hsm).le⟩ hsm hclear hfar).2.1 t ht hZ
  have hle := le_abs_self (outward (FieldTheoryResults.Orbifold.isRight j) *
    (P.across x c j t - rayPlace (.inl x)))
  rw [abs_mul, abs_outward, one_mul] at hle
  linarith

end RunSetting

end FurtherProofs.Orbifold

end
