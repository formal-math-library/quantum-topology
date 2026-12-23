/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Arcs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.MovedPaths
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunBands
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunHeights
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCorners

/-!
# The picture moved onto the runs, without comparisons

The parts of the squashed picture that need no comparison of legs: the legs are shown, the stems
are read by the change of their times, the lines over the slots and near the ends rest, and next
to the middle nothing moves.

## Main results

* `FurtherProofs.Orbifold.RunSetting.exists_stems`: the stems and that there is nothing else.
* `FurtherProofs.Orbifold.RunSetting.core`: what is next to the middle.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace RunSetting

variable {P : StraightenedPicture E.figure T sl R N coupon} (S : RunSetting P)

/-- The legs are shown. -/
theorem leg_shows (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    ShowsPath (E.figure.map S.move) T (legCorner x c j).1 (S.leg x c j)
      (Icc 0 1 ∩ {t | (S.leg x c j t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)}) := fun t ht =>
  (P.leg_shows x c j).map S.move_smooth
    (fun _ hs => (S.run.place _ _ (S.leg_box x c j hs.1)).2) t ⟨ht.1, S.window_iff.1 ht.2⟩

/-- Off the triangles at the middle depth the motion rests. -/
theorem slot_rest (k : Fin g) (z : ℝ) : S.move =ᶠ[𝓝 (P.slot k z)] id := by
  refine S.run.middle _ (by rw [P.slot_eq]) fun x => ?_
  rw [P.slot_eq]
  have h := P.gap_sep (.inr k) (.inl x) (by simp)
  linarith [S.ρ_room, P.room_lt, P.room_pos]

/-- The lines over the slots rest. -/
theorem slot_shows (k : Fin g) :
    ShowsThread (E.figure.map S.move) (regionFactor T sl (.inr k)) (P.slot k)
      (Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) :=
  ⟨(P.slot_shows k).1.map_of_eventually_id fun z _ => S.slot_rest k z, (P.slot_shows k).2⟩

/-- Towards the ends the motion rests. -/
theorem end_rest {h : Bool} {y : ℝ × ℝ × ℝ} (hy : P.fin ≤ sheetTime h y.2.2) :
    S.move =ᶠ[𝓝 y] id :=
  S.run.rest _ fun h' => by
    have := le_abs_self (sheetTime h y.2.2)
    rw [abs_sheetTime] at this
    linarith [h'.2, S.lt_fin]

/-- The lines near the ends rest. -/
theorem end_shows (s : RegionStrand g) (h : Bool) :
    ShowsThread (E.figure.map S.move) (regionFactor T sl s) (P.endLine s h)
      {z | sheetTime h z ∈ Ico P.fin (1 / 2)} :=
  ⟨(P.end_shows s h).1.map_of_eventually_id fun z hz =>
    S.end_rest (h := h) (((P.end_shows s h).2 z hz).symm ▸ hz.1), (P.end_shows s h).2⟩

/-- A line near the end starts on the leg of its strand. -/
theorem end_join (x : RegionIndex g) (c : Bool) :
    ∃ t ∈ Icc (0 : ℝ) 1, sheetTime c (S.leg x c (freshLeg x) t).2.2 = P.fin ∧
      P.endLine (.inl x) c (S.leg x c (freshLeg x) t).2.2 = S.leg x c (freshLeg x) t := by
  obtain ⟨t, ht, e₁, e₂⟩ := P.end_join x c
  have e : S.leg x c (freshLeg x) t = P.leg x c (freshLeg x) t :=
    (S.end_rest (h := c) e₁.ge).eq_of_nhds
  exact ⟨t, ht, by rw [e]; exact e₁, by rw [e]; exact e₂⟩

/-- Two rims meet at the middle time. -/
theorem rim_meet (x : RegionIndex g) (out : Bool) (h : IsRim x out) :
    S.leg x false (outLeg x out) 1 = S.leg x true (outLeg x out) 1 ∧
      (S.leg x true (outLeg x out) 1).2.2 = 1 / 2 := by
  obtain ⟨e₁, e₂⟩ := P.rim_meet x out h
  refine ⟨congrArg S.move e₁, ?_⟩
  change (S.move (P.leg x true (outLeg x out) 1)).2.2 = 1 / 2
  rw [S.move_core]
  · exact e₂
  · rw [e₂, sub_self, abs_zero]
    exact (P.lev_pos.trans S.lev_lt_cut.1).le

/-- A time in a band of the runs is above the nearer cut. -/
theorem cut_lt_abs {c : Bool} {z : ℝ} (h : P.p ≤ sheetTime c z) :
    S.cutTime 0 < |z - 1 / 2| := by
  have := le_abs_self (sheetTime c z)
  rw [abs_sheetTime] at this
  linarith [S.lev_lt_cut.2, S.δ_pos]

/-- A rim reaches the middle beyond its tip. -/
theorem tip_lt_of_core {x : RegionIndex g} {c out : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : |(P.leg x c (outLeg x out) t).2.2 - 1 / 2| ≤ S.cutTime 0) : t ∈ Icc P.tip 1 := by
  refine ⟨not_lt.1 fun hlt => ?_, ht.2⟩
  have := (P.middle_band x c _ (by
    rcases leg_ne x with ⟨-, hne, -⟩
    exact (hne out).2) t ⟨ht.1, hlt.le⟩).1
  linarith [S.cut_lt_abs this.le]

/-- Next to the middle a rim is shallow and far across. -/
theorem core_rim (x : RegionIndex g) (c out : Bool) (h : IsRim x out) :
    ∀ t ∈ Icc (0 : ℝ) 1, |(S.leg x c (outLeg x out) t).2.2 - 1 / 2| ≤ S.cutTime 0 →
      HasExcess R g N (S.leg x c (outLeg x out) t) (· < P.η / 2) ∧
        S.reach < outward out * ((S.leg x c (outLeg x out) t).2.1 - 1 / 2) := by
  intro t ht hcut
  have hoff : S.cutTime 0 ∉ Icc (P.p - S.δ) (P.q + S.δ) := fun h' => by
    linarith [h'.1, S.lev_lt_cut.2]
  have hcut' := (S.abs_time_move hoff).1.1 hcut
  have e : S.leg x c (outLeg x out) t = P.leg x c (outLeg x out) t := S.move_core hcut'
  rw [e]
  have ht' := S.tip_lt_of_core ht hcut'
  refine ⟨P.core_rim x c out h t ht'
    (hcut'.trans (by linarith [S.lev_lt_cut.2, S.δ_pos])), ?_⟩
  obtain ⟨s, hs⟩ := S.profile.attained
  rw [reach, ← hs]
  exact (P.side_rim x c out h t ht').2 s

/-- **Next to the middle all but the rims is deep, and next to the middle time or near across.** -/
theorem core (y : ℝ × ℝ × ℝ) (hy : (∃ z ∈ (E.figure.map S.move).1, z.1 = y) ∨
    ∃ w ∈ (E.figure.map S.move).2, ∃ a, w.1 a = y) (ht : |y.2.2 - 1 / 2| ≤ S.cutTime 0) :
    (∃ x c out, IsRim x out ∧ y ∈ S.leg x c (outLeg x out) '' Icc 0 1) ∨
      HasExcess R g N y (P.η ≤ ·) ∧
        (|y.2.2 - 1 / 2| < P.lev ∨
          |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ≤ S.reach) := by
  have hoff : S.cutTime 0 ∉ Icc (P.p - S.δ) (P.q + S.δ) := fun h' => by
    linarith [h'.1, S.lev_lt_cut.2]
  have hy' : (∃ z ∈ E.figure.1, z.1 = y) ∨ ∃ w ∈ E.figure.2, ∃ a, w.1 a = y := by
    rcases hy with ⟨_, ⟨z, hz, rfl⟩, e⟩ | ⟨_, ⟨w, hw, rfl⟩, a, e⟩
    · change S.move z.1 = y at e
      subst e
      exact .inl ⟨z, hz, (S.move_core ((S.abs_time_move hoff).1.1 ht)).symm⟩
    · change S.move (w.1 a) = y at e
      subst e
      exact .inr ⟨w, hw, a, (S.move_core ((S.abs_time_move hoff).1.1 ht)).symm⟩
  have hrest := S.move_core ht
  rcases P.core y hy' (ht.trans (by linarith [S.lev_lt_cut.2, S.δ_pos])) with
    ⟨x, c, out, hrim, t, ht', e⟩ | hex
  · refine .inl ⟨x, c, out, hrim, t, ⟨by linarith [ht'.1, P.tip_mem.1], ht'.2⟩, ?_⟩
    change S.move _ = y
    rw [e, hrest]
  rcases lt_or_ge |y.2.2 - 1 / 2| P.lev with hl | hl
  · exact .inr ⟨hex, .inl hl⟩
  have near : ∀ s : RegionStrand g, |y.2.1 - rayPlace s| ≤ P.gap →
      |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ≤ S.reach := fun s hs => by
    have := abs_sub_le y.2.1 (rayPlace s) (1 / 2)
    rw [reach]
    linarith [S.profile.bound s]
  rcases hy' with ⟨z, hz, rfl⟩ | ⟨w, hw, a, rfl⟩
  · have h01 : z.1.2.2 ∈ Ioo (0 : ℝ) 1 := by
      have := abs_le.1 ht
      have := S.lev_lt_cut.2
      have := S.δ_pos
      have := P.p_lt
      have := P.q_lt_fin
      have := P.fin_lt
      constructor <;> linarith
    rcases P.covered z hz hl h01 with ⟨s, h, hs, -⟩ | ⟨x, c, j, t, ⟨ht', -⟩, e⟩ |
      ⟨x, c, hs, e⟩ | ⟨k, hk, e⟩
    · have := S.cut_lt_abs (c := h) ((P.p_lt.trans P.q_lt_fin).le.trans hs)
      linarith
    · rw [← e] at ht ⊢
      rcases crossingLeg_cases x j with ej | ej | ej | ej
      · exact .inr ⟨e ▸ hex, .inr (e ▸ near (.inl x) (by
          rw [← e]
          exact ((P.strand_place x c j (.inl ej) t ht').trans P.room_lt).le))⟩
      · exact .inr ⟨e ▸ hex, .inr (e ▸ near (.inl x) (by
          rw [← e]
          exact ((P.strand_place x c j (.inr ej) t ht').trans P.room_lt).le))⟩
      all_goals
        subst ej
        have htip := S.tip_lt_of_core ht' ht
      · by_cases hrim : IsRim x false
        · exact .inl ⟨x, c, false, hrim, t, ht', S.move_core ht⟩
        · linarith [S.cut_lt_abs (P.side_across x c false hrim t htip).2.1]
      · by_cases hrim : IsRim x true
        · exact .inl ⟨x, c, true, hrim, t, ht', S.move_core ht⟩
        · linarith [S.cut_lt_abs (P.side_across x c true hrim t htip).2.1]
    · refine .inr ⟨hex, .inr (near (.inl x) ?_)⟩
      rw [e]
      exact ((P.stem_place x c _ hs).1.trans P.room_lt).le
    · refine .inr ⟨hex, .inr (near (.inr k) ?_)⟩
      rw [e, P.slot_eq, sub_self, abs_zero]
      exact (P.room_pos.trans P.room_lt).le
  · rcases P.coupons w hw with h | ⟨x, c, rfl⟩
    · linarith [h a]
    · have := (S.box_bounds x c a.2).2.1.1
      rw [← congrFun (P.box_mem x c).2 a] at this
      linarith [S.cut_lt_abs this.le]

/-! ### The stems -/

include S in
/-- The time after the motion over the place of a triangle, by the time before. -/
def stemTime (x : RegionIndex g) (z : ℝ) : ℝ :=
  (S.move ((crossingCentre x).1, rayPlace (.inl x), z)).2.2

/-- The time over the place of a triangle changes smoothly and increases. -/
theorem stemTime_deriv (x : RegionIndex g) :
    ContDiff ℝ ∞ (S.stemTime x) ∧ ∀ z, 0 < deriv (S.stemTime x) z := by
  have hline : ContDiff ℝ ∞ fun z : ℝ =>
      (((crossingCentre x).1, rayPlace (.inl x), z) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  refine ⟨(S.move_smooth.comp hline).snd.snd, fun z => ?_⟩
  obtain ⟨D, χ, hD, hv⟩ :=
    S.run.rate _ ((crossingCentre x).1, rayPlace (.inl x), z) (S.centre_box x)
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt z
      ((S.move_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z (crossingCentre x).1).prodMk
          ((hasDerivAt_const z (rayPlace (.inl x))).prodMk (hasDerivAt_id' z))))))
  rw [show deriv (S.stemTime x) z = _ from h.deriv]
  change 0 < (fderiv ℝ S.move _ (0, 0, 1)).2.2
  rw [show S.move = S.motion 1 from rfl, hv]
  simpa using hD

/-- Near the place of its triangle a point moves in time as the place does. -/
theorem time_move {x : RegionIndex g} {y : ℝ × ℝ × ℝ}
    (hbox : (y.1, y.2.1) ∈ layerBox (layerOf x) S.e)
    (hy : |y.2.1 - rayPlace (.inl x)| < P.room) : (S.move y).2.2 = S.stemTime x y.2.2 :=
  S.run.flat _ ((crossingCentre x).1, rayPlace (.inl x), y.2.2) y (S.centre_box x) hbox rfl
    fun v hv => S.profile.flat x v <| by
      have h := abs_sub_left_of_mem_uIcc hv
      linarith [P.room_pos, abs_nonneg (y.2.1 - rayPlace (.inl x))]

/-- The tip of an old leg is below the time of the crossing. -/
theorem stem_below (x : RegionIndex g) (c : Bool) :
    sheetTime c (P.leg x c (oldLeg x) 1).2.2 < (P.p + P.q) / 2 - (P.q - P.p) / 24 := by
  have htip := P.tip_mem
  set f : ℝ → ℝ := fun s => sheetTime c (P.leg x c (oldLeg x) s).2.2 with hf
  have hcont : ContinuousOn f (Icc P.tip 1) := fun t ht => by
    have := (P.leg_differentiable x c (oldLeg x) t
      ⟨by linarith [ht.1, htip.1], ht.2⟩).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    simp only [f, sheetTime]
    fun_prop
  have hanti : StrictAntiOn f (Icc P.tip 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun t ht =>
      P.old_falls x c t (interior_subset ht)
  have h₁ : f 1 < f P.tip :=
    hanti ⟨le_rfl, htip.2.le⟩ ⟨htip.2.le, le_rfl⟩ htip.2
  have htmem : P.tip ∈ Icc 0 P.tip := ⟨by linarith [htip.1], le_rfl⟩
  have hacross : |crossingAcross x P.G (P.twist x) (oldLeg x) P.tip| ≤ 2 * P.room := by
    have e := (P.leg_across x c (oldLeg x) P.tip htmem).eq_of_nhds
    have h := P.strand_place x c (oldLeg x) (.inl rfl) P.tip
      ⟨by linarith [htip.1], htip.2.le⟩
    simp only [e, add_sub_cancel_left] at h
    linarith [P.room_pos]
  obtain ⟨hS, heq⟩ := P.leg_level x c (oldLeg x) P.tip htmem hacross
  have hlevel : StrictAntiOn (P.level c) (Icc (-(1 / 4) : ℝ) (1 / 12)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (P.level_smooth c s hs).continuousAt.continuousWithinAt)
      fun s hs => P.level_deriv c s (interior_subset hs)
  have h₂ := hlevel (show (1 / 24 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 12) by norm_num) hS
    (P.strand_tip x).1
  rw [← heq.eq_of_nhds, P.level_eq c (1 / 24) ⟨by norm_num, le_rfl⟩] at h₂
  simp only [f] at h₁
  linarith

/-- A stem keeps its depth. -/
theorem depth_move {x : RegionIndex g} {c : Bool} {z : ℝ}
    (hz : sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2)) :
    (S.move (P.stem x c z)).1 = (P.stem x c z).1 := by
  have hplace := (P.stem_place x c z hz).1
  have hρ := S.ρ_room
  have hgap := P.room_lt
  have other : ∀ x' : RegionIndex g, x' ≠ x →
      2 * S.ρ < |(P.stem x c z).2.1 - rayPlace (.inl x')| := fun x' hne => by
    have h₁ := P.gap_sep (.inl x') (.inl x) fun e => hne (Sum.inl_injective e)
    have h₂ := abs_sub_le (rayPlace (.inl x' : RegionStrand g)) (P.stem x c z).2.1
      (rayPlace (.inl x))
    rw [abs_sub_comm (rayPlace (.inl x' : RegionStrand g)) (P.stem x c z).2.1] at h₂
    linarith [P.room_pos]
  refine S.run.depth _ _ (S.stem_box x c hz) (fun x' hx' => ?_)
    fun x' hx' => .inl (other x' fun e => hx' (e ▸ rfl))
  by_cases hne : x' = x
  · refine .inr fun c' => lt_of_lt_of_le (S.ρ_turn.trans_le P.m_le) ?_
    rw [(P.stem_shows x c).2 z hz]
    refine le_trans ?_ (le_abs_self _)
    have hpq := sub_pos.2 P.p_lt
    rw [runBandTime, le_div_iff₀ hpq]
    have htop := hz.2.trans_lt (stem_below x c)
    have hlow := P.lev_pos.trans_le hz.1
    obtain rfl | rfl : c' = c ∨ c' = !c := by cases c <;> cases c' <;> simp
    · linarith
    · rw [show sheetTime (!c) z = -sheetTime c z by simp [sheetTime, outward_not]]
      linarith [P.lev_pos, P.lev_lt]
  · exact .inl (other x' hne)

/-- **The stems after the motion, and there is nothing else off the middle.** -/
theorem exists_stems : ∃ stem : RegionIndex g → Bool → ℝ → ℝ × ℝ × ℝ,
    (∀ x c, ShowsThread (E.figure.map S.move) (regionFactor T sl (.inl x)) (stem x c)
      {z | sheetTime c z ∈ Icc P.lev (sheetTime c (S.leg x c (oldLeg x) 1).2.2)}) ∧
    (∀ x c, stem x c (S.leg x c (oldLeg x) 1).2.2 = S.leg x c (oldLeg x) 1) ∧
    (∀ x c, P.lev < sheetTime c (S.leg x c (oldLeg x) 1).2.2) ∧
    (∀ x c z, sheetTime c z ∈ Icc P.lev (sheetTime c (S.leg x c (oldLeg x) 1).2.2) →
      |(stem x c z).2.1 - rayPlace (.inl x)| < P.room ∧
        layerSide (layerOf x) * (1 / 2 - (stem x c z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
    ∀ z ∈ (E.figure.map S.move).1, P.lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
      (∃ s h, P.fin ≤ sheetTime h z.1.2.2 ∧ z.1 = P.endLine s h z.1.2.2) ∨
      (∃ x c j, z.1 ∈ S.leg x c j '' (Icc 0 1 ∩
        {t | (S.leg x c j t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)})) ∨
      (∃ x c, sheetTime c z.1.2.2 ∈ Icc P.lev (sheetTime c (S.leg x c (oldLeg x) 1).2.2) ∧
        z.1 = stem x c z.1.2.2) ∨
      ∃ k, z.1.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ∧ z.1 = P.slot k z.1.2.2 := by
  have hk := fun x => S.stemTime_deriv x
  have hψ := fun x : RegionIndex g => exists_timeInverse (f := S.stemTime x) (zero_le_one' ℝ)
    fun t _ => ⟨(hk x).1.contDiffAt, ((hk x).2 t).ne'⟩
  choose ψ hψ using hψ
  set top := fun x c => sheetTime c (P.leg x c (oldLeg x) 1).2.2 with htop
  have hpt : ∀ (x : RegionIndex g) c,
      S.stemTime x (P.leg x c (oldLeg x) 1).2.2 = (S.leg x c (oldLeg x) 1).2.2 := fun x c =>
    (S.time_move (S.leg_box x c _ (right_mem_Icc.2 zero_le_one))
      (P.strand_place x c _ (.inl rfl) 1 (right_mem_Icc.2 zero_le_one))).symm
  have hstem : ∀ x c z, sheetTime c z ∈ Icc P.lev (top x c) →
      (S.move (P.stem x c z)).2.2 = S.stemTime x z := fun x c z hz => by
    rw [S.time_move (S.stem_box x c hz) (P.stem_place x c z hz).1, (P.stem_shows x c).2 z hz]
  have hlow : ∀ (x : RegionIndex g) c,
      S.stemTime x (1 / 2 + outward c * P.lev) = 1 / 2 + outward c * P.lev := fun x c => by
    have h : ((crossingCentre x).1, rayPlace (.inl x), 1 / 2 + outward c * P.lev) =
        S.move ((crossingCentre x).1, rayPlace (.inl x), 1 / 2 + outward c * P.lev) := by
      refine (S.move_core ?_).symm
      change |1 / 2 + outward c * P.lev - 1 / 2| ≤ _
      rw [add_sub_cancel_left, abs_mul, DualModel.abs_outward, one_mul, abs_of_pos P.lev_pos]
      exact S.lev_lt_cut.1.le
    exact (congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) h).symm
  have hmono : ∀ x, StrictMono (S.stemTime x) := fun x => strictMono_of_deriv_pos (hk x).2
  have hiff : ∀ x c a b,
      sheetTime c (S.stemTime x a) ≤ sheetTime c (S.stemTime x b) ↔
        sheetTime c a ≤ sheetTime c b := fun x c a b => by
    have h₁ := (hmono x).le_iff_le (a := a) (b := b)
    have h₂ := (hmono x).le_iff_le (a := b) (b := a)
    unfold sheetTime
    cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul,
      neg_le_neg_iff, sub_le_sub_iff_right, h₁, h₂]
  have hlev : ∀ c, sheetTime c (1 / 2 + outward c * P.lev) = P.lev := fun c => by
    cases c <;> simp [sheetTime, outward]
  have himage : ∀ x c, S.stemTime x '' {z | sheetTime c z ∈ Icc P.lev (top x c)} =
      {z | sheetTime c z ∈ Icc P.lev (sheetTime c (S.leg x c (oldLeg x) 1).2.2)} := by
    intro x c
    ext w
    constructor
    · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hlev c] at h₁
        have := (hiff x c _ _).2 h₁
        rwa [hlow, hlev] at this
      · have := (hiff x c _ _).2 (show sheetTime c z ≤ sheetTime c _ from h₂)
        rwa [hpt] at this
    · intro hw
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ uIcc (1 / 2 + outward c * P.lev) (P.leg x c (oldLeg x) 1).2.2,
          S.stemTime x z = w := intermediate_value_uIcc (hk x).1.continuous.continuousOn (by
        rw [hlow, hpt]
        obtain ⟨h₁, h₂⟩ := hw
        cases c <;> simp [sheetTime, outward] at h₁ h₂ ⊢ <;> rw [mem_uIcc] <;>
          first | (left; constructor <;> linarith) | (right; constructor <;> linarith))
      refine ⟨z, ⟨?_, ?_⟩, rfl⟩
      · rw [← hlev c, ← hiff x c, hlow, hlev]
        exact hw.1
      · change sheetTime c z ≤ sheetTime c _
        rw [← hiff x c, hpt]
        exact hw.2
  have h01 : ∀ x c z, sheetTime c z ∈ Icc P.lev (top x c) → z ∈ Icc (0 : ℝ) 1 := by
    intro x c z hz
    have h₁ := hz.2.trans_lt (stem_below x c)
    have := hz.1
    have := P.lev_pos
    have := P.fin_lt
    have := P.q_lt_fin
    have := P.p_lt
    unfold sheetTime at *
    cases c <;> simp [outward] at * <;> constructor <;> linarith
  refine ⟨fun x c w => S.move (P.stem x c (ψ x w)), fun x c => ?_, fun x c => ?_, fun x c => ?_,
    fun x c w hw => ?_, ?_⟩
  · rw [← himage]
    refine (P.stem_shows x c).map_height S.move_smooth
      (fun z hz => (S.run.place _ _ (S.stem_box x c hz)).2) fun z hz =>
      ⟨hstem x c z hz, (hψ x z (h01 x c z hz)).1, (hψ x z (h01 x c z hz)).2.1, ?_⟩
    rw [(hψ x z (h01 x c z hz)).2.2]
    exact inv_pos.2 ((hk x).2 z)
  · have hz : sheetTime c (P.leg x c (oldLeg x) 1).2.2 ∈ Icc P.lev (top x c) :=
      ⟨(P.lev_lt_top x c).le, le_rfl⟩
    simp only [← hpt, (hψ x _ (h01 x c _ hz)).1, P.stem_top]
    rfl
  · refine lt_of_not_ge fun h => (P.lev_lt_top x c).not_ge ?_
    rw [← hlev c, ← hiff x c, hpt, hlow, hlev]
    exact h
  · obtain ⟨z, hz, rfl⟩ := (himage x c).ge hw
    simp only [(hψ x z (h01 x c z hz)).1]
    obtain ⟨h₁, h₂⟩ := P.stem_place x c z hz
    rw [show (S.move (P.stem x c z)).2.1 = _ from (S.run.place _ _ (S.stem_box x c hz)).1,
      S.depth_move hz]
    exact ⟨h₁, h₂⟩
  rintro _ ⟨z, hz, rfl⟩ hl hI
  change P.lev ≤ |(S.move z.1).2.2 - 1 / 2| at hl
  change (S.move z.1).2.2 ∈ Ioo (0 : ℝ) 1 at hI
  have hl' := (S.abs_time_move fun h => by linarith [h.1, S.lev_lt]).2.1 hl
  have hI' : z.1.2.2 ∈ Ioo (0 : ℝ) 1 := by
    by_cases h : |z.1.2.2 - 1 / 2| ∈ Icc (P.p - S.δ) (P.q + S.δ)
    · obtain ⟨h₁, h₂⟩ := abs_le.1 h.2
      have := S.lt_fin
      have := P.fin_lt
      constructor <;> linarith
    · rwa [S.move_eq h] at hI
  rcases P.covered z hz hl' hI' with ⟨s, h, hs, e⟩ | ⟨x, c, j, t, ⟨ht, hwin⟩, e⟩ |
    ⟨x, c, hs, e⟩ | ⟨k, hk', e⟩
  · have h₁ : S.move z.1 = z.1 := (S.end_rest hs).eq_of_nhds
    refine .inl ⟨s, h, ?_, ?_⟩ <;> simp only [h₁]
    · exact hs
    · exact e
  · exact .inr (.inl ⟨x, c, j, t, ⟨ht, S.window_iff.2 hwin⟩, congrArg S.move e⟩)
  · have h₁ : (S.move z.1).2.2 = S.stemTime x z.1.2.2 :=
      (congrArg (fun y => (S.move y).2.2) e).trans (hstem x c _ hs)
    refine .inr (.inr (.inl ⟨x, c, ?_, ?_⟩))
    · rw [h₁]
      exact (himage x c).le ⟨_, hs, rfl⟩
    · simp only [h₁, (hψ x _ (h01 x c _ hs)).1]
      exact congrArg S.move e
  · have h₁ : S.move z.1 = z.1 := by
      rw [e]
      exact (S.slot_rest k _).eq_of_nhds
    refine .inr (.inr (.inr ⟨k, ?_, ?_⟩)) <;> simp only [h₁]
    · exact hk'
    · exact e

end RunSetting

end FurtherProofs.Orbifold

end
