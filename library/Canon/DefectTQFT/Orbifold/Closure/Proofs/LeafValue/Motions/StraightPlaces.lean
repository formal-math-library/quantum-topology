/-
The times and places of the legs before the squash.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCorners
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightScreens
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# The legs of a picture before the squash

A leg of the picture is differentiable on all its times.  All but the fresh legs keep within the
far ends of the bands, falling from there towards the middle time, and one compact set of places
inside the open square holds all legs and lines in its interior.

## Main results

* `FurtherProofs.Orbifold.LegPicture.leg_differentiableAt`: legs are differentiable.
* `FurtherProofs.Orbifold.LegPicture.leg_time`: their times.
* `FurtherProofs.Orbifold.LegPicture.exists_places`: the compact set of places.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- The velocity in the time of a sheet. -/
theorem hasDerivAt_sheetTime {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ γ t)
    (c : Bool) :
    HasDerivAt (fun s => sheetTime c (γ s).2.2) (outward c * (deriv γ t).2.2) t :=
  ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt).sub_const (1 / 2)).const_mul (outward c)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

namespace LegPicture

variable {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  (P : LegPicture D.figure T sl R N coupon)

/-- The time of a point on the turned part. -/
theorem leg_time_screen (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) : (P.leg x c j t).2.2 =
      P.time c (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 := by
  rw [(P.leg_eq x c j t ht).self_of_nhds]
  rfl

/-- Beyond the tip every leg moves. -/
theorem leg_differentiableAt_of_tip (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc P.tip 1) : DifferentiableAt ℝ (P.leg x c j) t := by
  by_contra hn
  have h0 := deriv_zero_of_not_differentiableAt hn
  have hside : ∀ right, j = sideLeg x right → False := by
    rintro right rfl
    rcases hsome : (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))) with _ | y
    · have := (P.side_rim x c right t ht hsome).1
      rw [h0] at this
      simp at this
    · have := (P.side_across x c right t ht (by rw [hsome]; rfl)).1
      rw [h0] at this
      simp at this
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  · have := P.old_falls x c t ht
    rw [h0] at this
    simp at this
  · have := P.fresh_rises x c t ht
    rw [h0] at this
    simp at this
  · exact hside _ rfl
  · exact hside _ rfl

/-- Where a leg falls beyond the tip its time decreases. -/
theorem fall_antitone (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hneg : ∀ s ∈ Icc P.tip 1, outward c * (deriv (P.leg x c j) s).2.2 < 0) :
    AntitoneOn (fun s => sheetTime c (P.leg x c j s).2.2) (Icc P.tip 1) :=
  (strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (hasDerivAt_sheetTime
      (P.leg_differentiableAt_of_tip x c j hs) c).continuousAt.continuousWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs
      rw [(hasDerivAt_sheetTime
        (P.leg_differentiableAt_of_tip x c j (Ioo_subset_Icc_self hs)) c).deriv]
      exact hneg s (Ioo_subset_Icc_self hs)).antitoneOn

/-- The fresh legs rise beyond the tip. -/
theorem fresh_monotone (x : RegionIndex g) (c : Bool) :
    MonotoneOn (fun s => sheetTime c (P.leg x c (freshLeg x) s).2.2) (Icc P.tip 1) :=
  (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hs => (hasDerivAt_sheetTime
      (P.leg_differentiableAt_of_tip x c _ hs) c).continuousAt.continuousWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs
      rw [(hasDerivAt_sheetTime
        (P.leg_differentiableAt_of_tip x c _ (Ioo_subset_Icc_self hs)) c).deriv]
      exact P.fresh_rises x c s (Ioo_subset_Icc_self hs)).monotoneOn

variable (hscr : ∀ x j, ∀ t ∈ Icc (0 : ℝ) 1,
  |(layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.1| <
      1 + outward (regionAbove x) *
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).1 ∧
    (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 ∈
      Icc (-(1 / 4) : ℝ) (1 / 12) ∧
    (j = freshLeg x →
      (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 ≤ 1 / 100))
include hscr

/-- Up to the tip a leg is smooth. -/
theorem leg_contDiffAt (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) : ContDiffAt ℝ ∞ (P.leg x c j) t := by
  obtain ⟨h₁, h₂, -⟩ := hscr x j t ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  refine ContDiffAt.congr_of_eventuallyEq ?_ (P.leg_eq x c j t ht)
  have hs := contDiffAt_screenPoint x h₁
  have hq : ContDiffAt ℝ ∞
      (fun s => layerScreen (regionAbove x) (P.twist x (DualModel.leg j s))) t :=
    ((layerScreen (regionAbove x)).contDiff.comp
      ((P.isTwist x).contDiff.comp (DualModel.contDiff_leg j))).contDiffAt
  exact (hs.fst.comp t hq).prodMk ((hs.snd.fst.comp t hq).prodMk
    ((P.time_smooth c _ h₂).comp t hq.snd.snd))

/-- A leg is differentiable. -/
theorem leg_differentiableAt (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (P.leg x c j) t := by
  rcases le_total t P.tip with h | h
  · exact (P.leg_contDiffAt hscr x c j ⟨ht.1, h⟩).differentiableAt (by simp)
  · exact P.leg_differentiableAt_of_tip x c j ⟨h, ht.2⟩

/-- On the turned part the times are on the sheet of the leg, beyond the near end of the band. -/
theorem leg_time_pos (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) : P.p < sheetTime c (P.leg x c j t).2.2 := by
  by_cases hj : j = freshLeg x
  swap
  · exact (P.middle_band x c j t ht hj).1
  obtain ⟨-, hW, hle⟩ := hscr x j t ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  rw [P.leg_time_screen x c j ht]
  have hanti : StrictAntiOn (fun W => sheetTime c (P.time c W)) (Icc (-(1 / 4)) (1 / 12)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun W hW => (((P.time_smooth c W hW).continuousAt.sub continuousAt_const).const_mul
        _).continuousWithinAt) fun W hW => by
        rw [interior_Icc] at hW
        have hd := ((P.time_smooth c W (Ioo_subset_Icc_self hW)).differentiableAt
          (by simp)).hasDerivAt
        rw [((hd.sub_const _).const_mul _).deriv (f := fun W => sheetTime c (P.time c W))]
        exact P.time_deriv c W (Ioo_subset_Icc_self hW)
  exact (P.time_band c).1.trans_le (hanti.antitoneOn hW ⟨by norm_num, by norm_num⟩
    ((hle hj).trans (by norm_num)))

omit hscr in
/-- **All but the fresh legs keep within the far ends of the bands.** -/
theorem leg_time (x : RegionIndex g) (c : Bool) (j : Fin 4) (hj : j ≠ freshLeg x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : sheetTime c (P.leg x c j t).2.2 ∈ Icc 0 P.q := by
  have h01 : P.tip ∈ Icc 0 P.tip :=
    ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans P.tip_mem.1, le_rfl⟩
  -- a fall from the tip to the end
  have key : (∀ s ∈ Icc P.tip 1, outward c * (deriv (P.leg x c j) s).2.2 < 0) →
      0 ≤ sheetTime c (P.leg x c j 1).2.2 → P.tip ≤ t →
      sheetTime c (P.leg x c j t).2.2 ∈ Icc 0 P.q := fun hneg h1 h => by
    have hanti := P.fall_antitone x c j hneg
    exact ⟨h1.trans (hanti ⟨h, ht.2⟩ (right_mem_Icc.2 P.tip_mem.2.le) ht.2),
      (hanti (left_mem_Icc.2 P.tip_mem.2.le) ⟨h, ht.2⟩ h).trans
        (P.middle_band x c j P.tip h01 hj).2.le⟩
  rcases le_or_gt t P.tip with h | h
  · obtain ⟨a, b⟩ := P.middle_band x c j t ⟨ht.1, h⟩ hj
    exact ⟨(P.lev_pos.trans (P.lev_lt.trans a)).le, b.le⟩
  have hside : ∀ right, j = sideLeg x right → sheetTime c (P.leg x c j t).2.2 ∈ Icc 0 P.q := by
    rintro right rfl
    rcases hsome : (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))) with _ | y
    · refine key (fun s hs => (P.side_rim x c right s hs hsome).1) (le_of_eq ?_) h.le
      obtain ⟨e₁, e₂⟩ := P.side_meet x right hsome
      cases c <;> simp [sheetTime, e₁, e₂]
    · obtain ⟨a, b⟩ := (P.side_across x c right t ⟨h.le, ht.2⟩ (by rw [hsome]; rfl)).2
      exact ⟨(P.lev_pos.trans P.lev_lt).le.trans a, b⟩
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  · exact key (P.old_falls x c) (P.lev_pos.trans (P.lev_lt_top x c)).le h.le
  · exact absurd rfl hj
  · exact hside _ rfl
  · exact hside _ rfl

/-- **One compact set of places inside the square holds all legs and lines.** -/
theorem exists_places (hw : P.room ≤ 1 / 50) : ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧
    Q ⊆ openSquare ∧ Q.Nonempty ∧
    (∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, ((P.leg x c j t).1, (P.leg x c j t).2.1) ∈ interior Q) ∧
    (∀ x c z, sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) →
      ((P.stem x c z).1, (P.stem x c z).2.1) ∈ interior Q) ∧
    (∀ k : Fin g, ((1 / 2 : ℝ), rayPlace (.inr k)) ∈ interior Q) ∧
    ∀ d u : ℝ, |d - 1 / 2| < 1 / 4 → |u - 1 / 2| ≤ 1 / 3 → (d, u) ∈ interior Q := by
  set U : Set ℝ := Icc (1 / 6) (5 / 6) ∪
    (⋃ z : RegionIndex g × Bool × Bool,
      (fun t => (P.leg z.1 z.2.1 (outLeg z.1 z.2.2) t).2.1) '' Icc 0 1) ∪
    range fun k : Fin g => rayPlace (.inr k)
  have hU : IsCompact U := (isCompact_Icc.union (isCompact_iUnion fun z =>
    isCompact_Icc.image_of_continuousOn fun t ht =>
      (P.leg_differentiableAt hscr _ _ _ ht).continuousAt.snd.fst.continuousWithinAt)).union
        (finite_range _).isCompact
  have hUi : U ⊆ Ioo 0 1 := by
    rintro u ((hu | hu) | ⟨k, rfl⟩)
    · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · obtain ⟨⟨x, c, out⟩, t, ht, rfl⟩ := mem_iUnion.1 hu
      have h₁ := P.leg_time x c _ ((leg_ne x).2.1 out).2 ht
      have hfin : (P.leg x c (outLeg x out) t).2.2 ∈
          Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
        obtain ⟨a, b⟩ := h₁
        have := P.q_lt_fin
        cases c <;> simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] at a b <;>
          constructor <;> linarith
      obtain ⟨-, -, ν, -, hmem⟩ := P.leg_shows x c _ t ⟨ht, hfin⟩
      exact (D.mem_openSquare_and_mem_Icc_of_mem_support
        (D.fst_mem_support_of_mem_figure hmem)).1.2
    · have hf := (P.q_lt_fin).trans' (P.lev_pos.trans (P.lev_lt.trans P.p_lt))
      obtain ⟨-, -, ν, -, hmem⟩ := (P.slot_shows k).1 (1 / 2) ⟨by linarith, by linarith⟩
      have h := (D.mem_openSquare_and_mem_Icc_of_mem_support
        (D.fst_mem_support_of_mem_figure hmem)).1.2
      simpa [P.slot_eq] using h
  have hne : U.Nonempty := ⟨1 / 2, .inl (.inl ⟨by norm_num, by norm_num⟩)⟩
  obtain ⟨a, haU, ha⟩ := hU.exists_isLeast hne
  obtain ⟨b, hbU, hb⟩ := hU.exists_isGreatest hne
  refine ⟨Icc (1 / 4) (3 / 4) ×ˢ Icc (a / 2) ((b + 1) / 2), isCompact_Icc.prod isCompact_Icc,
    fun y hy => ?_, ⟨(1 / 2, a), ⟨by norm_num, by norm_num⟩,
      by linarith [(hUi haU).1], by linarith [ha hbU, (hUi hbU).2]⟩, ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hy
    exact ⟨⟨by linarith, by linarith⟩, by linarith [(hUi haU).1], by linarith [(hUi hbU).2]⟩
  have hint : ∀ d u : ℝ, |d - 1 / 2| < 1 / 4 → u ∈ U →
      ((d, u) : ℝ × ℝ) ∈ interior (Icc (1 / 4) (3 / 4) ×ˢ Icc (a / 2) ((b + 1) / 2)) := by
    intro d u hd hu
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    obtain ⟨d₁, d₂⟩ := abs_lt.1 hd
    exact ⟨⟨by linarith, by linarith⟩, by linarith [ha hu, (hUi haU).1],
      by linarith [hb hu, (hUi hbU).2]⟩
  have hdepth : ∀ (i : Fin 2) (d : ℝ), layerSide i * (1 / 2 - d) ∈ Icc (1 / 32 : ℝ) (1 / 10) →
      |d - 1 / 2| < 1 / 4 := fun i d h => by
    obtain ⟨h₁, h₂⟩ := h
    fin_cases i <;> simp [layerSide] at h₁ h₂ <;> rw [abs_lt] <;> constructor <;> linarith
  have hnear : ∀ (x : RegionIndex g) (u : ℝ), |u - rayPlace (.inl x)| < P.room → u ∈ U :=
    fun x u hu => by
      obtain ⟨a₁, a₂⟩ := abs_lt.1 hu
      obtain ⟨b₁, b₂⟩ := abs_lt.1 (abs_rayPlace_sub_half_lt x)
      exact .inl (.inl ⟨by linarith, by linarith⟩)
  refine ⟨fun x c j t ht => hint _ _ (hdepth _ _ (P.leg_depth x c j t ht)) ?_,
    fun x c z hz => hint _ _ (hdepth _ _ (P.stem_depth x c z hz))
      (hnear x _ (P.stem_place x c z hz)),
    fun k => hint _ _ (by norm_num) (.inr ⟨k, rfl⟩),
    fun d u hd hu => hint d u hd (.inl (.inl
      ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩))⟩
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  · exact hnear x _ (P.leg_place x c _ (.inl rfl) t ht)
  · exact hnear x _ (P.leg_place x c _ (.inr rfl) t ht)
  all_goals exact .inl (.inr (mem_iUnion.2 ⟨(x, c, _), t, ht, rfl⟩))

end LegPicture

end FurtherProofs.Orbifold

end
