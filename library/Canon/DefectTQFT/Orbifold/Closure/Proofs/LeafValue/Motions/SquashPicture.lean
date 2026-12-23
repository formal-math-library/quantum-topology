/-
The picture of two layers on their runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunChoice
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunSides
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunTransport
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunVerticals

/-!
# The squash onto the runs

The data of the squash can be chosen for a picture with straightened crossings, and their motion
carries it to the picture of two layers pressed onto stairs.

## Main results

* `FurtherProofs.Orbifold.RunSetting.nonempty_squashedPicture`: the picture after the squash.
* `FurtherProofs.Orbifold.eventually_exists_squashed`: the squash.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

namespace RunSetting

section Times

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon} (S : RunSetting P)

/-- **The times of the cuts and of the runs in order**, inside the times that are described. -/
theorem times :
    S.cutTime 0 < P.p - S.δ ∧ P.lev < S.cutTime 0 ∧
      (∀ i, S.cutTime i < S.low i ∧ S.low i < S.high i ∧ S.high i < P.fin) ∧
      S.high 0 < S.cutTime 1 := by
  have h₁ := S.δ_pos
  have h₂ := S.lev_lt
  have h₃ := P.p_lt
  have h₄ := S.lt_fin
  refine ⟨by simp [cutTime]; linarith, by simp [cutTime]; linarith, fun i => ?_,
    by simp [cutTime, high]; linarith⟩
  fin_cases i <;> simp [cutTime, low, high] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

end Times

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C} {P : StraightenedPicture E.figure T sl R N coupon}

/-- **The picture after the squash.** -/
theorem nonempty_squashedPicture {S : RunSetting P} (hS : S.IsRunScale) :
    Nonempty (SquashedPicture (E.figure.map S.move) T sl R N coupon) := by
  obtain ⟨stem, hshow, htop, hlev, hplace, hcov⟩ := S.exists_stems
  obtain ⟨hcut, hcut', htimes, hhigh⟩ := S.times
  have hr := P.room_lt
  have hr0 := P.room_pos
  exact ⟨{
    gap := P.gap
    room := P.room
    first := S.first
    last := S.last
    gap_pos := hr0.trans hr
    gap_sep := P.gap_sep
    room_pos := hr0
    room_lt := hr
    first_lt := S.profile.first_lt
    lt_last := S.profile.lt_last
    lev := P.lev
    fin := P.fin
    η := P.η
    cutTime := S.cutTime
    low := S.low
    high := S.high
    reach := S.reach
    scale_lt_reach := by
      obtain ⟨s, hs⟩ := S.profile.attained
      have h0 : 0 ≤ S.bound := (abs_nonneg _).trans hs.le
      simp only [RunSetting.reach]
      linarith
    η_pos := P.η_pos
    lev_pos := P.lev_pos
    lev_lt := hcut'
    fin_lt := P.fin_lt
    times := htimes
    high_lt := hhigh
    leg := S.leg
    leg_continuous := fun x c j t ht =>
      (S.leg_hasDerivAt x c j ht).continuousAt.continuousWithinAt
    leg_shows := S.leg_shows
    stem := stem
    stem_shows := hshow
    stem_top := htop
    lev_lt_top := hlev
    stem_place := hplace
    stem_inner := fun x c j hj => stem_inner hS x c j hj
    slot := P.slot
    slot_shows := S.slot_shows
    slot_eq := P.slot_eq
    endLine := P.endLine
    end_shows := S.end_shows
    end_place := P.end_place
    end_join := S.end_join
    slot_join := P.slot_join
    box := S.box
    box_mem := fun x c => box_mem hS x c
    vertical_place := fun x c j hj t ht => by
      rw [S.leg_place x c j ht]
      exact P.strand_place x c j hj t ht
    leg_depth := fun x c j => leg_depth hS x c j
    vertical_straight := fun x c j hj hb => vertical_straight x c j hj hb
    vertical_bent := fun x c j hj hb => vertical_bent hS x c j hj hb
    leg_left := fun x c j j' hj hj' => leg_left hS x c j j' hj hj'
    side_climbs := fun x c out hx => side_climbs x c hS out hx
    side_time := S.side_time
    side_join := S.side_join
    side_start := S.side_start
    rim_shape := fun x c out hx => rim_shape x c hS out hx
    rim_meet := S.rim_meet
    covered := hcov
    coupons := S.coupons
    core_rim := S.core_rim
    core := S.core }⟩

end RunSetting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The squash onto the levels with the coupons at the middle depth**, for a small width, any
bound of the turns and then small coupons. -/
theorem eventually_exists_squashed (g : ℕ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ m : ℝ, 0 < m → m ≤ w → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ (hθ : TensorCat.IsRibbon θ) {A : Boundary C} (hA : A.IsCentred) (E : Diagram A A)
        {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
        {coupon : RegionIndex g → Bool → Arrow C}
        (P : StraightenedPicture E.figure T sl R N coupon),
        P.room = w → P.m = m → (∀ x, P.lam x ≤ e) →
      ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
        Nonempty (SquashedPicture E'.figure T sl R N coupon) := by
  filter_upwards [eventually_exists_runSetting (C := C) g] with w hw m hm hmw
  filter_upwards [hw m hm hmw] with e he hθ A hA E T sl R N coupon P hr hPm hlam
  obtain ⟨S, hS⟩ := he E P hr hPm hlam
  obtain ⟨E', hval, hfig⟩ := RunSetting.exists_moved hθ hA S
  exact ⟨E', hval, hfig ▸ RunSetting.nonempty_squashedPicture hS⟩

end FurtherProofs.Orbifold

end
