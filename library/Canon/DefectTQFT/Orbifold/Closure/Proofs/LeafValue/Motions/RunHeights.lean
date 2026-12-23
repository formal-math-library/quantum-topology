/-
The heights of the legs on the runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunSetting
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunSigns

/-!
# The heights of the legs on the runs

After the squash a leg has the place it had, and its time is the level of its layer there and a
small multiple of its old time.  Over the plateau of its strand it is counted from the level of
the strand: then it is an increasing function of the level of the crossing, the level itself where
that is small.

## Main definitions

* `FurtherProofs.Orbifold.RunSetting.height`: the time of a leg on its sheet after the squash.
* `FurtherProofs.Orbifold.RunSetting.scaled`: it counted from the level of the strand.
* `FurtherProofs.Orbifold.RunSetting.readLevel`: that as a function of the level of the crossing.

## Main results

* `FurtherProofs.Orbifold.RunSetting.exists_deriv_height`: the velocity of the height.
* `FurtherProofs.Orbifold.RunSetting.scaled_eq`: the height about the strand.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon}

/-- The components of a velocity. -/
theorem hasDerivAt_place_time {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) (c : Bool) :
    HasDerivAt (fun s => (γ s).2.1) v.2.1 t ∧
      HasDerivAt (fun s => sheetTime c (γ s).2.2) (outward c * v.2.2) t :=
  ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h,
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt t h |>.sub_const _).const_mul _⟩

/-- A time is given by its sheet time. -/
theorem half_add_sheetTime (c : Bool) (z : ℝ) : 1 / 2 + outward c * sheetTime c z = z := by
  cases c <;> simp [sheetTime, outward]

namespace RunSetting

variable (S : RunSetting P)

/-- **The time of a leg on its sheet after the squash.** -/
def height (x : RegionIndex g) (c : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  sheetTime c (S.leg x c j t).2.2

/-- The level of the strand of a triangle. -/
def centreLevel (x : RegionIndex g) : ℝ :=
  bandLevel P.p P.q (layerOf x) (S.φ (layerOf x)) (rayPlace (.inl x))

/-- **The height counted from the level of the strand**, rising towards the middle time. -/
def scaled (x : RegionIndex g) (c : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  (S.centreLevel x - S.height x c j t) / (S.ε * (P.q - P.p))

/-- The height over the strand of a point at a level of the crossing, counted the same way. -/
def readLevel (x : RegionIndex g) (c : Bool) (z : ℝ) : ℝ :=
  (S.centreLevel x - sheetTime c (S.move ((crossingCentre x).1, rayPlace (.inl x),
    1 / 2 + outward c * P.level c z)).2.2) / (S.ε * (P.q - P.p))

/-- The unit of the scaled heights is positive. -/
theorem unit_pos : 0 < S.ε * (P.q - P.p) :=
  mul_pos S.ε_pos (sub_pos.2 P.p_lt)

/-- The place is kept. -/
theorem leg_place (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (S.leg x c j t).2.1 = P.across x c j t :=
  (S.run.place (layerOf x) _ (S.leg_box x c j ht)).1

/-- The legs after the squash are differentiable. -/
theorem leg_hasDerivAt (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (S.leg x c j)
      (fderiv ℝ S.move (P.leg x c j t) (deriv (P.leg x c j) t)) t :=
  ((S.run.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (P.leg_differentiable x c j t ht).hasDerivAt)

/-- **The velocity after the squash**: that across is kept, that of the height is a positive
multiple of the old one and a multiple of the slope of the profile. -/
theorem exists_deriv_height (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (S.leg x c j) t).2.1 = deriv (P.across x c j) t ∧
      (deriv (S.leg x c j) t).2.2 = outward c * deriv (S.height x c j) t ∧
      DifferentiableAt ℝ (S.height x c j) t ∧
      ∃ D χ : ℝ, 0 < D ∧ deriv (S.height x c j) t = D * deriv (P.sheet x c j) t +
        χ * deriv (S.φ (layerOf x)) (P.across x c j t) * deriv (P.across x c j) t := by
  obtain ⟨D, χ, hD, hv⟩ := S.run.rate (layerOf x) _ (S.leg_box x c j ht)
  have hL := S.leg_hasDerivAt x c j ht
  obtain ⟨-, h₂⟩ := hasDerivAt_place_time hL c
  obtain ⟨g₁, g₂⟩ := hasDerivAt_place_time (P.leg_differentiable x c j t ht).hasDerivAt c
  have hc : outward c * outward c = 1 := by cases c <;> simp [outward]
  rw [hL.deriv, show deriv (S.height x c j) t = _ from h₂.deriv,
    show deriv (P.across x c j) t = _ from g₁.deriv,
    show deriv (P.sheet x c j) t = _ from g₂.deriv]
  have hv' := hv (deriv (P.leg x c j) t)
  simp only [Prod.ext_iff] at hv'
  refine ⟨hv'.1, ?_, h₂.differentiableAt, D, outward c * χ, hD, ?_⟩
  · rw [← mul_assoc, hc, one_mul]
  · rw [show (fderiv ℝ S.move (P.leg x c j t) (deriv (P.leg x c j) t)).2.2 = _ from hv'.2]
    simp only [StraightenedPicture.across]
    ring

/-- In the band the height is the level and a small multiple of the old time. -/
theorem height_band (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hT : P.sheet x c j t ∈ Icc P.p P.q) :
    S.height x c j t = P.p + (P.q - P.p) * ![1 / 4, 3 / 4] (layerOf x) -
        S.ε * ((P.p + P.q) / 2) +
        ((P.q - P.p) / 10 * S.φ (layerOf x) (P.across x c j t) + S.ε * P.sheet x c j t) ∧
      deriv (S.height x c j) t = deriv (fun s => (P.q - P.p) / 10 *
        S.φ (layerOf x) (P.across x c j s) + S.ε * P.sheet x c j s) t := by
  constructor
  · rw [height, leg, Function.comp_apply,
      show S.move = S.motion 1 from rfl,
      S.run.level (layerOf x) c _ (S.leg_box x c j ht) hT, bandLevel]
    simp only [StraightenedPicture.sheet, StraightenedPicture.across]
    ring
  · obtain ⟨g₁, g₂⟩ := hasDerivAt_place_time (P.leg_differentiable x c j t ht).hasDerivAt c
    rw [(hasDerivAt_level_add (S.profile.smooth (layerOf x))
      (show DifferentiableAt ℝ (P.across x c j) t from g₁.differentiableAt)
      (show DifferentiableAt ℝ (P.sheet x c j) t from g₂.differentiableAt)).deriv,
      show deriv (P.across x c j) t = _ from g₁.deriv,
      show deriv (P.sheet x c j) t = _ from g₂.deriv,
      show deriv (S.height x c j) t = _ from
        (hasDerivAt_place_time (S.leg_hasDerivAt x c j ht) c).2.deriv,
      show S.move = S.motion 1 from rfl,
      S.run.slope (layerOf x) c _ (S.leg_box x c j ht) hT]
    have hc : outward c * outward c = 1 := by cases c <;> simp [outward]
    simp only [StraightenedPicture.across]
    linear_combination ((P.q - P.p) / 10 * deriv (S.φ (layerOf x)) (P.leg x c j t).2.1 *
      (deriv (P.leg x c j) t).2.1) * hc

/-- The profile is constant about a strand of the layer. -/
theorem flat_about (x : RegionIndex g) {v : ℝ} (hv : |v - rayPlace (.inl x)| ≤ 3 / 2 * P.room) :
    (∀ w ∈ uIcc (rayPlace (.inl x)) v, deriv (S.φ (layerOf x)) w = 0) ∧
      S.φ (layerOf x) v = S.φ (layerOf x) (rayPlace (.inl x)) := by
  have hsub : ∀ w ∈ uIcc (rayPlace (.inl x)) v, deriv (S.φ (layerOf x)) w = 0 := fun w hw =>
    S.profile.flat x w ((abs_sub_left_of_mem_uIcc hw).trans hv)
  refine ⟨hsub, ?_⟩
  rcases le_total (rayPlace (.inl x)) v with h | h
  · exact constant_of_has_deriv_right_zero (S.profile.smooth _).continuous.continuousOn
      (fun w hw => hsub w (by rw [uIcc_of_le h]; exact Ico_subset_Icc_self hw) ▸
        ((S.profile.smooth _).differentiable (by simp) w).hasDerivAt.hasDerivWithinAt) v
      (right_mem_Icc.2 h)
  · exact (constant_of_has_deriv_right_zero (S.profile.smooth _).continuous.continuousOn
      (fun w hw => hsub w (by rw [uIcc_of_ge h]; exact Ico_subset_Icc_self hw) ▸
        ((S.profile.smooth _).differentiable (by simp) w).hasDerivAt.hasDerivWithinAt) _
      (right_mem_Icc.2 h)).symm

/-- **About its strand the velocity of the height is a positive multiple of the old one.** -/
theorem deriv_height_flat (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : |P.across x c j t - rayPlace (.inl x)| ≤ 3 / 2 * P.room) :
    ∃ D : ℝ, 0 < D ∧ deriv (S.height x c j) t = D * deriv (P.sheet x c j) t := by
  obtain ⟨-, -, -, D, χ, hD, e⟩ := S.exists_deriv_height x c j ht
  refine ⟨D, hD, ?_⟩
  rw [e, (S.flat_about x hu).1 _ right_mem_uIcc]
  ring

/-- **The reading of a level increases and keeps a small level.** -/
theorem readLevel_mono (x : RegionIndex g) (c : Bool) :
    StrictMonoOn (S.readLevel x c) (Icc (-(1 / 4)) (1 / 12)) ∧
      ∀ z ∈ Icc (-(1 / 24) : ℝ) (1 / 24), S.readLevel x c z = z := by
  have hbox := S.centre_box x
  refine ⟨fun a ha b hb hab => ?_, fun z hz => ?_⟩
  · have hanti : P.level c b < P.level c a :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun z hz => (P.level_smooth c z hz).continuousAt.continuousWithinAt)
        (fun z hz => P.level_deriv c z (interior_subset hz)) ha hb hab
    have hmono : StrictMono fun z => sheetTime c (S.move ((crossingCentre x).1,
        rayPlace (.inl x), 1 / 2 + outward c * z)).2.2 := strictMono_of_deriv_pos fun z => by
      obtain ⟨D, χ, hD, hv⟩ := S.run.rate (layerOf x)
        ((crossingCentre x).1, rayPlace (.inl x), 1 / 2 + outward c * z) hbox
      have hline := (hasDerivAt_const z (crossingCentre x).1).prodMk
        ((hasDerivAt_const z (rayPlace (.inl x))).prodMk
          (((hasDerivAt_id' z).const_mul (outward c)).const_add (1 / 2)))
      have h : HasDerivAt (fun z => sheetTime c (S.move ((crossingCentre x).1,
          rayPlace (.inl x), 1 / 2 + outward c * z)).2.2) _ z := (hasDerivAt_place_time
        ((S.run.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z hline) c).2
      rw [h.deriv, congrArg Prod.snd (hv _)]
      cases c <;> simp [outward, hD]
    rw [readLevel, readLevel, div_lt_div_iff_of_pos_right S.unit_pos]
    linarith [hmono hanti]
  · have hd := sub_pos.2 P.p_lt
    have hmem : sheetTime c (1 / 2 + outward c * P.level c z) ∈ Icc P.p P.q := by
      rw [sheetTime_half_add, P.level_eq c z hz]
      constructor <;> nlinarith [hz.1, hz.2]
    rw [readLevel, show S.move = S.motion 1 from rfl,
      S.run.level (layerOf x) c
        ((crossingCentre x).1, rayPlace (.inl x), 1 / 2 + outward c * P.level c z) hbox hmem,
      sheetTime_half_add, P.level_eq c z hz, centreLevel,
      div_eq_iff S.unit_pos.ne']
    ring

/-- **About its strand the scaled height is the reading of the level of the crossing.** -/
theorem scaled_eq (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hu : |P.across x c j t - rayPlace (.inl x)| ≤ 3 / 2 * P.room) :
    S.scaled x c j t =
      S.readLevel x c (crossingLevel x P.G (P.twist x) P.K j t) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  have e := (P.leg_across x c j t ht).self_of_nhds
  simp only at e
  have hU : |crossingAcross x P.G (P.twist x) j t| ≤ 2 * P.room := by
    rw [StraightenedPicture.across, e, add_sub_cancel_left] at hu
    linarith [P.room_pos]
  have hev := (P.leg_level x c j t ht hU).2.self_of_nhds
  simp only at hev
  rw [scaled, readLevel, height, leg, Function.comp_apply, ← hev, half_add_sheetTime,
    show S.move = S.motion 1 from rfl,
    S.run.flat (layerOf x) ((crossingCentre x).1, rayPlace (.inl x), (P.leg x c j t).2.2)
      (P.leg x c j t) (S.centre_box x) (S.leg_box x c j ht') rfl (S.flat_about x hu).1]

end RunSetting

end FurtherProofs.Orbifold

end
