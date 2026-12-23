/-
The legs of a picture moved by the straightening.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.MovedPaths
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightMotion
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightPlaces

/-!
# Moved legs

Up to its tip a moved leg is the leg on the moved screen with the stagger, read by the straightened
time of its sheet; so it has the shape of its crossing.  Beyond the tip a side has left the centres
and a leg at the strand the levels, so there the depth and the place are kept.

## Main definitions

* `FurtherProofs.Orbifold.LegPicture.IsStraightenable`: what the motion asks of a picture.

## Main results

* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.moved_near`: a moved leg up to its tip.
* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.level_moved`: its time about the strand.
* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.shows_moved`: it is still shown.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open TangleB (spaceEquiv)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- A differential that carries one keeper of the viewer to another keeps it. -/
theorem keepsViewer_of_comp {L A B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hA : KeepsViewer A)
    (hB : KeepsViewer B) (e : ∀ v, L (A v) = B v) : KeepsViewer L := by
  have hA1 : A (1, 0, 0) = (A (1, 0, 0)).1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    refine Prod.ext (by simp) ?_
    rw [hA.axis]
    simp only [smul_eq_mul, Prod.smul_mk, mul_zero]
    rfl
  have h := e (1, 0, 0)
  rw [hA1, map_smul] at h
  have hsurj : Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA.injective
  refine ⟨?_, ?_, fun a b hab => ?_⟩
  · have h₂ := congrArg Prod.snd h
    rw [Prod.smul_snd, hB.axis] at h₂
    exact (smul_eq_zero.1 h₂).resolve_left hA.pos.ne'
  · have h₁ := congrArg Prod.fst h
    rw [Prod.smul_fst, smul_eq_mul] at h₁
    exact (pos_iff_pos_of_mul_pos (h₁ ▸ hB.pos)).1 hA.pos
  · obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    rw [e, e] at hab
    rw [hB.injective hab]

/-- The point over a point of the screen keeps the viewer. -/
theorem keepsViewer_sheetPlace {τ : ℝ → ℝ} {y : ℝ × ℝ × ℝ} (hτ : DifferentiableAt ℝ τ y.2.2)
    (h : deriv τ y.2.2 ≠ 0) :
    DifferentiableAt ℝ (sheetPlace τ) y ∧ KeepsViewer (fderiv ℝ (sheetPlace τ) y) := by
  have hd : HasFDerivAt (fun z : ℝ × ℝ × ℝ => τ z.2.2) _ y :=
    hτ.hasFDerivAt.comp (g := τ) y ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).snd)
  refine ⟨differentiableAt_fst.prodMk
    ((differentiableAt_fst.comp y differentiableAt_snd).prodMk hd.differentiableAt), ?_⟩
  exact keepsViewer_heightMap hd.differentiableAt (by simp [hd.fderiv])
    (by simpa [hd.fderiv] using h)

/-- A point at the depth of one layer is apart from the centres of the other. -/
theorem lt_abs_sub_crossingCentre {g : ℕ} {w : ℝ} (hw : w ≤ 1 / 50) {x x' : RegionIndex g}
    (hne : layerOf x' ≠ layerOf x) {d : ℝ}
    (hd : layerSide (layerOf x) * (1 / 2 - d) ∈ Icc (1 / 32 : ℝ) (1 / 10)) :
    w < |d - (crossingCentre x').1| := by
  obtain ⟨h₁, h₂⟩ := hd
  simp only [layerOf, crossingCentre] at *
  generalize regionAbove x = a at *
  generalize regionAbove x' = b at *
  cases a <;> cases b <;> simp [layerSide, outward] at hne h₁ h₂ ⊢ <;> rw [lt_abs] <;>
    first | (left; linarith) | (right; linarith)

/-- A depth of a layer is near the middle. -/
theorem abs_depth_lt {i : Fin 2} {d : ℝ}
    (h : layerSide i * (1 / 2 - d) ∈ Icc (1 / 32 : ℝ) (1 / 10)) : |d - 1 / 2| < 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := h
  fin_cases i <;> simp [layerSide] at h₁ h₂ <;> rw [abs_lt] <;> constructor <;> linarith

/-- The side of the picture from the side of a layer. -/
theorem side_beq (out l : Bool) : ((out == l) == l) = out := by
  cases out <;> cases l <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}

namespace LegPicture

/-- **What the straightening asks of a picture**: small widths, the shapes of the crossings, legs
on the screen, and room in the set `Q` of places. -/
structure IsStraightenable (P : LegPicture D.figure T sl R N coupon) (m : ℝ)
    (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Q : Set (ℝ × ℝ)) : Prop where
  width : P.room ≤ 1 / 50
  slope : ∀ x : RegionIndex g, |staggerSlope x P.K| * (2 * P.room) ≤ 1 / 50
  apart : ∀ (x : RegionIndex g) (s : RegionStrand g), s ≠ .inl x →
    5 * P.room < |rayPlace s - rayPlace (.inl x)|
  reach : 4 * P.room < straightScale (g + 2) / 15
  shape : ∀ x, IsCrossingShape x P.K P.room m (P.lam x) G (P.twist x)
  screen : ∀ x j, ∀ t ∈ Icc (0 : ℝ) 1,
    |(layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.1| <
        1 + outward (regionAbove x) *
          (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).1 ∧
      (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 ∈
        Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      (j = freshLeg x →
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 ≤ 1 / 100)
  ends : ∀ x j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (19 / 20 : ℝ) 1,
    (screenPoint x id (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t)))).2.1 =
        rayPlace (.inl x) ∧
      (j = oldLeg x → 1 / 24 <
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2) ∧
      (j = freshLeg x →
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))).2.2 < -(1 / 24))
  small : ∀ x p, ‖spaceEquiv p‖ ≤ 17 / 40 →
    ‖layerScreen (regionAbove x) (P.twist x p)‖ < 1 / 100
  places : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1,
    ((P.leg x c j t).1, (P.leg x c j t).2.1) ∈ interior Q
  stems : ∀ x c z, sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) →
    ((P.stem x c z).1, (P.stem x c z).2.1) ∈ interior Q
  slots : ∀ k : Fin g, ((1 / 2 : ℝ), rayPlace (.inr k)) ∈ interior Q
  fits : ∀ x : RegionIndex g, |raySlope x| * P.lam x ≤ P.room ∧
    |straightScale (g + 2) * (Model.slitDir.im / 20)| * P.lam x ≤ P.room
  centre : ∀ d u : ℝ, |d - 1 / 2| < 1 / 4 → |u - 1 / 2| ≤ 1 / 3 → (d, u) ∈ interior Q

/-- A point of a turned leg up to its tip lies over its point of the screen. -/
theorem leg_screen (P : LegPicture D.figure T sl R N coupon) (x : RegionIndex g) (c : Bool)
    (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    P.leg x c j t = sheetPlace (P.time c)
      (screenPoint x id (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t)))) :=
  (P.leg_eq x c j t ht).self_of_nhds

namespace IsStraightenable

variable {P : LegPicture D.figure T sl R N coupon} {m : ℝ} {Q : Set (ℝ × ℝ)}
  {G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ}
  (hP : IsStraightenable P m G Q)
  (H : IsStraightening g P.K P.room P.p P.q P.time Q G S M γ)
include hP H

omit hP in
/-- The straightened time falls as the time of the screen grows. -/
theorem straightLevel_deriv (c : Bool) {W : ℝ} (hW : W ∈ Icc (-(1 / 4) : ℝ) (1 / 12)) :
    ContDiffAt ℝ ∞ (straightLevel P.time γ c) W ∧ deriv (straightLevel P.time γ c) W < 0 := by
  have ht := P.time_smooth c W hW
  refine ⟨contDiffAt_const.mul (((H.gamma_smooth.contDiffAt).comp W ht).sub contDiffAt_const), ?_⟩
  have hd : HasDerivAt (straightLevel P.time γ c)
      (outward c * (deriv γ (P.time c W) * deriv (P.time c) W)) W :=
    (((H.gamma_smooth.differentiable (by simp) _).hasDerivAt.comp W
      (ht.differentiableAt (by simp)).hasDerivAt).sub_const _).const_mul _
  rw [hd.deriv, mul_left_comm]
  exact mul_neg_of_pos_of_neg (H.gamma_pos _) (P.time_deriv c W hW)

omit hP in
theorem straightLevel_anti (c : Bool) :
    StrictAntiOn (straightLevel P.time γ c) (Icc (-(1 / 4)) (1 / 12)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hW => (straightLevel_deriv H c hW).1.continuousAt.continuousWithinAt) fun W hW => by
      rw [interior_Icc] at hW
      exact (straightLevel_deriv H c (Ioo_subset_Icc_self hW)).2

omit hP in
theorem straightLevel_eq (c : Bool) {W : ℝ} (hW : W ∈ Icc (-(1 / 24) : ℝ) (1 / 24)) :
    straightLevel P.time γ c W = (P.p + P.q) / 2 - (P.q - P.p) * W := by
  rw [straightLevel, H.gamma_band c W hW, sheetTime_bandAffine]

/-! ### Up to the tip -/

/-- Its depth and time. -/
theorem path_range (x : RegionIndex g) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    layerSide (layerOf x) * (1 / 2 - (crossingPath x G (P.twist x) j t).1) ∈
        Icc (1 / 32 : ℝ) (1 / 10) ∧
      |(crossingPath x G (P.twist x) j t).1 - 1 / 2| < 1 / 4 ∧
      (crossingPath x G (P.twist x) j t).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      (S (crossingPath x G (P.twist x) j t)).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := by
  have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  have hd := P.leg_depth x true j t h1
  rw [P.leg_screen x true j ht] at hd
  have hW := (hP.screen x j t h1).2.1
  change layerSide (layerOf x) * (1 / 2 - (screenPoint x id
    (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t)))).1) ∈ _ at hd
  have hd' := H.germ_depth hP.width hd
  have hr := H.germ_range hP.width (y := screenPoint x id
    (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t)))) hW
  exact ⟨hd', abs_depth_lt hd', hr, H.stagger_range _ hr⟩

/-- **The moved map of a crossing.** -/
theorem moved_map (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    (fun p => M (screenPoint x (P.time c) (layerScreen (regionAbove x) (P.twist x p))))
      =ᶠ[𝓝 (DualModel.leg j t)] fun p =>
        sheetPlace (fun W => γ (P.time c W)) (S (crossingMap x G (P.twist x) p)) := by
  have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  obtain ⟨hden, hW, -⟩ := hP.screen x j t h1
  have hq := hP.places x c j t h1
  rw [P.leg_screen x c j ht] at hq
  have hpos := (P.lev_pos.trans P.lev_lt).trans (P.leg_time_pos hP.screen x c j ht)
  rw [P.leg_time_screen x c j ht] at hpos
  exact (((contDiffAt_screenPoint x hden).continuousAt.comp
    (f := fun p => layerScreen (regionAbove x) (P.twist x p))
    ((layerScreen (regionAbove x)).continuous.comp
      (P.isTwist x).contDiff.continuous).continuousAt).eventually
        (H.screen c _ hq hW hpos) : _)

/-- **A moved leg up to its tip.** -/
theorem moved_near (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    (fun s => M (P.leg x c j s)) =ᶠ[𝓝 t] fun s =>
      sheetPlace (fun W => γ (P.time c W)) (S (crossingPath x G (P.twist x) j s)) := by
  filter_upwards [P.leg_eq x c j t ht, ((DualModel.contDiff_leg j).continuous.tendsto t).eventually
    (hP.moved_map H x c j ht)] with s hs hs'
  rw [hs]
  exact hs'

/-- The depth and the place of a moved leg up to its tip are those on the moved screen. -/
theorem moved_place (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    layerSide (layerOf x) * (1 / 2 - (M (P.leg x c j t)).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      (fun s => (M (P.leg x c j s)).2.1) =ᶠ[𝓝 t]
        fun s => rayPlace (.inl x) + crossingAcross x G (P.twist x) j s := by
  refine ⟨?_, ?_⟩
  · rw [show M (P.leg x c j t) = _ from (hP.moved_near H x c j ht).self_of_nhds]
    simp only [sheetPlace, (H.stagger_keeps _).1]
    exact (hP.path_range H x j ht).1
  · filter_upwards [hP.moved_near H x c j ht] with s hs
    rw [hs]
    simp only [sheetPlace, (H.stagger_keeps _).2.1, crossingAcross]
    ring

/-- The level of a crossing near its strand, by the stagger. -/
theorem stagger_level (x : RegionIndex g) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hU : |crossingAcross x G (P.twist x) j t| ≤ 2 * P.room) :
    crossingLevel x G (P.twist x) P.K j t ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      (fun s => (S (crossingPath x G (P.twist x) j s)).2.2) =ᶠ[𝓝 t]
        fun s => crossingLevel x G (P.twist x) P.K j s := by
  have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  obtain ⟨-, hd, hv, -⟩ := hP.path_range H x j ht
  have hc : ContinuousAt (crossingPath x G (P.twist x) j) t :=
    ((hP.shape x).contDiffAt j t h1).continuousAt
  have hnear : ∀ᶠ s in 𝓝 t, |(crossingPath x G (P.twist x) j s).1 - 1 / 2| ≤ 1 / 4 ∧
      |(crossingPath x G (P.twist x) j s).2.1 - rayPlace (.inl x)| ≤ 3 * P.room :=
    ((hc.fst.sub continuousAt_const).abs.eventually (eventually_le_nhds hd)).and
      ((hc.snd.fst.sub continuousAt_const).abs.eventually (eventually_le_nhds
        (lt_of_le_of_lt hU (by linarith [P.room_pos]))))
  by_cases hsmall : |(crossingPath x G (P.twist x) j t).2.2| < 1 / 48
  · refine ⟨?_, ?_⟩
    · have hk := abs_mul (staggerSlope x P.K) (crossingAcross x G (P.twist x) j t)
      have hb := (mul_le_mul_of_nonneg_left hU (abs_nonneg (staggerSlope x P.K))).trans
        (hP.slope x)
      rw [← hk] at hb
      obtain ⟨a₁, a₂⟩ := abs_le.1 hb
      obtain ⟨b₁, b₂⟩ := abs_lt.1 hsmall
      simp only [crossingLevel, mem_Icc]
      constructor <;> linarith
    · filter_upwards [hnear, hc.snd.snd.abs.eventually (eventually_le_nhds hsmall)] with s hs hs'
      rw [H.stagger_eq x _ hs.1 hs.2 hs']
      rfl
  · -- far in time only a leg at the strand is within two widths, and it is on the strand
    rw [not_lt] at hsmall
    have hvert : j = oldLeg x ∨ j = freshLeg x := by
      rcases crossingLeg_cases x j with h | h | rfl | rfl
      · exact .inl h
      · exact .inr h
      all_goals exact absurd ((hP.shape x).side_level _ t h1 hU).1 hsmall.not_gt
    have ht0 : 0 < t := by
      by_contra h0
      have e : t = 0 := le_antisymm (not_lt.1 h0) ht.1
      subst e
      refine hsmall.not_gt ?_
      have hn : ‖spaceEquiv (DualModel.leg j 0)‖ ≤ 17 / 40 :=
        (norm_leg_lt j le_rfl (by simp [legDistance]; norm_num)).le
      have hs := hP.small x _ hn
      rw [crossingPath, ((hP.shape x).coupon _ hn).self_of_nhds]
      simp only [Prod.snd_add, crossingCentre, zero_add, crossingLinear_apply]
      exact ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (hs.trans (by norm_num))
    obtain ⟨-, hzero⟩ := (hP.shape x).vertical j hvert t h1
    refine ⟨by rwa [crossingLevel, (hzero hsmall).1, mul_zero, sub_zero], ?_⟩
    have hI : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 :=
      eventually_of_mem (Ioo_mem_nhds ht0 (ht.2.trans_lt P.tip_mem.2)) fun s hs =>
        Ioo_subset_Icc_self hs
    filter_upwards [hnear, hI] with s hs hs'
    rcases le_total |(crossingPath x G (P.twist x) j s).2.2| (1 / 48) with h | h
    · rw [H.stagger_eq x _ hs.1 hs.2 h]
      rfl
    · have hz := (((hP.shape x).vertical j hvert s hs').2 h).1
      rw [H.stagger_centre _ ⟨x, sub_eq_zero.1 hz⟩, crossingLevel, hz, mul_zero, sub_zero]

/-- **Near its strand the time of a moved leg is that of the level.** -/
theorem level_moved (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hU : |crossingAcross x G (P.twist x) j t| ≤ 2 * P.room) :
    crossingLevel x G (P.twist x) P.K j t ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      (fun s => sheetTime c (M (P.leg x c j s)).2.2) =ᶠ[𝓝 t]
        fun s => straightLevel P.time γ c (crossingLevel x G (P.twist x) P.K j s) := by
  obtain ⟨hr, he⟩ := hP.stagger_level H x j ht hU
  refine ⟨hr, ?_⟩
  filter_upwards [hP.moved_near H x c j ht, he] with s hs hs'
  rw [hs]
  simp only [sheetPlace, straightLevel, hs']

/-- A moved leg is smooth up to its tip. -/
theorem contDiffAt_moved (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) : ContDiffAt ℝ ∞ (fun s => M (P.leg x c j s)) t :=
  H.smooth.contDiffAt.comp t (P.leg_contDiffAt hP.screen x c j ht)

omit H in
/-- At the tip a leg at the strand is on it, with the time of its screen. -/
theorem strand_end (x : RegionIndex g) (j : Fin 4) (hj : j = oldLeg x ∨ j = freshLeg x) :
    (j = oldLeg x → 1 / 24 <
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j P.tip))).2.2) ∧
      (j = freshLeg x →
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j P.tip))).2.2 < -(1 / 24)) :=
  (hP.ends x j hj P.tip ⟨P.tip_mem.1, P.tip_mem.2.le⟩).2

/-- **At the tips the strands have left the levels.** -/
theorem strand_tip_level (x : RegionIndex g) :
    1 / 24 < crossingLevel x G (P.twist x) P.K (oldLeg x) P.tip ∧
      crossingLevel x G (P.twist x) P.K (freshLeg x) P.tip < -(1 / 24) := by
  have key : ∀ j, j = oldLeg x ∨ j = freshLeg x →
      crossingLevel x G (P.twist x) P.K j P.tip =
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j P.tip))).2.2 := by
    intro j hj
    obtain ⟨e, h₁, h₂⟩ := hP.ends x j hj P.tip ⟨P.tip_mem.1, P.tip_mem.2.le⟩
    set z := screenPoint x id (layerScreen (regionAbove x) (P.twist x (DualModel.leg j P.tip)))
    have hbig : 1 / 24 < |z.2.2| := by
      rcases hj with rfl | rfl
      · exact (h₁ rfl).trans_le (le_abs_self _)
      · exact lt_of_lt_of_le (lt_neg.2 (h₂ rfl)) (neg_le_abs _)
    have hG : G z = z := (H.germ_rest z (.inl fun hm => by
      obtain ⟨x', hx'⟩ := mem_iUnion.1 hm
      have h := ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (mem_ball_iff_norm.1 hx')
      simp only [Prod.snd_sub, crossingCentre, sub_zero, Real.norm_eq_abs] at h
      linarith [hP.width])).self_of_nhds
    have hpath : crossingPath x G (P.twist x) j P.tip = z := hG
    rw [crossingLevel, crossingAcross, hpath, show z.2.1 = rayPlace (.inl x) from e, sub_self,
      mul_zero, sub_zero]
    rfl
  exact ⟨key _ (.inl rfl) ▸ (hP.strand_end x _ (.inl rfl)).1 rfl,
    key _ (.inr rfl) ▸ (hP.strand_end x _ (.inr rfl)).2 rfl⟩

/-! ### Beyond the tip -/

/-- Beyond its tip a leg at the strand is off the levels. -/
theorem strand_far (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc P.tip 1) :
    ∀ c' v, γ (P.leg x c j t).2.2 = bandAffine P.p P.q c' v → 1 / 25 < |v| := by
  have htip : P.tip ∈ Icc 0 P.tip :=
    ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans P.tip_mem.1, le_rfl⟩
  have hW := (hP.screen x j P.tip ⟨htip.1, P.tip_mem.2.le⟩).2.1
  have hlev : ∀ W : ℝ, W = 1 / 24 ∨ W = -(1 / 24) → W ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      W ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := by
    rintro W (rfl | rfl) <;> norm_num
  have e := P.leg_time_screen x c j htip
  rcases hj with rfl | rfl
  · refine H.far_of_sheet (c := c) ?_ (.inl ?_)
    · exact (P.lev_pos.trans (P.lev_lt_top x c)).trans_le
        (P.fall_antitone x c _ (P.old_falls x c) ht (right_mem_Icc.2 P.tip_mem.2.le) ht.2)
    · refine lt_of_le_of_lt (H.sheet_gamma_le.2 (P.fall_antitone x c _ (P.old_falls x c)
        (left_mem_Icc.2 P.tip_mem.2.le) ht ht.1)) ?_
      rw [e]
      have := straightLevel_anti H c (hlev _ (.inl rfl)).1 hW ((hP.strand_end x _ (.inl rfl)).1 rfl)
      rw [straightLevel_eq H c (hlev _ (.inl rfl)).2] at this
      simp only [straightLevel] at this
      linarith
  · have hmono := P.fresh_monotone x c (left_mem_Icc.2 P.tip_mem.2.le) ht ht.1
    refine H.far_of_sheet (c := c) ?_ (.inr ?_)
    · exact ((P.lev_pos.trans P.lev_lt).trans (P.leg_time_pos hP.screen x c _ htip)).trans_le hmono
    · refine lt_of_lt_of_le ?_ (H.sheet_gamma_le.2 hmono)
      rw [e]
      have := straightLevel_anti H c hW (hlev _ (.inr rfl)).1 ((hP.strand_end x _ (.inr rfl)).2 rfl)
      rw [straightLevel_eq H c (hlev _ (.inr rfl)).2] at this
      simp only [straightLevel] at this
      linarith

omit H in
/-- Beyond its tip a side is off the centres. -/
theorem side_apart (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc P.tip 1)
    (x' : RegionIndex g) :
    P.room < |(P.leg x c (outLeg x out) t).1 - (crossingCentre x').1| ∨
      P.room < |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x')| := by
  by_cases hx : layerOf x' = layerOf x
  · right
    by_cases he : x' = x
    · subst he
      have h := P.side_own x' c (out == x'.isLeft) t ht
      rw [side_beq] at h
      rw [lt_abs]
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h
      · right
        simp only [outLeg] at h ⊢
        linarith [P.room_pos]
      · left
        simp only [outLeg] at h ⊢
        linarith [P.room_pos]
    · exact lt_trans (by linarith [P.room_pos])
        (P.side_other x c (out == x.isLeft) x' hx he t ht).1
  · exact .inl (lt_abs_sub_crossingCentre hP.width hx
      (P.leg_depth x c _ t ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans (P.tip_mem.1.trans ht.1),
        ht.2⟩))

/-- **Beyond the tip depth and place are kept.** -/
theorem free_tail (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc P.tip 1) :
    (M (P.leg x c j t)).1 = (P.leg x c j t).1 ∧ (M (P.leg x c j t)).2.1 = (P.leg x c j t).2.1 ∧
      KeepsViewer (fderiv ℝ M (P.leg x c j t)) ∧
      (fun s => (M (P.leg x c j s)).2.1) =ᶠ[𝓝 t] fun s => (P.leg x c j s).2.1 := by
  have h1 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans (P.tip_mem.1.trans ht.1), ht.2⟩
  have hd := abs_depth_lt (P.leg_depth x c j t h1)
  have hcont := (P.leg_differentiableAt_of_tip x c j ht).continuousAt
  have hQ : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 (P.leg x c j t), (y.1, y.2.1) ∈ interior Q :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
      (isOpen_interior.mem_nhds (hP.places x c j t h1))
  -- a condition that is open makes the place constant along the leg
  suffices h : ((∀ x' : RegionIndex g, P.room < |(P.leg x c j t).1 - (crossingCentre x').1| ∨
      P.room < |(P.leg x c j t).2.1 - rayPlace (.inl x')|) ∨
      ∀ c' v, γ (P.leg x c j t).2.2 = bandAffine P.p P.q c' v → 1 / 25 < |v|) by
    obtain ⟨a, b, k, hγ⟩ := H.free _ (hP.places x c j t h1) h
    refine ⟨a, b, k hd, ?_⟩
    rcases h with h | h
    · have ho : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 (P.leg x c j t), ∀ x' : RegionIndex g,
          P.room < |y.1 - (crossingCentre x').1| ∨ P.room < |y.2.1 - rayPlace (.inl x')| :=
        eventually_all.2 fun x' => by
          rcases h x' with h' | h'
          · exact ((continuous_fst.sub continuous_const).abs.continuousAt.eventually
              (eventually_gt_nhds h')).mono fun y hy => .inl hy
          · exact ((continuous_snd.fst.sub continuous_const).abs.continuousAt.eventually
              (eventually_gt_nhds h')).mono fun y hy => .inr hy
      filter_upwards [hcont.eventually (hQ.and ho)] with s hs
      exact (H.free _ hs.1 (.inl hs.2)).2.1
    · filter_upwards [hcont.eventually (hγ (.inr h))] with s hs
      rw [hs]
      rfl
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  · exact .inr (hP.strand_far H x c _ (.inl rfl) ht)
  · exact .inr (hP.strand_far H x c _ (.inr rfl) ht)
  all_goals exact .inl (hP.side_apart x c _ ht)

/-- **A leg at the strand or at a rim only changes its time beyond the tip.** -/
theorem tail_time (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc P.tip 1)
    (hj : (j = oldLeg x ∨ j = freshLeg x) ∨ ∃ out, IsRim x out ∧ j = outLeg x out) :
    HasDerivAt (fun s => sheetTime c (M (P.leg x c j s)).2.2)
      (deriv γ (P.leg x c j t).2.2 * (outward c * (deriv (P.leg x c j) t).2.2)) t := by
  have h1 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans (P.tip_mem.1.trans ht.1), ht.2⟩
  have hev : M =ᶠ[𝓝 (P.leg x c j t)] sheetPlace γ := by
    rcases hj with hj | ⟨out, hrim, rfl⟩
    · exact (H.free _ (hP.places x c j t h1) (.inr (hP.strand_far H x c j hj ht))).2.2.2
        (.inr (hP.strand_far H x c j hj ht))
    · refine (H.free _ (hP.places x c _ t h1) (.inl (hP.side_apart x c out ht))).2.2.2
        (.inl fun x' => ?_)
      obtain ⟨-, hfar⟩ := P.side_rim x c (out == x.isLeft) t ht hrim
      have h := hfar (.inl x')
      rw [side_beq] at h
      change _ < outward out * ((P.leg x c (outLeg x out) t).2.1 - 1 / 2) at h
      obtain ⟨a₁, a₂⟩ := abs_le.1 (le_refl |rayPlace (.inl x') - 1 / 2|)
      rw [lt_abs]
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h
      · right
        linarith [hP.reach, P.room_pos, P.room_lt]
      · left
        linarith [hP.reach, P.room_pos, P.room_lt]
  have hd := P.leg_differentiableAt_of_tip x c j ht
  have hT : HasDerivAt (fun s => (P.leg x c j s).2.2) (deriv (P.leg x c j) t).2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine ((((H.gamma_smooth.differentiable (by simp) _).hasDerivAt.comp t hT).sub_const
    (1 / 2)).const_mul (outward c) |>.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [hd.continuousAt.eventually hev] with s hs
  rw [hs]
  rfl

/-! ### Shown -/

/-- The moved map keeps the viewer at a leg point that the map near the centres rests at. -/
theorem keepsViewer_at (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hG : G =ᶠ[𝓝 (screenPoint x id
      (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))))] id) :
    KeepsViewer (fderiv ℝ M (P.leg x c j t)) := by
  have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  set z := screenPoint x id (layerScreen (regionAbove x) (P.twist x (DualModel.leg j t)))
  have hW : z.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := (hP.screen x j t h1).2.1
  have hGz : G z = z := hG.self_of_nhds
  obtain ⟨-, hd, -, hSW⟩ := hP.path_range H x j ht
  rw [show crossingPath x G (P.twist x) j t = z from hGz] at hd hSW
  have hq := hP.places x c j t h1
  have hpos := (P.lev_pos.trans P.lev_lt).trans (P.leg_time_pos hP.screen x c j ht)
  rw [P.leg_time_screen x c j ht] at hpos
  rw [P.leg_screen x c j ht] at hq ⊢
  have ht₁ := P.time_smooth c _ hW
  have ht₂ := P.time_smooth c _ hSW
  obtain ⟨dA, kA⟩ := keepsViewer_sheetPlace (y := z) (ht₁.differentiableAt (by simp)) fun h0 => by
    have := P.time_deriv c _ hW
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hτ := (H.gamma_smooth.differentiable (by simp) _).hasDerivAt.comp (S z).2.2
    (ht₂.differentiableAt (by simp)).hasDerivAt
  obtain ⟨dB, kB⟩ := keepsViewer_sheetPlace (τ := fun W => γ (P.time c W)) (y := S z)
    hτ.differentiableAt (by
      rw [show deriv (fun W => γ (P.time c W)) _ = _ from hτ.deriv]
      refine mul_ne_zero (H.gamma_pos _).ne' fun h0 => ?_
      have := P.time_deriv c _ hSW
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this)
  have hS : DifferentiableAt ℝ S z := H.stagger_smooth.differentiable (by simp) _
  have e : (fun y => M (sheetPlace (P.time c) y)) =ᶠ[𝓝 z]
      fun y => sheetPlace (fun W => γ (P.time c W)) (S y) := by
    filter_upwards [H.screen c z hq hW hpos, hG] with y h₁ h₂
    rw [h₁, h₂]
    rfl
  refine keepsViewer_of_comp kA (keepsViewer_comp ((H.stagger_keeps z).2.2 hd) kB) fun v => ?_
  have h₁ := (H.smooth.differentiable (by simp) (sheetPlace (P.time c) z)).hasFDerivAt.comp z
    dA.hasFDerivAt
  have h₂ := dB.hasFDerivAt.comp z hS.hasFDerivAt
  exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq e.symm).unique h₂) v

/-- **A moved leg is shown.** -/
theorem shows_moved (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    ShowsPath (D.figure.map M) T (legCorner x c j).1 (fun t => M (P.leg x c j t))
      (Icc 0 1 ∩ {t | (P.leg x c j t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)}) := by
  intro t ht
  have hpath : ∀ {I : Set ℝ}, t ∈ I → (∀ s ∈ I, s = t) → KeepsViewer (fderiv ℝ M (P.leg x c j t)) →
      ContDiffAt ℝ ∞ (M ∘ P.leg x c j) t ∧ (deriv (M ∘ P.leg x c j) t).2 ≠ 0 ∧
        ∃ ν, IsToViewer (deriv (M ∘ P.leg x c j) t) ν ∧ (M (P.leg x c j t),
          outward (legCorner x c j).1 • deriv (M ∘ P.leg x c j) t, ν, T) ∈
            (D.figure.map M).1 := fun {I} hI hone hk =>
    ShowsPath.map (I := I) (fun s hs => by rw [hone s hs]; exact P.leg_shows x c j t ht) H.smooth
      (fun s hs => by rw [hone s hs]; exact hk) t hI
  rcases le_or_gt P.tip t with h | h
  · exact hpath (mem_singleton t) (fun s hs => hs) (hP.free_tail H x c j ⟨h, ht.1.2⟩).2.2.1
  have ht' : t ∈ Icc 0 P.tip := ⟨ht.1.1, h.le⟩
  rcases (hP.shape x).seen j t ht.1 with hid | hseen
  · exact hpath (mem_singleton t) (fun s hs => hs) (hP.keepsViewer_at H x c j ht' hid)
  -- the framing of the model, carried to the moved screen
  obtain ⟨hden, hW, -⟩ := hP.screen x j t ht.1
  obtain ⟨-, hd, -, hSW⟩ := hP.path_range H x j ht'
  set F := fun p => screenPoint x (P.time c) (layerScreen (regionAbove x) (P.twist x p))
  set p₀ := DualModel.leg j t
  have hq : ContDiffAt ℝ ∞ (fun p => layerScreen (regionAbove x) (P.twist x p)) p₀ :=
    ((layerScreen (regionAbove x)).contDiff.comp (P.isTwist x).contDiff).contDiffAt
  have hs := contDiffAt_screenPoint x hden
  have hF : DifferentiableAt ℝ F p₀ :=
    ((hs.fst.comp p₀ hq).prodMk ((hs.snd.fst.comp p₀ hq).prodMk
      ((P.time_smooth c _ hW).comp p₀ hq.snd.snd))).differentiableAt (by simp)
  have hFleg : HasDerivAt (P.leg x c j) (fderiv ℝ F p₀ (deriv (DualModel.leg j) t)) t := by
    have hc : HasDerivAt (fun s => F (DualModel.leg j s)) _ t :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := F) t hF.hasFDerivAt
        ((DualModel.contDiff_leg j).differentiable (by simp) t).hasDerivAt rfl
    exact hc.congr_of_eventuallyEq (P.leg_eq x c j t ht')
  have hGs : DifferentiableAt ℝ (crossingMap x G (P.twist x)) p₀ :=
    DifferentiableAt.comp (g := G) p₀ (H.germ_smooth.differentiable (by simp) _)
      (DifferentiableAt.comp (g := screenPoint x id) p₀ (hs.differentiableAt (by simp))
        (hq.differentiableAt (by simp)))
  have hτ := (H.gamma_smooth.differentiable (by simp) _).hasDerivAt.comp
    (S (crossingMap x G (P.twist x) p₀)).2.2
    ((P.time_smooth c _ hSW).differentiableAt (by simp)).hasDerivAt
  obtain ⟨dB, kB⟩ := keepsViewer_sheetPlace (τ := fun W => γ (P.time c W))
    (y := S (crossingMap x G (P.twist x) p₀)) hτ.differentiableAt (by
      rw [show deriv (fun W => γ (P.time c W)) _ = _ from hτ.deriv]
      exact mul_ne_zero (H.gamma_pos _).ne' fun h0 =>
        (P.time_deriv c _ hSW).ne (mul_eq_zero_of_right _ h0))
  have kS : KeepsViewer (fderiv ℝ S (crossingMap x G (P.twist x) p₀)) :=
    (H.stagger_keeps _).2.2 hd
  have e := ((H.smooth.differentiable (by simp) (F p₀)).hasFDerivAt.comp p₀
    hF.hasFDerivAt).unique
      (((dB.hasFDerivAt.comp _ (H.stagger_smooth.differentiable (by simp)
        _).hasFDerivAt).comp p₀ hGs.hasFDerivAt).congr_of_eventuallyEq (hP.moved_map H x c j ht'))
  have hk := keepsViewer_comp kS kB
  have hleg : P.leg x c j t = F p₀ := (P.leg_eq x c j t ht').self_of_nhds
  refine showsPath_map H.smooth (I := {t}) (fun s hs' => ?_) t (mem_singleton t)
  rw [mem_singleton_iff.1 hs']
  refine ⟨(P.leg_shows x c j t ht).1, _, P.leg_framed x c j t ht', ?_⟩
  rw [hFleg.deriv, hleg]
  change IsSeen (((fderiv ℝ M (F p₀)).comp (fderiv ℝ F p₀)) (deriv (DualModel.leg j) t))
    (((fderiv ℝ M (F p₀)).comp (fderiv ℝ F p₀)) (DualModel.legFraming j t))
  rw [e]
  refine IsSeen.map hseen _ (κ := ((fderiv ℝ (sheetPlace fun W => γ (P.time c W)) _).comp
    (fderiv ℝ S _) (1, 0, 0)).1) hk.pos (Prod.ext rfl ?_) fun v hv => ?_
  · exact hk.axis
  · by_contra hv'
    exact snd_ne_zero_map hk hv' hv

end IsStraightenable

end LegPicture

end FurtherProofs.Orbifold

end
