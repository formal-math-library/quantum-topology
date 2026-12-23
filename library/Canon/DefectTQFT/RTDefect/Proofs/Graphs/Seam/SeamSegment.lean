/-
A leg of a bubble continued to a leg of a piece.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamColumn
import Canon.Lemmas.Manifold.CircleExp

/-!
# The segments at a seam

In coordinates of the height and the angle along a seam a leg of a bubble follows a curve of the
flip, squeezed by a profile, to one of the two boundaries of the band of the bubble.  There the leg
of a piece continues it straight, so that the two are one regular embedded curve.

## Main definitions

* `FieldTheoryResults.RTDefect.seamSign`: the direction in which a side leaves the seam.
* `FieldTheoryResults.RTDefect.squeezedFlip`: a curve of the flip in the coordinates.

## Main results

* `FieldTheoryResults.RTDefect.exists_seamSegment`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
open BordismB (collarProfile)

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The direction in which a side leaves the seam. -/
def seamSign (side : Bool) : ℝ := if side then 1 else -1

/-- The sign is a sign. -/
theorem seamSign_mul_self (side : Bool) : seamSign side * seamSign side = 1 := by
  cases side <;> simp [seamSign]

/-- The end of the band of the bubble on a side, in its direction. -/
def seamLimit (side : Bool) (η : ℝ) : ℝ := if side then η else 0

/-- A curve of the flip squeezed by a profile, in coordinates along a seam. -/
def squeezedFlip {Y : Type*} (b : ℝ × Circle → Y) (φ : ℝ → ℝ) (side : Bool) (s : ℝ) : Y :=
  b (φ (flipHeight side s), Circle.exp (flipTurn s))

/-- The distance in the direction of the side along a squeezed curve. -/
def squeezedReach (φ : ℝ → ℝ) (side : Bool) (s : ℝ) : ℝ :=
  seamSign side * φ (flipHeight side s)

section Reach

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0) {η : ℝ}
  (hφ1 : φ 1 = η) (side : Bool)

include hφd hφ0 hφ1 in
/-- The squeezed heights lie in the band. -/
theorem squeezed_mem {s : ℝ} (hs : s ≤ 1) : φ (flipHeight side s) ∈ Icc (0 : ℝ) η := by
  obtain ⟨h0, h1⟩ := flipHeight_mem_Icc side hs
  have hm := (strictMono_of_deriv_pos hφd).monotone
  exact ⟨hφ0.ge.trans (hm h0), (hm h1).trans hφ1.le⟩

include hφd hφ0 hφ1 in
/-- The reach is between the ends of the band. -/
theorem squeezedReach_mem {s : ℝ} (hs : s ≤ 1) :
    squeezedReach φ side s ∈ Icc (seamLimit side η - η) (seamLimit side η) := by
  obtain ⟨h0, h1⟩ := squeezed_mem hφd hφ0 hφ1 side hs
  cases side <;> simp only [squeezedReach, seamSign, seamLimit, Bool.false_eq_true, if_false,
    if_true, mem_Icc] <;> constructor <;> linarith

include hφ in
/-- The reach is smooth up to the end. -/
theorem contDiffAt_squeezedReach {s : ℝ} (hs : s ≤ 1) :
    ContDiffAt ℝ ∞ (squeezedReach φ side) s :=
  contDiffAt_const.mul (hφ.contDiffAt.comp s (contDiffAt_flipHeight side hs))

include hφ hφd in
/-- After `1 / 2` the reach increases. -/
theorem deriv_squeezedReach_pos {s : ℝ} (hs : 1 / 2 < s) (hs1 : s ≤ 1) :
    0 < deriv (squeezedReach φ side) s := by
  have hh : HasDerivAt (flipHeight side) (deriv (flipHeight side) s) s :=
    ((contDiffAt_flipHeight side hs1).differentiableAt (by simp)).hasDerivAt
  have hc : HasDerivAt (squeezedReach φ side) _ s :=
    (((hφ.differentiable (by simp) _).hasDerivAt).comp s hh).const_mul (seamSign side)
  have hp := deriv_flipProgress_pos hs
  have hd : HasDerivAt flipDepth _ s :=
    (((contDiff_flipProgress.differentiable (by simp) s).hasDerivAt).const_sub 1).const_mul
      (39 / 2 : ℝ)
  have h2 : 0 < 1 / (1 + 2 * flipDepth s) ^ 2 := by
    have := (flipDepth_mem_Icc hs1).1
    positivity
  rw [hc.deriv, deriv_flipHeight side hs1, hd.deriv]
  have := hφd (flipHeight side s)
  cases side <;> simp only [seamSign, Bool.false_eq_true, if_false, if_true] <;>
    nlinarith [mul_pos this (mul_pos h2 hp)]

include hφ hφd in
/-- After `1 / 2` the reach increases strictly. -/
theorem strictMonoOn_squeezedReach : StrictMonoOn (squeezedReach φ side) (Icc (1 / 2) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hs => (contDiffAt_squeezedReach hφ side hs.2).continuousAt.continuousWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs
      exact deriv_squeezedReach_pos hφ hφd side hs.1 hs.2.le

include hφ hφd in
/-- Up to the end the reach does not decrease. -/
theorem monotoneOn_squeezedReach : MonotoneOn (squeezedReach φ side) (Iic 1) := by
  have hc : ∀ {s : ℝ}, s ≤ 1 / 2 → squeezedReach φ side s = squeezedReach φ side (1 / 2) :=
    fun h => by
      rw [squeezedReach, squeezedReach, flipHeight_of_le side h, flipHeight_of_le side le_rfl]
  intro s hs s' hs' h
  have hm := (strictMonoOn_squeezedReach hφ hφd side).monotoneOn
  rcases le_or_gt s' (1 / 2) with h' | h'
  · rw [hc (h.trans h'), hc h']
  · rcases le_or_gt s (1 / 2) with h'' | h''
    · rw [hc h'']
      exact hm ⟨le_rfl, by norm_num⟩ ⟨h'.le, hs'⟩ h'.le
    · exact hm ⟨h''.le, hs⟩ ⟨h'.le, hs'⟩ h

include hφ0 hφ1 in
/-- The curve ends at the boundary of the band. -/
theorem squeezedReach_one : squeezedReach φ side 1 = seamLimit side η := by
  have h : flipDepth 1 = 0 := by rw [flipDepth_of_ge (by norm_num)]; norm_num
  cases side <;>
    simp [squeezedReach, seamSign, seamLimit, flipHeight, h, collarProfile, hφ0, hφ1]

end Reach

/-! ### The segment -/

section Segment

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {b : ℝ × Circle → Y} {δ : ℝ}
  (hb : ∀ t z, |t| < δ → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z))

include hb

/-- A regular curve in the coordinates gives a regular curve. -/
theorem exists_regular_velocity {c : ℝ → ℝ × ℝ} {w : ℝ} (hc : ContDiffAt ℝ ∞ c w)
    (hd : deriv c w ≠ 0) (ht : |(c w).1| < δ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u => b ((c u).1, Circle.exp (c u).2)) w ∧
      ∃ L, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => b ((c u).1, Circle.exp (c u).2)) w L ∧
        L 1 ≠ 0 := by
  set e : ℝ × ℝ → ℝ × Circle := Prod.map id Circle.exp
  have he : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ e :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_circleExp
  have hc1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ c w :=
    hc.fst.contMDiffAt.prodMk hc.snd.contMDiffAt
  have hb' := hb (c w).1 (Circle.exp (c w).2) ht
  have hd1 : HasDerivAt c (deriv c w) w := (hc.differentiableAt (by simp)).hasDerivAt
  have hcd := hd1.hasFDerivAt.fst.hasMFDerivAt.prodMk hd1.hasFDerivAt.snd.hasMFDerivAt
  refine ⟨hb'.contMDiffAt.comp w ((he (c w)).contMDiffAt.comp w hc1), _,
    HasMFDerivAt.comp (g := b) w (hb'.mdifferentiableAt (by simp)).hasMFDerivAt
      (HasMFDerivAt.comp (g := e) w ((he (c w)).mdifferentiableAt (by simp)).hasMFDerivAt hcd),
    fun h => hd ?_⟩
  have h1 := (hb'.mfderivToContinuousLinearEquiv (by simp)).injective (h.trans (map_zero _).symm)
  have h2 := ((he (c w)).mfderivToContinuousLinearEquiv (by simp)).injective
    (h1.trans (map_zero _).symm)
  change (((1 : ℝ) • deriv c w).1, ((1 : ℝ) • deriv c w).2) = ((0 : ℝ), (0 : ℝ)) at h2
  rw [one_smul] at h2
  exact h2

end Segment

/-- A leg of a piece beside the band of a bubble: it runs straight from the seam in the direction of
its side beyond the depth `η`, and then stays out of the band. -/
structure IsSeamLeg {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (b : ℝ × Circle → Y) (δ η : ℝ) (side : Bool) (leg : ℝ → Y) (τ : ℝ → ℝ) (u₀ : ℝ) : Prop where
  /-- The straight part is not trivial. -/
  pos : 0 < u₀
  /-- It is a part of the leg. -/
  le_one : u₀ ≤ 1
  /-- Its coordinate is smooth. -/
  smooth_coord : ContDiffOn ℝ ∞ τ (Icc 0 u₀)
  /-- Its coordinate increases. -/
  deriv_coord : ∀ u ∈ Icc 0 u₀, 0 < derivWithin τ (Icc 0 u₀) u
  /-- It starts at the seam. -/
  coord_zero : τ 0 = 0
  /-- It passes the band. -/
  band_lt : η < τ u₀
  /-- It stays in the coordinates. -/
  coord_lt : τ u₀ < δ
  /-- It is straight. -/
  line : ∀ u ∈ Icc 0 u₀, leg u = b (seamSign side * τ u, 1)
  /-- Then it stays out of the band. -/
  outside : ∀ u ∈ Ioc u₀ 1, leg u ∉ b '' (Icc 0 η ×ˢ univ)
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ leg (Icc 0 1)
  /-- It is regular. -/
  regular : ∀ u ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) leg (Icc 0 1) u 1 ≠ 0
  /-- It is embedded. -/
  injOn : InjOn leg (Icc 0 1)

/-- The straight part of a leg may end a little earlier, inside its coordinate. -/
theorem IsSeamLeg.exists_inner {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {b : ℝ × Circle → Y} {δ η : ℝ} {side : Bool}
    {leg : ℝ → Y} {τ : ℝ → ℝ} {u₀ : ℝ} (h : IsSeamLeg b δ η side leg τ u₀)
    (hinj : InjOn b (Ioo (-δ) δ ×ˢ univ)) (hη : 0 < η) :
    ∃ u₂, IsSeamLeg b δ η side leg τ u₂ ∧
      (∀ u ∈ Ioc 0 u₂, ContDiffAt ℝ ∞ τ u ∧ 0 < deriv τ u) ∧
      {u ∈ Icc (0 : ℝ) 1 | seamLimit side η ≤ τ u ∨ u₂ < u} =
        {u ∈ Icc (0 : ℝ) 1 | seamLimit side η ≤ τ u ∨ u₀ < u} := by
  have hc := h.smooth_coord.continuousOn
  have hm : StrictMonoOn τ (Icc 0 u₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun u hu => by
      rw [interior_Icc] at hu
      exact derivWithin_of_mem_nhds (f := τ) (Icc_mem_nhds hu.1 hu.2) ▸
        h.deriv_coord u (Ioo_subset_Icc_self hu)
  obtain ⟨u₂, ⟨h2, h2'⟩, hηu⟩ : ∃ u₂ ∈ Ioo 0 u₀, η < τ u₂ := by
    have h' : ∀ᶠ u in 𝓝[Ioo 0 u₀] u₀, η < τ u :=
      ((hc u₀ ⟨h.pos.le, le_rfl⟩).mono Ioo_subset_Icc_self).eventually_const_lt h.band_lt
    have : (𝓝[Ioo 0 u₀] u₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT h.pos]
      infer_instance
    obtain ⟨u, h1, h3⟩ := (eventually_mem_nhdsWithin.and h').exists
    exact ⟨u, h1, h3⟩
  have hbeyond : ∀ u ∈ Ioc u₂ u₀, η < τ u := fun u hu =>
    hηu.trans (hm ⟨h2.le, h2'.le⟩ ⟨h2.le.trans hu.1.le, hu.2⟩ hu.1)
  have hsub : Icc 0 u₂ ⊆ Icc 0 u₀ := Icc_subset_Icc_right h2'.le
  refine ⟨u₂, ⟨h2, h2'.le.trans h.le_one, h.smooth_coord.mono hsub, fun u hu => ?_, h.coord_zero,
    hηu, (hm ⟨h2.le, h2'.le⟩ ⟨h.pos.le, le_rfl⟩ h2').trans h.coord_lt,
    fun u hu => h.line u (hsub hu), fun u hu => ?_, h.smooth, h.regular, h.injOn⟩,
    fun u hu => ?_, ?_⟩
  · rw [derivWithin_subset hsub (uniqueDiffOn_Icc h2 u hu)
      ((h.smooth_coord u (hsub hu)).differentiableWithinAt (by simp))]
    exact h.deriv_coord u (hsub hu)
  · rcases le_or_gt u u₀ with hle | hlt
    · have hu' : u ∈ Icc 0 u₀ := ⟨h2.le.trans hu.1.le, hle⟩
      rw [h.line u hu']
      rintro ⟨⟨t, z⟩, ⟨⟨ht0, ht1⟩, -⟩, e⟩
      have hτ := hbeyond u ⟨hu.1, hle⟩
      have hτ' := hm.monotoneOn hu' ⟨h.pos.le, le_rfl⟩ hle
      have hlt := h.coord_lt
      obtain ⟨et, -⟩ := Prod.mk.inj (hinj (x₁ := (t, z))
        ⟨⟨show -δ < t by linarith, show t < δ by linarith⟩, mem_univ _⟩
        ⟨abs_lt.1 (show |seamSign side * τ u| < δ by
          cases side <;> simp [seamSign, abs_lt] <;> constructor <;> linarith), mem_univ _⟩ e)
      cases side <;> simp only [seamSign, Bool.false_eq_true, if_false, if_true] at et <;> linarith
    · exact h.outside u ⟨hlt, hu.2⟩
  · have hi : Icc 0 u₀ ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_lt h2')
    refine ⟨h.smooth_coord.contDiffAt hi, ?_⟩
    rw [← derivWithin_of_mem_nhds hi]
    exact h.deriv_coord u ⟨hu.1.le, hu.2.trans h2'.le⟩
  · ext u
    simp only [mem_ofPred_eq, and_congr_right_iff]
    refine fun _ => ⟨?_, fun h' => h'.imp_right h2'.trans⟩
    rintro (h' | h')
    · exact Or.inl h'
    · rcases le_or_gt u u₀ with hle | hlt
      · exact Or.inl ((show seamLimit side η ≤ η by cases side <;> simp [seamLimit, hη.le]).trans
          (hbeyond u ⟨h', hle⟩).le)
      · exact Or.inr hlt

/-- The parameters at which a squeezed curve passes into a straight leg, and the coordinate along
the common straight part. -/
structure SeamJoin (φ : ℝ → ℝ) (side : Bool) (z₀ η : ℝ) (τ : ℝ → ℝ) (u₀ : ℝ) where
  /-- The straight part begins. -/
  start : ℝ
  /-- The curve of the flip is left. -/
  leave : ℝ
  /-- The leg is reached. -/
  reach : ℝ
  /-- The straight part ends. -/
  stop : ℝ
  /-- The speed along the leg. -/
  speed : ℝ
  /-- The coordinate along the straight part. -/
  coord : ℝ → ℝ
  /-- The straight part begins after the start. -/
  start_pos : 0 < start
  /-- The parameters are in this order. -/
  start_lt : start < leave
  /-- The curve of the flip is left before the leg is reached. -/
  leave_lt : leave < reach
  /-- The leg is reached in the straight part. -/
  reach_lt : reach < stop
  /-- The straight part ends in the segment. -/
  stop_le : stop ≤ 1
  /-- The speed is positive. -/
  speed_pos : 0 < speed
  /-- The straight part begins where the curve of the flip has the angle `0`. -/
  flip_start : seamAngle z₀ + (19 / 20 - seamAngle z₀) * start = 4 / 5
  /-- It begins at a time of the leg. -/
  leg_start : 0 ≤ 1 - speed * (1 - start)
  /-- It ends with the straight part of the leg. -/
  leg_stop : 1 - speed * (1 - stop) = u₀
  /-- The coordinate is smooth. -/
  smooth : ∀ w ∈ Icc start stop, ContDiffAt ℝ ∞ coord w
  /-- It increases. -/
  deriv_pos : ∀ w ∈ Icc start stop, 0 < deriv coord w
  /-- At first it is that of the curve of the flip. -/
  coord_low : ∀ w ∈ Icc start leave,
    coord w = squeezedReach φ side (seamAngle z₀ + (19 / 20 - seamAngle z₀) * w)
  /-- At last it is that of the leg. -/
  coord_high : ∀ w ∈ Icc reach stop, coord w = τ (1 - speed * (1 - w))
  /-- It begins in the band. -/
  coord_lower : ∀ w ∈ Icc start stop, seamLimit side η - η ≤ coord w
  /-- It ends with that of the leg. -/
  coord_upper : ∀ w ∈ Icc start stop, coord w ≤ τ u₀

section Joined

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {b : ℝ × Circle → Y} {δ η : ℝ} {φ : ℝ → ℝ} {side : Bool} {z₀ : ℝ} {leg : ℝ → Y}
  {τ : ℝ → ℝ} {u₀ : ℝ}

/-- The time on the curve of the flip. -/
def seamFlipTime (z₀ w : ℝ) : ℝ := seamAngle z₀ + (19 / 20 - seamAngle z₀) * w

/-- The start of a bubble is at a small angle. -/
theorem seamAngle_start {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) :
    seamAngle z₀ ∈ Icc (-1 / 5 : ℝ) (1 / 10) := by
  constructor <;> simp only [seamAngle] <;> linarith [hz₀.1, hz₀.2]

/-- The time increases. -/
theorem strictMono_seamFlipTime (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) : StrictMono (seamFlipTime z₀) :=
  fun x y h => by
    simp only [seamFlipTime]
    nlinarith [(seamAngle_start hz₀).2]

/-- The times on the curve of the flip. -/
theorem seamFlipTime_mem (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    seamFlipTime z₀ w ∈ Icc (seamAngle z₀) (19 / 20) := by
  obtain ⟨-, h⟩ := seamAngle_start hz₀
  constructor <;> simp only [seamFlipTime] <;> nlinarith [hw.1, hw.2]

/-- Parameters of a joined curve exist. -/
theorem exists_seamJoin (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = η) (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) (h : IsSeamLeg b δ η side leg τ u₀)
    (hat : ∀ u ∈ Ioc 0 u₀, ContDiffAt ℝ ∞ τ u ∧ 0 < deriv τ u) :
    Nonempty (SeamJoin φ side z₀ η τ u₀) := by
  set T := seamLimit side η with hT
  set F := squeezedReach φ side with hF
  have hη : 0 < η := hφ1 ▸ hφ0 ▸ strictMono_of_deriv_pos hφd one_pos
  have hTη : T ≤ η := by cases side <;> simp [hT, seamLimit, hη.le]
  have hτm : StrictMonoOn τ (Icc 0 u₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      h.smooth_coord.continuousOn fun u hu => by
        rw [interior_Icc] at hu
        exact derivWithin_of_mem_nhds (f := τ) (Icc_mem_nhds hu.1 hu.2) ▸
          h.deriv_coord u (Ioo_subset_Icc_self hu)
  obtain ⟨u₁, hu₁0, hu₁₀, hu₁T⟩ : ∃ u₁, 0 < u₁ ∧ u₁ < u₀ ∧ T < τ u₁ := by
    have h' : ∀ᶠ u in 𝓝[<] u₀, T < τ u := nhdsWithin_le_nhds
      ((hat u₀ ⟨h.pos, le_rfl⟩).1.continuousAt.eventually_const_lt
        (hTη.trans_lt h.band_lt))
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ :=
      (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT h.pos) |>.and h').exists
    exact ⟨u, h1, h2, h3⟩
  obtain ⟨hs1, hs2⟩ := seamAngle_start hz₀
  set k := 19 / 20 - seamAngle z₀ with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  set a := (4 / 5 - seamAngle z₀) / k with ha
  have ha1 : a < 1 := (div_lt_one hk0).2 (by rw [hk]; linarith)
  have hSa : seamFlipTime z₀ a = 4 / 5 := by
    rw [seamFlipTime, ← hk, ha, mul_div_cancel₀ _ hk0.ne']
    ring
  set l := (1 - u₁) / (1 - a) with hl
  have hle := h.le_one
  have hl0 : 0 < l := div_pos (by linarith) (by linarith)
  set U : ℝ → ℝ := fun w => 1 - l * (1 - w) with hU
  have hUa : U a = u₁ := by
    simp only [hU, hl]
    rw [div_mul_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]
    ring
  set c := 1 - (1 - u₀) / l with hc
  have hUc : U c = u₀ := by
    simp only [hU, hc, sub_sub_cancel]
    rw [mul_div_cancel₀ _ hl0.ne']
    ring
  have hUm : StrictMono U := fun x y h => by simp only [hU]; nlinarith
  have hac : a < c := hUm.lt_iff_lt.1 (by rw [hUa, hUc]; exact hu₁₀)
  have hc1 : c ≤ 1 := hc ▸ sub_le_self _ (div_nonneg (by linarith) hl0.le)
  set a' := a + (c - a) / 3 with ha'
  set c' := a + 2 * ((c - a) / 3) with hc'
  set χ : ℝ → ℝ := fun w => Real.smoothTransition ((w - a') / (c' - a')) with hχ
  set H : ℝ → ℝ := fun w =>
    F (seamFlipTime z₀ w) + χ w * (τ (U w) - F (seamFlipTime z₀ w)) with hH
  have hgap : ∀ w ∈ Icc a c, 4 / 5 ≤ seamFlipTime z₀ w ∧ seamFlipTime z₀ w ≤ 1 ∧
      U w ∈ Icc u₁ u₀ ∧ F (seamFlipTime z₀ w) ≤ τ (U w) := by
    intro w hw
    have h1 : 4 / 5 ≤ seamFlipTime z₀ w := hSa ▸ (strictMono_seamFlipTime hz₀).monotone hw.1
    have h2 : seamFlipTime z₀ w ≤ 1 := (seamFlipTime_mem hz₀
      ⟨(le_trans (by rw [ha]; exact div_nonneg (by linarith) hk0.le) hw.1),
        hw.2.trans hc1⟩).2.trans (by norm_num)
    have h3 : U w ∈ Icc u₁ u₀ := ⟨hUa ▸ hUm.monotone hw.1, hUc ▸ hUm.monotone hw.2⟩
    refine ⟨h1, h2, h3, (squeezedReach_mem hφd hφ0 hφ1 side h2).2.trans (hu₁T.le.trans ?_)⟩
    exact hτm.monotoneOn ⟨hu₁0.le, hu₁₀.le⟩ ⟨hu₁0.le.trans h3.1, h3.2⟩ h3.1
  have hHd : ∀ w ∈ Icc a c, ContDiffAt ℝ ∞ H w ∧ 0 < deriv H w := by
    intro w hw
    obtain ⟨hS0, hS1, hUw, hle⟩ := hgap w hw
    have hSd : HasDerivAt (seamFlipTime z₀) k w := by
      show HasDerivAt (fun u => seamAngle z₀ + k * u) k w
      exact (((hasDerivAt_id w).const_mul k).const_add _).congr_deriv (mul_one k)
    have hUd : HasDerivAt U l w := by
      simpa [hU] using (((hasDerivAt_id w).const_sub 1).const_mul l).const_sub 1
    have hFc := contDiffAt_squeezedReach hφ side hS1
    have hτc := (hat (U w) ⟨hu₁0.trans_le hUw.1, hUw.2⟩).1
    have hχc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
    have h1 : ContDiffAt ℝ ∞ (fun u => F (seamFlipTime z₀ u)) w :=
      hFc.comp w (show ContDiff ℝ ∞ (seamFlipTime z₀) by unfold seamFlipTime; fun_prop).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u => τ (U u)) w :=
      hτc.comp w (show ContDiff ℝ ∞ U by fun_prop).contDiffAt
    refine ⟨h1.add (hχc.contDiffAt.mul (h2.sub h1)), ?_⟩
    have d1 : HasDerivAt (fun u => F (seamFlipTime z₀ u))
        (deriv F (seamFlipTime z₀ w) * k) w :=
      (hFc.differentiableAt (by simp)).hasDerivAt.comp w hSd
    have d2 : HasDerivAt (fun u => τ (U u)) (deriv τ (U w) * l) w :=
      (hτc.differentiableAt (by simp)).hasDerivAt.comp w hUd
    have d3 : HasDerivAt χ (deriv χ w) w := (hχc.differentiable (by simp) w).hasDerivAt
    have hd : HasDerivAt H _ w := d1.add (d3.mul (d2.sub d1))
    rw [hd.deriv]
    have hχm : 0 ≤ deriv χ w :=
      (Real.smoothTransition.monotone.comp fun x y h => by
        gcongr
        rw [ha', hc']
        linarith : Monotone χ).deriv_nonneg
    have e1 := mul_pos (deriv_squeezedReach_pos hφ hφd side
      (show 1 / 2 < seamFlipTime z₀ w by linarith) hS1) hk0
    have e2 := mul_pos (hat _ ⟨hu₁0.trans_le hUw.1, hUw.2⟩).2 hl0
    have c0 : 0 ≤ χ w := Real.smoothTransition.nonneg _
    have c1 : χ w ≤ 1 := Real.smoothTransition.le_one _
    have e3 : 0 < (1 - χ w) * (deriv F (seamFlipTime z₀ w) * k) +
        χ w * (deriv τ (U w) * l) := by
      rcases c1.eq_or_lt with e | e
      · rw [e]
        linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) e1) (mul_nonneg c0 e2.le)
    linarith [mul_nonneg hχm (sub_nonneg.2 hle)]
  have hHm : StrictMonoOn H (Icc a c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w hw => (hHd w hw).1.continuousAt.continuousWithinAt) fun w hw => by
        rw [interior_Icc] at hw
        exact (hHd w (Ioo_subset_Icc_self hw)).2
  have hlow : ∀ w ∈ Icc a a', H w = F (seamFlipTime z₀ w) := fun w hw => by
    have : χ w = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw.2) (by rw [ha', hc']; linarith))
    simp [hH, this]
  have hhigh : ∀ w ∈ Icc c' c, H w = τ (U w) := fun w hw => by
    have : χ w = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by rw [ha', hc']; linarith)).2 (by linarith [hw.1]))
    simp [hH, this]
  have haa' : a ≤ a' := by rw [ha']; linarith
  have hc'c : c' ≤ c := by rw [hc']; linarith
  exact ⟨{
    start := a, leave := a', reach := c', stop := c, speed := l, coord := H
    start_pos := div_pos (by linarith) hk0
    start_lt := by rw [ha']; linarith
    leave_lt := by rw [ha', hc']; linarith
    reach_lt := by rw [hc']; linarith
    stop_le := hc1
    speed_pos := hl0
    flip_start := hSa
    leg_start := hu₁0.le.trans hUa.ge
    leg_stop := hUc
    smooth := fun w hw => (hHd w hw).1
    deriv_pos := fun w hw => (hHd w hw).2
    coord_low := hlow
    coord_high := hhigh
    coord_lower := fun w hw => ((squeezedReach_mem hφd hφ0 hφ1 side
        (show seamFlipTime z₀ a ≤ 1 by rw [hSa]; norm_num)).1.trans
          (hlow a ⟨le_rfl, haa'⟩).ge).trans (hHm.monotoneOn ⟨le_rfl, hac.le⟩ hw hw.1)
    coord_upper := fun w hw => (hHm.monotoneOn hw ⟨hac.le, le_rfl⟩ hw.2).trans
      (by rw [hhigh c ⟨hc'c, le_rfl⟩, hUc]) }⟩

namespace SeamJoin

variable (J : SeamJoin φ side z₀ η τ u₀)

/-- The straight part is not trivial. -/
theorem start_lt_stop : J.start < J.stop := J.start_lt.trans (J.leave_lt.trans J.reach_lt)

/-- The time on the leg. -/
def legTime (w : ℝ) : ℝ := 1 - J.speed * (1 - w)

/-- The time on the leg increases. -/
theorem strictMono_legTime : StrictMono J.legTime := fun x y h => by
  simp only [legTime]
  nlinarith [J.speed_pos]

/-- The last time on the leg is its end. -/
theorem legTime_one : J.legTime 1 = 1 := by simp [legTime]

/-- The coordinate increases. -/
theorem strictMonoOn_coord : StrictMonoOn J.coord (Icc J.start J.stop) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun w hw => (J.smooth w hw).continuousAt.continuousWithinAt) fun w hw => by
      rw [interior_Icc] at hw
      exact J.deriv_pos w (Ioo_subset_Icc_self hw)

/-- The curve of the flip, the straight part and the leg, one after the other. -/
def seg (b : ℝ × Circle → Y) (leg : ℝ → Y) (w : ℝ) : Y :=
  if w ≤ J.start then squeezedFlip b φ side (seamFlipTime z₀ w)
  else if w ≤ J.stop then b (seamSign side * J.coord w, 1) else leg (J.legTime w)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] in
/-- Near the end of the curve of the flip it is straight. -/
theorem squeezedFlip_eq_line {s : ℝ} (hs : 4 / 5 ≤ s) :
    squeezedFlip b φ side s = b (seamSign side * squeezedReach φ side s, 1) := by
  rw [squeezedReach, ← mul_assoc, seamSign_mul_self, one_mul, squeezedFlip, flipTurn_of_ge hs,
    Circle.exp_zero]

variable (hz₀ : z₀ ∈ Icc (0 : ℝ) 1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] in
include hz₀ in
/-- First the segment follows the curve of the flip. -/
theorem seg_low {w : ℝ} (hw : w ≤ J.leave) :
    J.seg b leg w = squeezedFlip b φ side (seamFlipTime z₀ w) := by
  by_cases h : w ≤ J.start
  · simp [seg, h]
  · have hmem : w ∈ Icc J.start J.leave := ⟨le_of_not_ge h, hw⟩
    simp only [seg, h, if_false, hw.trans (J.leave_lt.le.trans J.reach_lt.le), if_true]
    rw [J.coord_low w hmem]
    exact (squeezedFlip_eq_line
      (J.flip_start.ge.trans ((strictMono_seamFlipTime hz₀).monotone hmem.1))).symm

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] in
include hz₀ in
/-- Then it is straight. -/
theorem seg_mid {w : ℝ} (hw : w ∈ Icc J.start J.stop) :
    J.seg b leg w = b (seamSign side * J.coord w, 1) := by
  rcases hw.1.eq_or_lt with rfl | h
  · rw [J.seg_low hz₀ J.start_lt.le, J.coord_low _ ⟨le_rfl, J.start_lt.le⟩,
      squeezedFlip_eq_line (s := seamFlipTime z₀ J.start) J.flip_start.ge]
    rfl
  · simp [seg, not_le.2 h, hw.2]

/-- The time after the straight part is on the leg after its straight part. -/
theorem legTime_mem {w : ℝ} (hw : J.stop < w) (hw1 : w ≤ 1) : J.legTime w ∈ Ioc u₀ 1 :=
  ⟨J.leg_stop.ge.trans_lt (J.strictMono_legTime hw),
    (J.strictMono_legTime.monotone hw1).trans J.legTime_one.le⟩

variable (h : IsSeamLeg b δ η side leg τ u₀)
include h

omit J in
/-- The coordinate of the leg increases. -/
theorem strictMonoOn_legCoord : StrictMonoOn τ (Icc 0 u₀) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    h.smooth_coord.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact derivWithin_of_mem_nhds (f := τ) (Icc_mem_nhds hu.1 hu.2) ▸
        h.deriv_coord u (Ioo_subset_Icc_self hu)

include hz₀ in
/-- At last it follows the leg. -/
theorem seg_high {w : ℝ} (hw : J.reach ≤ w) : J.seg b leg w = leg (J.legTime w) := by
  have hlt : ¬ w ≤ J.start := not_le.2 ((J.start_lt.trans J.leave_lt).trans_le hw)
  by_cases hs : w ≤ J.stop
  · have hmem : w ∈ Icc J.start J.stop := ⟨le_of_not_ge hlt, hs⟩
    rw [J.seg_mid hz₀ hmem, J.coord_high w ⟨hw, hs⟩, h.line]
    · rfl
    · exact ⟨J.leg_start.trans (J.strictMono_legTime.monotone hmem.1),
        (J.strictMono_legTime.monotone hs).trans J.leg_stop.le⟩
  · simp [seg, hlt, hs]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] h in
/-- A coordinate between the ends is a coordinate of `b`. -/
theorem abs_sign_mul_lt {t : ℝ} (hη : 0 < η) (hηδ : η < δ) (hτδ : τ u₀ < δ)
    (h0 : seamLimit side η - η ≤ t) (h1 : t ≤ τ u₀) : |seamSign side * t| < δ := by
  cases side <;> simp only [seamLimit, Bool.false_eq_true, if_false, if_true] at h0 <;>
    simp only [seamSign, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul, abs_neg,
      abs_lt] <;> constructor <;> linarith

include hz₀ in
/-- **The segment is smooth and regular.** -/
theorem seg_regular (hb : ∀ t z, |t| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z))
    (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = η)
    (hηδ : η < δ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (J.seg b leg) (Icc 0 1) w ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (J.seg b leg) (Icc 0 1) w 1 ≠ 0 := by
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) w :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one w hw)
  have key : ∀ d : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ d w → deriv d w ≠ 0 → |(d w).1| < δ →
      (∀ᶠ u in 𝓝 w, J.seg b leg u = b ((d u).1, Circle.exp (d u).2)) →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (J.seg b leg) (Icc 0 1) w ∧
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (J.seg b leg) (Icc 0 1) w 1 ≠ 0 := by
    intro d h1 h2 h3 h4
    obtain ⟨hc, L, hL, hne⟩ := exists_regular_velocity hb h1 h2 h3
    refine ⟨(hc.congr_of_eventuallyEq h4).contMDiffWithinAt, ?_⟩
    rw [(hL.congr_of_eventuallyEq h4).hasMFDerivWithinAt.mfderivWithin huniq]
    exact hne
  rcases lt_or_ge w J.leave with h1 | h1
  · obtain ⟨hs0, hs1⟩ := seamFlipTime_mem hz₀ hw
    have hw1 : seamFlipTime z₀ w ≤ 1 := hs1.trans (by norm_num)
    have hh := contDiffAt_flipHeight side hw1
    set k := 19 / 20 - seamAngle z₀
    have hk : k ≠ 0 := ne_of_gt (show 0 < k by simp only [k]; linarith [(seamAngle_start hz₀).2])
    have hSd : HasDerivAt (seamFlipTime z₀) k w := by
      show HasDerivAt (fun u => seamAngle z₀ + k * u) k w
      exact (((hasDerivAt_id w).const_mul k).const_add _).congr_deriv (mul_one k)
    have hSc : ContDiff ℝ ∞ (seamFlipTime z₀) := by unfold seamFlipTime; fun_prop
    refine key (fun u => (φ (flipHeight side (seamFlipTime z₀ u)), flipTurn (seamFlipTime z₀ u)))
      (((hφ.contDiffAt.comp _ hh).comp w hSc.contDiffAt).prodMk
        (contDiff_flipTurn.comp hSc).contDiffAt) ?_ ?_ ?_
    · have d1 : HasDerivAt (fun u => φ (flipHeight side (seamFlipTime z₀ u))) _ w :=
        (((hφ.differentiable (by simp) _).hasDerivAt).comp _
          (hh.differentiableAt (by simp)).hasDerivAt).comp w hSd
      have d2 : HasDerivAt (fun u => flipTurn (seamFlipTime z₀ u)) _ w :=
        ((contDiff_flipTurn.differentiable (by simp) _).hasDerivAt).comp w hSd
      rw [(d1.prodMk d2).deriv]
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases deriv_flip_ne_zero side hw1 with h' | h'
      · exact h' (by simpa [hk, (hφd _).ne'] using e1)
      · exact h' (by simpa [hk] using e2)
    · obtain ⟨h0, h9⟩ := squeezed_mem hφd hφ0 hφ1 side hw1
      rw [abs_of_nonneg h0]
      linarith
    · filter_upwards [Iio_mem_nhds h1] with u hu
      exact J.seg_low hz₀ (le_of_lt hu)
  rcases lt_or_ge w J.stop with h2 | h2
  · have hmem : w ∈ Icc J.start J.stop := ⟨J.start_lt.le.trans h1, h2.le⟩
    refine key (fun u => (seamSign side * J.coord u, 0))
      ((contDiffAt_const.mul (J.smooth w hmem)).prodMk contDiffAt_const) ?_
      (abs_sign_mul_lt (hφ1 ▸ hφ0 ▸ strictMono_of_deriv_pos hφd one_pos) hηδ h.coord_lt
        (J.coord_lower w hmem) (J.coord_upper w hmem)) ?_
    · have d1 : HasDerivAt (fun u => seamSign side * J.coord u)
          (seamSign side * deriv J.coord w) w :=
        ((J.smooth w hmem).differentiableAt (by simp)).hasDerivAt.const_mul _
      rw [(d1.prodMk (hasDerivAt_const w (0 : ℝ))).deriv]
      intro e
      obtain ⟨e1, -⟩ := Prod.mk.inj e
      rcases mul_eq_zero.1 e1 with h' | h'
      · have := seamSign_mul_self side
        rw [h', zero_mul] at this
        exact zero_ne_one this
      · exact (J.deriv_pos w hmem).ne' h'
    · filter_upwards [Ioo_mem_nhds (J.start_lt.trans_le h1) h2] with u hu
      rw [J.seg_mid hz₀ (Ioo_subset_Icc_self hu), Circle.exp_zero]
  · have hwc : J.reach < w := J.reach_lt.trans_le h2
    set U := J.legTime
    have hUc0 : ContDiff ℝ ∞ U := by
      show ContDiff ℝ ∞ fun u => 1 - J.speed * (1 - u)
      fun_prop
    have hmaps : MapsTo U (Icc J.reach 1) (Icc 0 1) := fun u hu =>
      ⟨J.leg_start.trans (J.strictMono_legTime.monotone
          ((J.start_lt.trans J.leave_lt).le.trans hu.1)),
        (J.strictMono_legTime.monotone hu.2).trans J.legTime_one.le⟩
    have hnhds : Icc J.reach 1 ∈ 𝓝[Icc (0 : ℝ) 1] w :=
      mem_of_superset (inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hwc)) self_mem_nhdsWithin)
        fun u hu => ⟨hu.1, hu.2.2⟩
    have heq : J.seg b leg =ᶠ[𝓝[Icc (0 : ℝ) 1] w] leg ∘ U := by
      filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds hwc)] with u hu
      exact J.seg_high hz₀ h hu
    have hUw : U w ∈ Icc (0 : ℝ) 1 := hmaps ⟨hwc.le, hw.2⟩
    refine ⟨(((h.smooth (U w) hUw).comp w hUc0.contMDiff.contMDiffAt.contMDiffWithinAt
      hmaps).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq heq (J.seg_high hz₀ h hwc.le), ?_⟩
    have hUd : HasDerivAt U J.speed w := by
      show HasDerivAt (fun u => 1 - J.speed * (1 - u)) J.speed w
      exact ((((hasDerivAt_id w).const_sub 1).const_mul J.speed).const_sub 1).congr_deriv (by ring)
    have h' := ((((h.smooth (U w) hUw).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp w
      hUd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hmaps).mono_of_mem_nhdsWithin
        hnhds).congr_of_eventuallyEq heq (J.seg_high hz₀ h hwc.le)
    rw [h'.mfderivWithin huniq]
    intro e
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) leg (Icc 0 1) (U w) ((1 : ℝ) • J.speed) = 0 at e
    have e' : J.speed • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) leg (Icc 0 1) (U w) (1 : ℝ) = 0 := by
      rw [← e]
      refine (map_smul _ J.speed (1 : ℝ)).symm.trans ?_
      exact congrArg _ (by simp)
    exact h.regular _ hUw ((smul_eq_zero.1 e').resolve_left J.speed_pos.ne')

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] h in
/-- The straight part meets the band up to its limit. -/
theorem line_mem_band {t : ℝ} (h0 : seamLimit side η - η ≤ t) (h1 : t ≤ seamLimit side η) :
    b (seamSign side * t, 1) ∈ b '' (Icc 0 η ×ˢ univ) := by
  refine ⟨(seamSign side * t, 1), ⟨?_, mem_univ _⟩, rfl⟩
  cases side <;> simp only [seamSign, seamLimit, Bool.false_eq_true, if_false, if_true,
    mem_Icc] at h0 h1 ⊢ <;> constructor <;> linarith

omit J in
/-- The straight part beyond the band is on the leg. -/
theorem line_mem_leg (hη : 0 < η) {t : ℝ} (h0 : seamLimit side η ≤ t) (h1 : t ≤ τ u₀) :
    ∃ u ∈ Icc 0 u₀, τ u = t ∧ leg u = b (seamSign side * t, 1) := by
  have hT : 0 ≤ seamLimit side η := by cases side <;> simp [seamLimit, hη.le]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc h.pos.le
    h.smooth_coord.continuousOn
    (show t ∈ Icc (τ 0) (τ u₀) from ⟨h.coord_zero.le.trans (hT.trans h0), h1⟩)
  exact ⟨u, hu, e, by rw [h.line u hu, e]⟩

include hz₀ in
/-- **The segment is embedded.** -/
theorem seg_injOn (hinj : InjOn b (Ioo (-δ) δ ×ˢ univ)) (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = η) (hηδ : η < δ) :
    InjOn (J.seg b leg) (Icc 0 1) := by
  have hφm := strictMono_of_deriv_pos hφd
  have hη : 0 < η := hφ1 ▸ hφ0 ▸ hφm one_pos
  have hsign : ∀ {t t' : ℝ}, seamSign side * t = seamSign side * t' → t = t' := fun e => by
    refine mul_left_cancel₀ (fun h' => ?_) e
    have := seamSign_mul_self side
    rw [h', zero_mul] at this
    exact zero_ne_one this
  have hbinj : ∀ {t t' : ℝ} {z z' : Circle}, |t| < δ → |t'| < δ → b (t, z) = b (t', z') →
      t = t' ∧ z = z' := fun {t t' z z'} h1 h2 e =>
    Prod.mk.inj (hinj ⟨abs_lt.1 h1, mem_univ _⟩ ⟨abs_lt.1 h2, mem_univ _⟩ e)
  have hflip : ∀ {w}, w ∈ Icc (0 : ℝ) 1 → |φ (flipHeight side (seamFlipTime z₀ w))| < δ ∧
      seamFlipTime z₀ w ∈ Icc (-1 : ℝ) 1 := fun {w} hw => by
    obtain ⟨hs0, hs1⟩ := seamFlipTime_mem hz₀ hw
    have hs : seamFlipTime z₀ w ≤ 1 := hs1.trans (by norm_num)
    obtain ⟨h0, h9⟩ := squeezed_mem hφd hφ0 hφ1 side hs
    refine ⟨?_, by linarith [(seamAngle_start hz₀).1], hs⟩
    rw [abs_of_nonneg h0]
    linarith
  have hlow : ∀ w ∈ Icc (0 : ℝ) 1, w ≤ J.stop → ∀ w' ∈ Icc (0 : ℝ) 1, J.stop < w' →
      J.seg b leg w ≠ J.seg b leg w' := by
    intro w hw hwc w' hw' h' e
    have hu' := J.legTime_mem h' hw'.2
    rw [J.seg_high hz₀ h (J.reach_lt.le.trans h'.le)] at e
    rcases le_or_gt w J.start with hwa | hwa
    · refine h.outside _ hu' ⟨(φ (flipHeight side (seamFlipTime z₀ w)),
          Circle.exp (flipTurn (seamFlipTime z₀ w))),
        ⟨squeezed_mem hφd hφ0 hφ1 side (hflip hw).2.2, mem_univ _⟩, ?_⟩
      rw [← e, J.seg_low hz₀ (hwa.trans J.start_lt.le)]
      rfl
    · rw [J.seg_mid hz₀ ⟨hwa.le, hwc⟩] at e
      rcases le_total (J.coord w) (seamLimit side η) with hle | hle
      · exact h.outside _ hu' (e ▸ line_mem_band (J.coord_lower w ⟨hwa.le, hwc⟩) hle)
      · obtain ⟨u, hu, -, hul⟩ := line_mem_leg h hη hle (J.coord_upper w ⟨hwa.le, hwc⟩)
        exact (hu.2.trans_lt hu'.1).ne (h.injOn ⟨hu.1, hu.2.trans h.le_one⟩
          ⟨h.pos.le.trans hu'.1.le, hu'.2⟩ (hul.trans e))
  have hmid : ∀ w ∈ Icc (0 : ℝ) 1, w ≤ J.start → ∀ w' ∈ Icc J.start J.stop,
      J.seg b leg w = J.seg b leg w' → w = w' := by
    intro w hw hwa w' hw' e
    rw [J.seg_low hz₀ (hwa.trans J.start_lt.le), J.seg_mid hz₀ hw'] at e
    obtain ⟨et, -⟩ := hbinj (hflip hw).1 (abs_sign_mul_lt hη hηδ h.coord_lt
      (J.coord_lower w' hw') (J.coord_upper w' hw')) e
    set F := squeezedReach φ side with hF
    have hFw : F (seamFlipTime z₀ w) = J.coord w' := by
      show seamSign side * φ (flipHeight side (seamFlipTime z₀ w)) = _
      rw [et, ← mul_assoc, seamSign_mul_self, one_mul]
    have hSa : seamFlipTime z₀ J.start = 4 / 5 := J.flip_start
    have hHa : J.coord J.start = F (4 / 5) := by
      rw [J.coord_low _ ⟨le_rfl, J.start_lt.le⟩]
      exact congrArg F hSa
    have hle : F (seamFlipTime z₀ w) ≤ J.coord J.start :=
      hHa.symm ▸ monotoneOn_squeezedReach hφ hφd side (hflip hw).2.2
        (show (4 / 5 : ℝ) ≤ 1 by norm_num) (hSa ▸ (strictMono_seamFlipTime hz₀).monotone hwa)
    have hw'a : w' = J.start := le_antisymm ((J.strictMonoOn_coord.le_iff_le hw'
      ⟨le_rfl, J.start_lt_stop.le⟩).1 (hFw ▸ hle)) hw'.1
    subst hw'a
    refine le_antisymm hwa (not_lt.1 fun hlt => ?_)
    have hFs := strictMonoOn_squeezedReach hφ hφd side
    rcases le_or_gt (seamFlipTime z₀ w) (1 / 2) with hs | hs
    · have hA2 : F (seamFlipTime z₀ w) < F (4 / 5) :=
        (le_of_eq (show F (seamFlipTime z₀ w) = F (1 / 2) by
          rw [hF, squeezedReach, squeezedReach, flipHeight_of_le side hs,
            flipHeight_of_le side le_rfl])).trans_lt
          (hFs ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
      exact hA2.ne (hFw.trans hHa)
    · exact (hFs ⟨hs.le, (hflip hw).2.2⟩ ⟨by norm_num, by norm_num⟩
        (hSa ▸ strictMono_seamFlipTime hz₀ hlt)).ne (hFw.trans hHa)
  intro w hw w' hw' e
  rcases le_or_gt w J.stop with hwc | hwc <;> rcases le_or_gt w' J.stop with hwc' | hwc'
  · rcases le_or_gt w J.start with hwa | hwa <;> rcases le_or_gt w' J.start with hwa' | hwa'
    · rw [J.seg_low hz₀ (hwa.trans J.start_lt.le), J.seg_low hz₀ (hwa'.trans J.start_lt.le)] at e
      obtain ⟨et, ez⟩ := hbinj (hflip hw).1 (hflip hw').1 e
      have ht := eq_of_circleExp_eq ez (by
        obtain ⟨p0, p1⟩ := flipTurn_mem_Icc (hflip hw).2
        obtain ⟨q0, q1⟩ := flipTurn_mem_Icc (hflip hw').2
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      exact (strictMono_seamFlipTime hz₀).injective
        (flipHeight_inj (hflip hw).2.2 (hflip hw').2.2 (hφm.injective et) ht).2
    · exact hmid w hw hwa w' ⟨hwa'.le, hwc'⟩ e
    · exact (hmid w' hw' hwa' w ⟨hwa.le, hwc⟩ e.symm).symm
    · rw [J.seg_mid hz₀ ⟨hwa.le, hwc⟩, J.seg_mid hz₀ ⟨hwa'.le, hwc'⟩] at e
      obtain ⟨et, -⟩ := hbinj
        (abs_sign_mul_lt hη hηδ h.coord_lt (J.coord_lower w ⟨hwa.le, hwc⟩)
          (J.coord_upper w ⟨hwa.le, hwc⟩))
        (abs_sign_mul_lt hη hηδ h.coord_lt (J.coord_lower w' ⟨hwa'.le, hwc'⟩)
          (J.coord_upper w' ⟨hwa'.le, hwc'⟩)) e
      exact J.strictMonoOn_coord.injOn ⟨hwa.le, hwc⟩ ⟨hwa'.le, hwc'⟩ (hsign et)
  · exact absurd e (hlow w hw hwc w' hw' hwc')
  · exact absurd e.symm (hlow w' hw' hwc' w hw hwc)
  · rw [J.seg_high hz₀ h (J.reach_lt.le.trans hwc.le),
      J.seg_high hz₀ h (J.reach_lt.le.trans hwc'.le)] at e
    have hmem : ∀ {u}, J.stop < u → u ≤ 1 → J.legTime u ∈ Icc (0 : ℝ) 1 := fun h0 h1 =>
      ⟨h.pos.le.trans (J.legTime_mem h0 h1).1.le, (J.legTime_mem h0 h1).2⟩
    exact J.strictMono_legTime.injective (h.injOn (hmem hwc hw.2) (hmem hwc' hw'.2) e)

include hz₀ in
/-- **The points of the segment.** -/
theorem image_seg (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = η) :
    J.seg b leg '' Icc 0 1 = squeezedFlip b φ side '' Icc (seamAngle z₀) 1 ∪
      leg '' {u ∈ Icc (0 : ℝ) 1 | seamLimit side η ≤ τ u ∨ u₀ < u} := by
  have hη : 0 < η := hφ1 ▸ hφ0 ▸ strictMono_of_deriv_pos hφd one_pos
  have hSm := strictMono_seamFlipTime hz₀
  have hs0 := seamAngle_start hz₀
  have hτm := strictMonoOn_legCoord h
  have hTη : seamLimit side η ≤ η := by cases side <;> simp [seamLimit, hη.le]
  set F := squeezedReach φ side
  have hSa : seamFlipTime z₀ J.start = 4 / 5 := J.flip_start
  have hHa : J.coord J.start = F (4 / 5) := by
    rw [J.coord_low _ ⟨le_rfl, J.start_lt.le⟩]
    exact congrArg F hSa
  have hHc : J.coord J.stop = τ u₀ := by
    rw [J.coord_high _ ⟨J.reach_lt.le, le_rfl⟩, J.leg_stop]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rcases le_or_gt w J.start with hwa | hwa
    · obtain ⟨h0, h1⟩ := seamFlipTime_mem hz₀ hw
      exact Or.inl ⟨_, ⟨h0, h1.trans (by norm_num)⟩, (J.seg_low hz₀ (hwa.trans J.start_lt.le)).symm⟩
    rcases le_or_gt w J.stop with hwc | hwc
    · rw [J.seg_mid hz₀ ⟨hwa.le, hwc⟩]
      rcases le_total (J.coord w) (seamLimit side η) with hle | hle
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 1 by norm_num)
          (fun s hs => (contDiffAt_squeezedReach hφ side hs.2).continuousAt.continuousWithinAt)
          (show J.coord w ∈ Icc (F (4 / 5)) (F 1) from
            ⟨hHa ▸ J.strictMonoOn_coord.monotoneOn ⟨le_rfl, J.start_lt_stop.le⟩ ⟨hwa.le, hwc⟩
              hwa.le, hle.trans (squeezedReach_one hφ0 hφ1 side).ge⟩)
        exact Or.inl ⟨s, ⟨by linarith [hs.1, hs0.2], hs.2⟩,
          by rw [squeezedFlip_eq_line hs.1, e]⟩
      · obtain ⟨u, hu, eu, hul⟩ := line_mem_leg h hη hle (J.coord_upper w ⟨hwa.le, hwc⟩)
        exact Or.inr ⟨u, ⟨⟨hu.1, hu.2.trans h.le_one⟩, Or.inl (eu ▸ hle)⟩, hul⟩
    · rw [J.seg_high hz₀ h (J.reach_lt.le.trans hwc.le)]
      obtain ⟨h0, h1⟩ := J.legTime_mem hwc hw.2
      exact Or.inr ⟨_, ⟨⟨h.pos.le.trans h0.le, h1⟩, Or.inr h0⟩, rfl⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨u, ⟨hu, hu'⟩, rfl⟩)
    · rcases le_or_gt s (4 / 5) with hle | hlt
      · have hk : 0 < 19 / 20 - seamAngle z₀ := by linarith [hs0.2]
        have e : seamFlipTime z₀ ((s - seamAngle z₀) / (19 / 20 - seamAngle z₀)) = s := by
          simp only [seamFlipTime]
          rw [mul_div_cancel₀ _ hk.ne']
          ring
        have hwa : (s - seamAngle z₀) / (19 / 20 - seamAngle z₀) ≤ J.start :=
          hSm.le_iff_le.1 (by rw [e, hSa]; exact hle)
        exact ⟨_, ⟨div_nonneg (by linarith [hs.1]) hk.le,
          hwa.trans (J.start_lt_stop.le.trans J.stop_le)⟩,
          by rw [J.seg_low hz₀ (hwa.trans J.start_lt.le), e]⟩
      · obtain ⟨w, hw, e⟩ := intermediate_value_Icc J.start_lt_stop.le
          (fun w hw => (J.smooth w hw).continuousAt.continuousWithinAt)
          (show F s ∈ Icc (J.coord J.start) (J.coord J.stop) from
            ⟨hHa ▸ monotoneOn_squeezedReach hφ hφd side (show (4 / 5 : ℝ) ≤ 1 by norm_num) hs.2
              hlt.le, hHc ▸ ((squeezedReach_mem hφd hφ0 hφ1 side hs.2).2.trans
                (hTη.trans h.band_lt.le))⟩)
        exact ⟨w, ⟨J.start_pos.le.trans hw.1, hw.2.trans J.stop_le⟩,
          by rw [J.seg_mid hz₀ hw, e, squeezedFlip_eq_line hlt.le]⟩
    · rcases le_or_gt u u₀ with hle | hlt
      · obtain ⟨w, hw, e⟩ := intermediate_value_Icc J.start_lt_stop.le
          (fun w hw => (J.smooth w hw).continuousAt.continuousWithinAt)
          (show τ u ∈ Icc (J.coord J.start) (J.coord J.stop) from
            ⟨hHa ▸ ((squeezedReach_mem hφd hφ0 hφ1 side (by norm_num)).2.trans
              (hu'.resolve_right (not_lt.2 hle))),
              hHc ▸ hτm.monotoneOn ⟨hu.1, hle⟩ ⟨h.pos.le, le_rfl⟩ hle⟩)
        exact ⟨w, ⟨J.start_pos.le.trans hw.1, hw.2.trans J.stop_le⟩,
          by rw [J.seg_mid hz₀ hw, e, h.line u ⟨hu.1, hle⟩]⟩
      · have e : J.legTime (1 - (1 - u) / J.speed) = u := by
          simp only [legTime, sub_sub_cancel]
          rw [mul_div_cancel₀ _ J.speed_pos.ne']
          ring
        have hcw : J.stop ≤ 1 - (1 - u) / J.speed := J.strictMono_legTime.le_iff_le.1 (by
          rw [e]
          exact J.leg_stop.le.trans hlt.le)
        exact ⟨_, ⟨(J.start_pos.le.trans J.start_lt_stop.le).trans hcw,
            sub_le_self _ (div_nonneg (by linarith [hu.2]) J.speed_pos.le)⟩,
          by rw [J.seg_high hz₀ h (J.reach_lt.le.trans hcw), e]⟩

end SeamJoin

/-- **A leg of a bubble continued to a leg of a piece.**  The bubble is squeezed into the band
between the seam and the depth `η`. -/
theorem exists_seamSegment (hb : ∀ t z, |t| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z))
    (hinj : InjOn b (Ioo (-δ) δ ×ˢ univ)) (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = η) (hηδ : η < δ) (hz₀ : z₀ ∈ Icc (0 : ℝ) 1)
    (h : IsSeamLeg b δ η side leg τ u₀) :
    ∃ seg : ℝ → Y, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ seg (Icc 0 1) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) seg (Icc 0 1) w 1 ≠ 0) ∧
      InjOn seg (Icc 0 1) ∧
      (∃ k > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w ≤ ε,
        seg w = b (φ (seamHeight (legPlace side)), Circle.exp (seamAngle z₀ + k * w))) ∧
      (∃ k > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w ≥ 1 - ε, seg w = leg (1 - k * (1 - w))) ∧
      seg '' Icc 0 1 = squeezedFlip b φ side '' Icc (seamAngle z₀) 1 ∪
        leg '' {u ∈ Icc (0 : ℝ) 1 | seamLimit side η ≤ τ u ∨ u₀ < u} ∧
      ∀ w ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 2,
        seg w = b (φ (seamHeight p), Circle.exp (seamAngle z)) →
          p = legPlace side ∧ z₀ ≤ z ∧ (z = z₀ ↔ w = 0) := by
  obtain ⟨u₂, h₂, hat, hset⟩ :=
    h.exists_inner hinj (hφ1 ▸ hφ0 ▸ strictMono_of_deriv_pos hφd one_pos)
  rw [← hset]
  clear hset h
  obtain ⟨J⟩ := exists_seamJoin hφ hφd hφ0 hφ1 hz₀ h₂ hat
  rename' h₂ => h, u₂ => u₀
  set k := 19 / 20 - seamAngle z₀
  have hs0 := seamAngle_start hz₀
  have hk : 0 < k := by simp only [k]; linarith [hs0.2]
  have hφm := strictMono_of_deriv_pos hφd
  have hη : 0 < η := hφ1 ▸ hφ0 ▸ hφm one_pos
  have hinj' := J.seg_injOn (hz₀ := hz₀) h hinj hφ hφd hφ0 hφ1 hηδ
  have himage := J.image_seg (hz₀ := hz₀) h hφ hφd hφ0 hφ1
  have hnear : ∀ w ≤ min J.start ((1 / 2 - seamAngle z₀) / k),
      J.seg b leg w = b (φ (seamHeight (legPlace side)), Circle.exp (seamAngle z₀ + k * w)) := by
    intro w hw
    have h2 : seamFlipTime z₀ w ≤ 1 / 2 := by
      have := (le_div_iff₀ hk).1 (hw.trans (min_le_right _ _))
      simp only [seamFlipTime, k] at this ⊢
      linarith
    rw [J.seg_low hz₀ ((hw.trans (min_le_left _ _)).trans J.start_lt.le)]
    show b _ = _
    rw [flipHeight_eq_seamHeight side h2, flipTurn_of_le (by linarith)]
    rfl
  refine ⟨J.seg b leg, fun w hw => (J.seg_regular (hz₀ := hz₀) h hb hφ hφd hφ0 hφ1 hηδ hw).1,
    fun w hw => (J.seg_regular (hz₀ := hz₀) h hb hφ hφd hφ0 hφ1 hηδ hw).2, hinj',
    ⟨k, hk, _, lt_min J.start_pos (div_pos (by linarith [hs0.2]) hk), hnear⟩,
    ⟨J.speed, J.speed_pos, 1 - J.reach, by linarith [J.reach_lt, J.stop_le],
      fun w hw => J.seg_high hz₀ h (by linarith)⟩, himage, ?_⟩
  intro w hw p hp z hz e
  obtain ⟨p0, p1⟩ := seamHeight_mem hp
  obtain ⟨z0, z1⟩ := seamAngle_mem hz
  have ht0 : 0 < φ (seamHeight p) := hφ0 ▸ hφm (by linarith)
  have ht1 : φ (seamHeight p) < η := hφ1 ▸ hφm (by linarith)
  have htδ : φ (seamHeight p) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  rcases himage.subset (mem_image_of_mem _ hw) with ⟨s, hs, e'⟩ | ⟨u, ⟨hu, hu'⟩, e'⟩
  · obtain ⟨h0, h9⟩ := squeezed_mem hφd hφ0 hφ1 side hs.2
    obtain ⟨et, ez⟩ := Prod.mk.inj (hinj ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      ⟨htδ, mem_univ _⟩ (e'.trans e))
    have hh := hφm.injective et
    obtain ⟨q0, q1⟩ := flipTurn_mem_Icc (s := s) ⟨by linarith [hs.1, hs0.1], hs.2⟩
    have htw := eq_of_circleExp_eq ez (abs_le.2 ⟨by linarith, by linarith⟩)
    have hs2 : s ≤ 2 / 5 := not_lt.1 fun h' => flipHeight_notMem_of_flipTurn_le side h' hs.2
      (by linarith) (hh ▸ seamHeight_mem hp)
    rw [flipHeight_eq_seamHeight side (by linarith)] at hh
    rw [flipTurn_of_le (by linarith)] at htw
    have hz' : z₀ ≤ z := by
      have := hs.1
      rw [htw] at this
      simp only [seamAngle] at this
      linarith
    have hp' : p = legPlace side := by simp only [seamHeight] at hh; linarith
    subst hp'
    have h0' : J.seg b leg 0 =
        b (φ (seamHeight (legPlace side)), Circle.exp (seamAngle z₀)) := by
      rw [hnear 0 (le_min J.start_pos.le (div_nonneg (by linarith [hs0.2]) hk.le)), mul_zero,
        add_zero]
    refine ⟨rfl, hz', fun hzz => hinj' hw ⟨le_rfl, zero_le_one⟩ (by rw [e, hzz, ← h0']),
      fun h' => ?_⟩
    subst h'
    have h3 := eq_of_circleExp_eq
      (Prod.mk.inj (hinj ⟨htδ, mem_univ _⟩ ⟨htδ, mem_univ _⟩ (e.symm.trans h0'))).2
      (abs_le.2 ⟨by linarith [hs0.2], by linarith [hs0.1]⟩)
    simp only [seamAngle] at h3
    linarith
  · exfalso
    rcases le_or_gt u u₀ with hle | hlt
    · have hT' : seamLimit side η ≤ τ u := hu'.resolve_right (not_lt.2 hle)
      rw [h.line u ⟨hu.1, hle⟩] at e'
      have hlow : seamLimit side η - η ≤ τ u := by linarith
      obtain ⟨et, -⟩ := Prod.mk.inj (hinj ⟨abs_lt.1 (SeamJoin.abs_sign_mul_lt hη hηδ h.coord_lt
        hlow ((SeamJoin.strictMonoOn_legCoord h).monotoneOn ⟨hu.1, hle⟩ ⟨h.pos.le, le_rfl⟩ hle)),
        mem_univ _⟩ ⟨htδ, mem_univ _⟩ (e'.trans e))
      cases side <;> simp only [seamSign, seamLimit, Bool.false_eq_true, if_false, if_true]
        at et hT' <;> linarith
    · exact h.outside u ⟨hlt, hu.2⟩
        ⟨_, ⟨⟨ht0.le, ht1.le⟩, mem_univ _⟩, (e'.trans e).symm⟩

end Joined

end FieldTheoryResults.RTDefect

end
