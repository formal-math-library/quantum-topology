/-
Bubbles and segments in bands along the seams of a union.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BandChart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BandRoom
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelUnion
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamSegment
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionNetwork

/-!
# Bubbles at the seams of a union

In a small band along every common circle the bubble is drawn by the chart of the band, and from
its two slots squeezed curves of the flip run into the legs of the two sides.

## Main definitions

* `FieldTheoryResults.RTDefect.SeamBands.IsRoom`: the bound on the depths of bubbles.
* `FieldTheoryResults.RTDefect.SeamBands.fill`: bubbles and segments for a profile.

## Main results

* `FieldTheoryResults.RTDefect.SeamBands.exists_isRoom`: every band has room.
* `FieldTheoryResults.RTDefect.SeamBands.image_fill_seg`: the points of the segments.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open DefectTQFT.Net (Plane)
open RibbonGraphB (unitSquare level)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The level at which the leg of a side leaves its bubble. -/
def slotLevel (s : Bool) : ℝ :=
  if s then 2 / 5 else 3 / 20

/-- It is a level of the square. -/
theorem slotLevel_mem (s : Bool) : slotLevel s ∈ Icc (0 : ℝ) 1 := by
  cases s <;> norm_num [slotLevel]

/-- The slot towards a side is at the place of its leg and that level. -/
theorem bubbleSlot_sideSlot (s : Bool) :
    bubbleSlot (sideSlot s) = !₂[legPlace s, slotLevel s] := by
  cases s <;> simp [sideSlot, bubbleSlot, legPlace, slotLevel]

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

omit [RightRigidCategory C] in
/-- At the place of a leg a bubble has no point above the slot. -/
theorem le_slotLevel_of_mem_image {z : Plane} (s : Bool)
    (hz : z ∈ (bubblePlanePart Y (subset_refl contentBox)).image) (hp : z 0 = legPlace s) :
    z 1 ≤ slotLevel s := by
  rcases hz with hz | hz <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz <;> obtain ⟨q, hq, rfl⟩ := hi
  · have key : ∀ c : BubbleCoupon,
        affineSquare (rectCorner (bubbleContent A) c) (rectBase (bubbleContent A) c)
            (rectHeight (bubbleContent A) c) q 0 = legPlace s →
          affineSquare (rectCorner (bubbleContent A) c) (rectBase (bubbleContent A) c)
            (rectHeight (bubbleContent A) c) q 1 ≤ slotLevel s := by
      intro c hp
      rw [affineSquare_rectCorner] at hp ⊢
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := rect_point_mem (bubbleContent A) c hq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
      rw [hp] at a1 a2
      revert a1 a2 a3 a4
      cases c <;> cases s <;> norm_num [legPlace, slotLevel]
    exact key i hp
  · obtain ⟨r, hr⟩ := i
    have e : (bubblePlanePart Y (subset_refl contentBox)).core ⟨r, hr⟩ q =
        straightLine (bubbleContent A) r q := rfl
    rw [e] at hp
    simp only [straightLine, PiLp.toLp_apply, Matrix.cons_val_zero] at hp
    exfalso
    cases r
    all_goals first
      | exact hr ⟨0, rfl⟩
      | exact hr ⟨1, rfl⟩
      | (cases s <;> norm_num [legPlace] at hp)

namespace SeamBands

variable {S : SeamPieces Y} (B : SeamBands S)

/-- The coordinate of a leg along its straight start. -/
def coord (l : S.Seam) (s : Bool) : ℝ → ℝ :=
  (B.leg_line l s).choose

/-- The end of the straight start of a leg. -/
def stop (l : S.Seam) (s : Bool) : ℝ :=
  (B.leg_line l s).choose_spec.choose

/-- The straight start of a leg. -/
theorem leg_start (l : S.Seam) (s : Bool) :
    0 < B.stop l s ∧ B.stop l s ≤ 1 ∧ ContDiffOn ℝ ∞ (B.coord l s) (Icc 0 (B.stop l s)) ∧
      (∀ u ∈ Icc 0 (B.stop l s), 0 < derivWithin (B.coord l s) (Icc 0 (B.stop l s)) u) ∧
      B.coord l s 0 = 0 ∧ B.coord l s (B.stop l s) < B.width ∧
      ∀ u ∈ Icc 0 (B.stop l s),
        S.legCurve l s u = B.band l (seamSign s * B.coord l s u, 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (B.leg_line l s).choose_spec.choose_spec
  refine ⟨h1, h2, h3, h4, h5, h6, fun u hu => (h7 u hu).trans ?_⟩
  cases s <;> rfl

/-- The coordinate of a leg increases along its straight start. -/
theorem strictMonoOn_coord (l : S.Seam) (s : Bool) :
    StrictMonoOn (B.coord l s) (Icc 0 (B.stop l s)) := by
  obtain ⟨-, -, h3, h4, -, -, -⟩ := B.leg_start l s
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h3.continuousOn fun u hu => ?_
  rw [interior_Icc] at hu
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
  exact h4 u (Ioo_subset_Icc_self hu)

/-- A bound below which the depths of the bubbles are small enough: up to it the bands lie in the
open strips and meet neither the points which stay nor the legs after their straight starts, and
the straight starts reach beyond it. -/
structure IsRoom (d : ℝ) : Prop where
  /-- The bound is positive. -/
  pos : 0 < d
  /-- It is in the bands. -/
  le : d ≤ B.width
  /-- The bands lie in the strips. -/
  strip : ∀ l t z, |t| < d → B.band l (t, z) ∈ S.openStrip l
  /-- They avoid the pieces. -/
  side : ∀ l t z i, |t| < d → B.band l (t, z) ∉ S.union.map i '' S.core i
  /-- They avoid the later parts of the legs. -/
  later : ∀ l s, ∀ u ∈ Icc (B.stop l s) 1, ∀ t z, |t| < d →
    S.legCurve l s u ≠ B.band l (t, z)
  /-- The straight starts reach beyond. -/
  reach : ∀ l s, d ≤ B.coord l s (B.stop l s)

/-- **Every band has room.** -/
theorem exists_isRoom : ∃ d, B.IsRoom d := by
  obtain ⟨d₀, hd₀, hle, hroom⟩ := B.exists_bandRoom
  choose d₁ hd₁ hleg using fun p : S.Seam × Bool =>
    B.exists_legCurve_avoid p.1 p.2 (B.leg_start p.1 p.2).1
  have hpos : ∀ p : S.Seam × Bool, 0 < min (d₁ p) (B.coord p.1 p.2 (B.stop p.1 p.2)) :=
    fun p => lt_min (hd₁ p) <| by
      have h := B.strictMonoOn_coord p.1 p.2 ⟨le_rfl, (B.leg_start p.1 p.2).1.le⟩
        ⟨(B.leg_start p.1 p.2).1.le, le_rfl⟩ (B.leg_start p.1 p.2).1
      rwa [(B.leg_start p.1 p.2).2.2.2.2.1] at h
  cases nonempty_fintype (S.Seam × Bool)
  obtain ⟨d₂, hd₂, hall⟩ : ∃ d₂ > (0 : ℝ), ∀ p : S.Seam × Bool,
      d₂ ≤ min (d₁ p) (B.coord p.1 p.2 (B.stop p.1 p.2)) := by
    rcases isEmpty_or_nonempty (S.Seam × Bool) with he | he
    · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : S.Seam × Bool =>
        min (d₁ p) (B.coord p.1 p.2 (B.stop p.1 p.2))
      exact ⟨_, hpos p₀, hp₀⟩
  refine ⟨min d₀ d₂, lt_min hd₀ hd₂, (min_le_left _ _).trans hle,
    fun l t z ht => (hroom l t z (ht.trans_le (min_le_left _ _))).1,
    fun l t z i ht => (hroom l t z (ht.trans_le (min_le_left _ _))).2 i,
    fun l s u hu t z ht => hleg (l, s) u hu t z
      (ht.trans_le ((min_le_right _ _).trans ((hall (l, s)).trans (min_le_left _ _)))),
    fun l s => (min_le_right _ _).trans ((hall (l, s)).trans (min_le_right _ _))⟩

variable {B} {d η : ℝ} {φ : ℝ → ℝ} (hB : B.IsRoom d) (hφ : IsBandProfile d η φ)

omit hB in
/-- A profile below the room is one below the width. -/
theorem profile_width (hB : B.IsRoom d) (hφ : IsBandProfile d η φ) :
    IsBandProfile B.width η φ :=
  ⟨hφ.pos, hφ.lt.trans_le hB.le, hφ.smooth, hφ.zero, hφ.one, hφ.deriv_pos⟩

include hB hφ

/-- A height in the band of the bubble is in the room. -/
theorem abs_lt_of_mem {t : ℝ} (ht : t ∈ Icc 0 η) : |t| < d :=
  abs_lt.2 ⟨by linarith [ht.1, hB.pos], ht.2.trans_lt hφ.lt⟩

/-- The legs are straight beside the bands of the bubbles. -/
theorem isSeamLeg (l : S.Seam) (s : Bool) :
    IsSeamLeg (B.band l) B.width η s (S.legCurve l s) (B.coord l s) (B.stop l s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := B.leg_start l s
  refine ⟨h1, h2, h3, h4, h5, hφ.lt.trans_le (hB.reach l s), h6, h7, fun u hu ⟨⟨t, z⟩, ht, e⟩ => ?_,
    S.contMDiffOn_legCurve l s, fun u hu => S.legCurve_regular l s hu, S.injOn_legCurve l s⟩
  exact hB.later l s u ⟨hu.1.le, hu.2⟩ t z (abs_lt_of_mem hB hφ ht.1) e.symm

omit hB in
/-- A point of the band of a bubble lies in its band. -/
theorem bandChart_eq {l : S.Seam} {z : Plane} (hz : z ∈ bandRoom) :
    ∃ t ∈ Icc 0 η, bandChart (B.band l) φ z =
      B.band l (t, Circle.exp (seamAngle (z 1))) :=
  ⟨_, Ioo_subset_Icc_self (hφ.mem_Ioo (seamHeight_mem_of_room hz).1), rfl⟩

/-- The bubble of a circle. -/
def bubbleAt (l : S.Seam) : LocalPart Y 2 (fun j => bandChart (B.band l) φ (bubbleSlot j))
    (fun j => drawDeriv (bandChart (B.band l) φ) bandRoom (bubbleSlot j) !₂[0, 1])
    (fun _ => true) (fun _ => A) :=
  bubblePart (isDrawingMap_bandChart (B.regular l) (profile_width hB hφ) (B.injOn l))
    contentBox_subset_bandRoom
    (isPositivePair_bandChart (B.regular l) (profile_width hB hφ) (B.injOn l) (B.positive l))
    fun _ hz => bandChart_mem_interior (B.regular l) (profile_width hB hφ)
      (contentBox_subset_bandRoom hz)

/-- Its points come from the square. -/
theorem mem_image_bubbleAt {l : S.Seam} {y : Y.carrier} (hy : y ∈ (bubbleAt hB hφ l).image) :
    ∃ z ∈ (bubblePlanePart Y (subset_refl contentBox)).image,
      bandChart (B.band l) φ z = y := by
  rw [show (bubbleAt hB hφ l).image = bandChart (B.band l) φ ''
      (bubblePlanePart Y (subset_refl contentBox)).image from
    PlanePart.image_toLocalPart (bubblePlanePart Y contentBox_subset_bandRoom)
      (isDrawingMap_bandChart (B.regular l) (profile_width hB hφ) (B.injOn l))
      (fun z hz a b hab => isPositivePair_bandChart (B.regular l) (profile_width hB hφ)
        (B.injOn l) (B.positive l) z hz a b (by simpa using hab)) _] at hy
  exact hy

/-- The segment towards a side. -/
theorem exists_segment (l : S.Seam) (s : Bool) :
    ∃ seg : ℝ → Y.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ seg (Icc 0 1) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) seg (Icc 0 1) w 1 ≠ 0) ∧
      InjOn seg (Icc 0 1) ∧
      (∃ k > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w ≤ ε, seg w =
        B.band l (φ (seamHeight (legPlace s)), Circle.exp (seamAngle (slotLevel s) + k * w))) ∧
      (∃ k > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w ≥ 1 - ε, seg w = S.legCurve l s (1 - k * (1 - w))) ∧
      seg '' Icc 0 1 = squeezedFlip (B.band l) φ s '' Icc (seamAngle (slotLevel s)) 1 ∪
        S.legCurve l s '' {u ∈ Icc (0 : ℝ) 1 |
          seamLimit s η ≤ B.coord l s u ∨ B.stop l s < u} ∧
      ∀ w ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 2,
        seg w = B.band l (φ (seamHeight p), Circle.exp (seamAngle z)) →
          p = legPlace s ∧ slotLevel s ≤ z ∧ (z = slotLevel s ↔ w = 0) :=
  exists_seamSegment (B.regular l) (B.injOn l) hφ.smooth hφ.deriv_pos hφ.zero hφ.one
    (hφ.lt.trans_le hB.le) (slotLevel_mem s) (isSeamLeg hB hφ l s)

/-- The segment towards a side. -/
def segment (l : S.Seam) (s : Bool) : ℝ → Y.carrier :=
  (exists_segment hB hφ l s).choose

/-- Its points. -/
theorem image_segment (l : S.Seam) (s : Bool) :
    segment hB hφ l s '' Icc 0 1 =
      squeezedFlip (B.band l) φ s '' Icc (seamAngle (slotLevel s)) 1 ∪
        S.legCurve l s '' {u ∈ Icc (0 : ℝ) 1 |
          seamLimit s η ≤ B.coord l s u ∨ B.stop l s < u} :=
  (exists_segment hB hφ l s).choose_spec.2.2.2.2.2.1

/-- It ends where the leg ends. -/
theorem segment_one (l : S.Seam) (s : Bool) :
    segment hB hφ l s 1 = S.legCurve l s 1 := by
  obtain ⟨-, -, -, -, ⟨k, -, ε, hε, h⟩, -, -⟩ := (exists_segment hB hφ l s).choose_spec
  exact (h 1 (by linarith)).trans (by rw [sub_self, mul_zero, sub_zero])

/-- A point of a segment is in the band of the bubble or on the leg after it. -/
theorem segment_cases (l : S.Seam) (s : Bool) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    (∃ σ ∈ Icc (seamAngle (slotLevel s)) 1,
        segment hB hφ l s w = squeezedFlip (B.band l) φ s σ) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (seamLimit s η ≤ B.coord l s u ∨ B.stop l s < u) ∧
        segment hB hφ l s w = S.legCurve l s u := by
  rcases (image_segment hB hφ l s).subset (mem_image_of_mem _ hw) with
    ⟨σ, hσ, e⟩ | ⟨u, ⟨hu, hu'⟩, e⟩
  exacts [Or.inl ⟨σ, hσ, e.symm⟩, Or.inr ⟨u, hu, hu', e.symm⟩]

omit hB in
/-- Squeezed curves of the flip stay in the bands of the bubbles. -/
theorem squeezedFlip_mem (s : Bool) {σ : ℝ} (hσ : σ ≤ 1) :
    φ (flipHeight s σ) ∈ Icc 0 η :=
  squeezed_mem hφ.deriv_pos hφ.zero hφ.one s hσ

/-- Segments of the two sides do not meet. -/
theorem segment_ne {l : S.Seam} {w w' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hw' : w' ∈ Icc (0 : ℝ) 1) :
    segment hB hφ l false w ≠ segment hB hφ l true w' := by
  have hsep : ∀ {σ σ' : ℝ}, σ ≤ 1 → σ' ≤ 1 →
      φ (flipHeight false σ) < φ (flipHeight true σ') := fun h h' => by
    have h1 := flipHeight_mem false h
    have h2 := flipHeight_mem true h'
    simp only [Bool.false_eq_true, if_false, if_true, mem_Icc] at h1 h2
    exact hφ.strictMono (by linarith)
  have hinj : ∀ {t t' : ℝ} {z z' : Circle}, |t| < B.width → |t'| < B.width →
      B.band l (t, z) = B.band l (t', z') → t = t' := fun h h' e =>
    (Prod.mk.inj (B.injOn l ⟨abs_lt.1 h, mem_univ _⟩ ⟨abs_lt.1 h', mem_univ _⟩ e)).1
  have hwd : ∀ {t : ℝ}, t ∈ Icc 0 η → |t| < B.width := fun h =>
    (abs_lt_of_mem hB hφ h).trans_le hB.le
  intro e
  rcases segment_cases hB hφ l false hw with ⟨σ, hσ, e₁⟩ | ⟨u, hu, hu', e₁⟩ <;>
    rcases segment_cases hB hφ l true hw' with ⟨σ', hσ', e₂⟩ | ⟨u', hu₂, hu₂', e₂⟩ <;>
    rw [e₁, e₂] at e
  · exact (hsep hσ.2 hσ'.2).ne (hinj (hwd (squeezedFlip_mem hφ _ hσ.2))
      (hwd (squeezedFlip_mem hφ _ hσ'.2)) e)
  · rcases le_or_gt u' (B.stop l true) with h | h
    · obtain ⟨-, -, -, -, h5, h6, h7⟩ := B.leg_start l true
      rw [h7 u' ⟨hu₂.1, h⟩] at e
      have hge : η ≤ B.coord l true u' := hu₂'.resolve_right (not_lt.2 h)
      have hlt : B.coord l true u' ≤ B.coord l true (B.stop l true) :=
        (B.strictMonoOn_coord l true).monotoneOn ⟨hu₂.1, h⟩
          ⟨(B.leg_start l true).1.le, le_rfl⟩ h
      have ht := hinj (hwd (squeezedFlip_mem hφ _ hσ.2)) (abs_lt.2
        ⟨by simp only [seamSign, if_true]; linarith [hφ.pos, B.width_pos],
          by simp only [seamSign, if_true]; linarith⟩) e
      have h1 := flipHeight_mem false hσ.2
      simp only [Bool.false_eq_true, if_false, mem_Icc] at h1
      have h2 : φ (flipHeight false σ) < η := hφ.one ▸ hφ.strictMono (by linarith)
      simp only [seamSign, if_true, one_mul] at ht
      linarith
    · exact hB.later l true u' ⟨h.le, hu₂.2⟩ _ _
        (abs_lt_of_mem hB hφ (squeezedFlip_mem hφ _ hσ.2)) e.symm
  · rcases le_or_gt u (B.stop l false) with h | h
    · obtain ⟨-, -, -, -, h5, h6, h7⟩ := B.leg_start l false
      rw [h7 u ⟨hu.1, h⟩] at e
      have hge : 0 ≤ B.coord l false u := h5 ▸
        (B.strictMonoOn_coord l false).monotoneOn ⟨le_rfl, (B.leg_start l false).1.le⟩
          ⟨hu.1, h⟩ hu.1
      have hlt : B.coord l false u ≤ B.coord l false (B.stop l false) :=
        (B.strictMonoOn_coord l false).monotoneOn ⟨hu.1, h⟩
          ⟨(B.leg_start l false).1.le, le_rfl⟩ h
      have ht := hinj (abs_lt.2
        ⟨by simp only [seamSign, Bool.false_eq_true, if_false]; linarith,
          by simp only [seamSign, Bool.false_eq_true, if_false]; linarith [B.width_pos]⟩)
        (hwd (squeezedFlip_mem hφ _ hσ'.2)) e
      have h1 := flipHeight_mem true hσ'.2
      simp only [if_true, mem_Icc] at h1
      have h2 : 0 < φ (flipHeight true σ') := hφ.zero ▸ hφ.strictMono (by linarith)
      simp only [seamSign, Bool.false_eq_true, if_false] at ht
      linarith
    · exact hB.later l false u ⟨h.le, hu.2⟩ _ _
        (abs_lt_of_mem hB hφ (squeezedFlip_mem hφ _ hσ'.2)) e
  · rcases S.union.eq_cases ⟨_, _⟩ ⟨_, _⟩ e with he | ⟨m, r, z, he, he'⟩
    · exact S.own_ne l (congrArg Sigma.fst he)
    · have key : ∀ {s : Bool} {v : ℝ}, v ∈ Icc (0 : ℝ) 1 →
          (⟨S.union.own m (if s then !r else r), S.union.rim m (if s then !r else r) z⟩ :
            Σ i, (S.sheet i).carrier) = ⟨S.union.own l s, ((S.net _).strand (S.leg l s) v).1⟩ →
          v = 0 := fun {s v} hv h => by
        refine hv.1.eq_or_lt.elim Eq.symm fun h0 => absurd h (S.ne_rim_of_interior
          (((S.isFRS _).2.1.1 _ (isPlanar_of_isEmpty _)).2 v ⟨h0, hv.2⟩) _ _ _)
      obtain rfl := key (s := false) hu he.symm
      obtain rfl := key (s := true) hu₂ he'.symm
      have h' : η ≤ B.coord l true 0 := hu₂'.resolve_right
        (not_lt.2 (B.leg_start l true).1.le)
      rw [(B.leg_start l true).2.2.2.2.1] at h'
      linarith [hφ.pos]

/-- **Bubbles and segments in the bands for a profile.** -/
def fill : SeamFill S where
  bubblePt l j := bandChart (B.band l) φ (bubbleSlot j)
  bubbleVec l j := drawDeriv (bandChart (B.band l) φ) bandRoom (bubbleSlot j) !₂[0, 1]
  bubble l := bubbleAt hB hφ l
  bubble_shape l c := bubblePart_legs_cases _ _ _ _ c
  bubble_colour _ _ := rfl
  bubble_inner l r := by
    obtain ⟨⟨c, -, hc⟩, h⟩ := bubblePart_inner_legs (Y := Y) _ _ _ _ r
    exact ⟨⟨c, hc⟩, h⟩
  bubble_connected l := isPreconnected_image_bubblePart _ _ _ _
  bubble_strip l y hy := by
    obtain ⟨z, hz, rfl⟩ := mem_image_bubbleAt hB hφ hy
    obtain ⟨t, ht, e⟩ := bandChart_eq hφ (l := l)
      (contentBox_subset_bandRoom ((bubblePlanePart Y (subset_refl _)).image_subset hz))
    exact e ▸ hB.strip l t _ (abs_lt_of_mem hB hφ ht)
  bubble_side l i := Set.disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, hz, rfl⟩ := mem_image_bubbleAt hB hφ hy
    obtain ⟨t, ht, e⟩ := bandChart_eq hφ (l := l)
      (contentBox_subset_bandRoom ((bubblePlanePart Y (subset_refl _)).image_subset hz))
    rw [S.image_side, e] at hy'
    exact hB.side l t _ i (abs_lt_of_mem hB hφ ht) hy'
  seg := segment hB hφ
  seg_smooth l s := (exists_segment hB hφ l s).choose_spec.1
  seg_regular l s := (exists_segment hB hφ l s).choose_spec.2.1
  seg_strip l s w hw := by
    rcases segment_cases hB hφ l s hw with ⟨σ, hσ, e⟩ | ⟨u, hu, -, e⟩ <;> rw [e]
    · exact hB.strip l _ _ (abs_lt_of_mem hB hφ (squeezedFlip_mem hφ s hσ.2))
    · exact S.legCurve_mem_openStrip l s hu
  seg_injective l s s' w hw w' hw' e := by
    obtain rfl : s = s' := by
      cases s <;> cases s'
      · rfl
      · exact absurd e (segment_ne hB hφ hw hw')
      · exact absurd e.symm (segment_ne hB hφ hw' hw)
      · rfl
    exact ⟨rfl, (exists_segment hB hφ l s).choose_spec.2.2.1 hw hw' e⟩
  seg_zero l s := by
    obtain ⟨-, -, -, ⟨c, -, ε, hε, h⟩, -⟩ := (exists_segment hB hφ l s).choose_spec
    refine (h 0 hε.le).trans ?_
    show _ = bandChart (B.band l) φ (bubbleSlot (sideSlot s))
    simp [bubbleSlot_sideSlot, bandChart]
  seg_velocity_zero l s := by
    obtain ⟨-, -, -, ⟨c, hc, ε, hε, h⟩, -⟩ := (exists_segment hB hφ l s).choose_spec
    refine ⟨c * (10 / 3), by positivity, ?_⟩
    set z₀ : Plane := !₂[legPlace s, slotLevel s] with hz₀
    set γ : ℝ → Plane := fun w => z₀ + (w * (c * (10 / 3))) • !₂[0, 1] with hγ
    have hev : segment hB hφ l s =ᶠ[𝓝 0] bandChart (B.band l) φ ∘ γ := by
      filter_upwards [Iic_mem_nhds hε] with w hw
      refine (h w hw).trans ?_
      simp only [γ, z₀, bandChart, comp_apply, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero, mul_one]
      refine congrArg (fun a => B.band l (φ (seamHeight (legPlace s)), Circle.exp a)) ?_
      simp only [seamAngle]
      ring
    have hroom : γ 0 ∈ bandRoom := by
      refine contentBox_subset_bandRoom ?_
      simp only [γ, z₀, zero_mul, zero_smul, add_zero, contentBox, mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by cases s <;> norm_num [legPlace], slotLevel_mem s⟩
    have hγd : HasDerivAt γ ((c * (10 / 3)) • !₂[0, 1]) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const _).smul_const _).const_add _ |>.congr_deriv
        (by rw [one_mul])
    have hD := isDrawingMap_bandChart (B.regular l) (profile_width hB hφ) (B.injOn l)
    have hΦ := ((hD.hasMFDerivWithinAt hroom).hasMFDerivAt (isOpen_bandRoom.mem_nhds hroom)).comp 0
      hγd.hasFDerivAt.hasMFDerivAt
    have hz : γ 0 = bubbleSlot (sideSlot s) := by
      rw [bubbleSlot_sideSlot]
      simp [γ, z₀]
    have hsw : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (segment hB hφ l s) (Icc 0 1) 0 = _ :=
      (hΦ.congr_of_eventuallyEq hev).hasMFDerivWithinAt.mfderivWithin
        ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.2 zero_le_one)).uniqueMDiffWithinAt
    refine (DFunLike.congr_fun hsw (1 : ℝ)).trans ?_
    show drawDeriv (bandChart (B.band l) φ) bandRoom (γ 0) ((1 : ℝ) • ((c * (10 / 3)) • _)) = _
    rw [one_smul, map_smul, hz]
  seg_one l s := segment_one hB hφ l s
  seg_velocity_one l s := by
    obtain ⟨-, -, -, -, ⟨c, hc, ε, hε, h⟩, -⟩ := (exists_segment hB hφ l s).choose_spec
    refine ⟨c, hc, ?_⟩
    set a : ℝ → ℝ := fun w => 1 - c * (1 - w)
    set t : Set ℝ := Icc (max (1 - ε) (1 - c⁻¹)) 1 with ht
    have hlo : max (1 - ε) (1 - c⁻¹) < 1 :=
      max_lt (by linarith) (by linarith [inv_pos.2 hc])
    have hlo0 : Icc 0 1 ∩ t ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi (max (1 - ε) (1 - c⁻¹)), isOpen_Ioi,
        hlo, fun w hw => ⟨hw.1.le, hw.2.2⟩⟩)
    have hmaps : MapsTo a (Icc 0 1 ∩ t) (Icc 0 1) := fun w ⟨hw, hwt⟩ => by
      have h1 : c * (1 - w) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 - w ≤ c⁻¹ by linarith [le_max_right (1 - ε) (1 - c⁻¹), hwt.1]) hc.le
        rwa [mul_inv_cancel₀ hc.ne'] at this
      exact ⟨by simp only [a]; linarith,
        by simp only [a]; nlinarith [hw.2]⟩
    have had : HasDerivAt a c 1 := by
      simpa [a] using (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c).const_sub 1
    have ha1 : a 1 = 1 := by simp [a]
    have hleg := (((S.contMDiffOn_legCurve l s) (a 1) ⟨by rw [ha1]; exact zero_le_one,
      ha1.le⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hcomp := hleg.comp 1 (had.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt) hmaps
    have hseg : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (segment hB hφ l s) (Icc 0 1) 1 _ :=
      (hcomp.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun w hw => h w ((le_max_left _ _).trans hw.2.1))
          (h 1 (by linarith))).mono_of_mem_nhdsWithin hlo0
    refine (DFunLike.congr_fun (hseg.mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 1 (right_mem_Icc.2 zero_le_one)).uniqueMDiffWithinAt)
        (1 : ℝ)).trans ?_
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (S.legCurve l s) (Icc 0 1) (a 1) ((1 : ℝ) • c) = _
    rw [ha1, one_smul]
    exact (congrArg _ (mul_one c).symm).trans (map_smul _ c (1 : ℝ))
  seg_bubble l s w hw hy := by
    obtain ⟨z, hz, e⟩ := mem_image_bubbleAt hB hφ hy
    obtain ⟨h0, h1⟩ := (bubblePlanePart Y (subset_refl contentBox)).image_subset hz
    obtain ⟨hp, hle, hiff⟩ := (exists_segment hB hφ l s).choose_spec.2.2.2.2.2.2 w hw (z 0) h0
      (z 1) ⟨by linarith [h1.1], by linarith [h1.2]⟩ e.symm
    exact hiff.1 (le_antisymm (le_slotLevel_of_mem_image s hz hp) hle)
  seg_side l s i w hw hy := by
    rw [S.image_side] at hy
    rcases segment_cases hB hφ l s hw with ⟨σ, hσ, e⟩ | ⟨u, hu, -, e⟩ <;> rw [e] at hy
    · exact absurd hy (hB.side l _ _ i (abs_lt_of_mem hB hφ (squeezedFlip_mem hφ s hσ.2)))
    · obtain ⟨hi, rfl⟩ := S.eq_of_legCurve_mem_core hu hy
      refine ⟨hi, (exists_segment hB hφ l s).choose_spec.2.2.1 hw (right_mem_Icc.2 zero_le_one) ?_⟩
      exact e.trans (segment_one hB hφ l s).symm

/-- The bubbles of the fill. -/
theorem fill_bubble (l : S.Seam) : (fill hB hφ).bubble l = bubbleAt hB hφ l :=
  rfl

/-- **The points of the segments of the fill.** -/
theorem image_fill_seg (l : S.Seam) (s : Bool) :
    (fill hB hφ).seg l s '' Icc 0 1 =
      squeezedFlip (B.band l) φ s '' Icc (seamAngle (slotLevel s)) 1 ∪
        S.legCurve l s '' {u ∈ Icc (0 : ℝ) 1 |
          seamLimit s η ≤ B.coord l s u ∨ B.stop l s < u} :=
  image_segment hB hφ l s

/-- **The fill is one by squeezed bubbles.** -/
theorem isBubbleFill_fill : IsBubbleFill (fill hB hφ) B φ η where
  coupon l := by
    refine ⟨Equiv.refl BubbleCoupon, fun c => ⟨rfl, fun q _ => ?_⟩⟩
    refine (congrArg (bandChart (B.band l) φ)
      (affineSquare_rectCorner (bubbleContent A) c q)).trans ?_
    rfl
  core l := by
    refine ⟨Equiv.refl _, fun r s _ => ?_⟩
    rfl
  pt l j := rfl
  seg l s := by
    refine ⟨B.coord l s, B.stop l s, isSeamLeg hB hφ l s, ?_⟩
    rw [image_fill_seg, bubbleSlot_sideSlot]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rfl

end SeamBands

end FieldTheoryResults.RTDefect

end
