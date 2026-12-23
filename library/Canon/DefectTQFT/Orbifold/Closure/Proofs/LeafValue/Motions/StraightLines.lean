/-
The lines in time of a picture moved by the straightening.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunBands
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightBoxes

/-!
# Moved lines

The straightening changes only the times of the stems, all in one way, and those of the lines over
the slots likewise; it rests at the ends and keeps the described windows.  So the moved stems read
by the inverse of the change of the times are threads again, and the slots are the same lines.

## Main results

* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.stems_shows`: the moved stems are threads.
* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.slot_shows`: the slots are still shown.
* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.covered`: there is nothing else.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}

namespace LegPicture

namespace IsStraightenable

variable {P : LegPicture D.figure T sl R N coupon} {m : ℝ} {Q : Set (ℝ × ℝ)}
  {G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ}
  (hP : IsStraightenable P m G Q)
  (H : IsStraightening g P.K P.room P.p P.q P.time Q G S M γ)
include hP H

omit hP in
/-- A window round both bands is kept. -/
theorem window_iff {y : ℝ × ℝ × ℝ} :
    (M y).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ↔
      y.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
  by_cases h : |y.2.2 - 1 / 2| ∈ Ioo P.p P.q
  · have h' := (H.band_iff y).2 h
    have := P.q_lt_fin
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (h'.2.trans this)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (h.2.trans this)
    exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [H.fixed h]

omit hP in
/-- Next to the middle nothing comes or goes. -/
theorem rest_of_middle {y : ℝ × ℝ × ℝ} (hy : |(M y).2.2 - 1 / 2| ≤ P.p) : M y = y :=
  H.fixed fun h => absurd ((H.band_iff y).2 h).1 hy.not_gt

omit hP in
/-- Near the ends it rests. -/
theorem end_rest {h : Bool} {y : ℝ × ℝ × ℝ} (hy : P.fin ≤ sheetTime h y.2.2) :
    M =ᶠ[𝓝 y] id := by
  refine H.rest y fun h' => ?_
  rw [← abs_sheetTime h] at h'
  linarith [h'.2, le_abs_self (sheetTime h y.2.2), P.q_lt_fin]

/-! ### The stems -/

/-- **The tip of an old leg is under the middle of the band.** -/
theorem old_top (x : RegionIndex g) (c : Bool) :
    sheetTime c (γ (P.leg x c (oldLeg x) 1).2.2) < (P.p + P.q) / 2 - (P.q - P.p) / 24 := by
  have htip : P.tip ∈ Icc 0 P.tip :=
    ⟨(show (0 : ℝ) ≤ 19 / 20 by norm_num).trans P.tip_mem.1, le_rfl⟩
  have hW := (hP.screen x (oldLeg x) P.tip ⟨htip.1, P.tip_mem.2.le⟩).2.1
  have hmem : (1 / 24 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := by norm_num
  refine lt_of_le_of_lt (H.sheet_gamma_le.2 (P.fall_antitone x c _ (P.old_falls x c)
    (left_mem_Icc.2 P.tip_mem.2.le) (right_mem_Icc.2 P.tip_mem.2.le) P.tip_mem.2.le)) ?_
  rw [P.leg_time_screen x c _ htip]
  have := straightLevel_anti H c hmem hW ((hP.strand_end x _ (.inl rfl)).1 rfl)
  rw [straightLevel_eq H c (show (1 / 24 : ℝ) ∈ Icc (-(1 / 24) : ℝ) (1 / 24) by norm_num)] at this
  simp only [straightLevel] at this
  linarith

/-- A stem only changes its time. -/
theorem stem_moved (x : RegionIndex g) (c : Bool) {z : ℝ}
    (hz : sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2)) :
    KeepsViewer (fderiv ℝ M (P.stem x c z)) ∧
      M (P.stem x c z) = ((P.stem x c z).1, (P.stem x c z).2.1, γ z) := by
  have ht := (P.stem_shows x c).2 z hz
  have hfar : ∀ c' v, γ (P.stem x c z).2.2 = bandAffine P.p P.q c' v → 1 / 25 < |v| := by
    rw [ht]
    exact H.far_of_sheet (c := c) (P.lev_pos.trans_le hz.1)
      (.inl ((H.sheet_gamma_le.2 hz.2).trans_lt (hP.old_top H x c)))
  obtain ⟨-, -, hk, he⟩ := H.free _ (hP.stems x c z hz) (.inr hfar)
  refine ⟨hk (abs_depth_lt (P.stem_depth x c z hz)), ?_⟩
  rw [(he (.inr hfar)).self_of_nhds, sheetPlace, ht]

omit hP in
/-- The times of a stem after the change of the times. -/
theorem stem_times (x : RegionIndex g) (c : Bool) :
    γ '' {z | sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2)} =
      {z | sheetTime c z ∈ Icc P.lev (sheetTime c (γ (P.leg x c (oldLeg x) 1).2.2))} := by
  obtain ⟨ψ, -, -, hψ, hψ'⟩ := H.exists_gammaInverse
  have e : sheetTime c (1 / 2 + outward c * P.lev) = P.lev := by
    cases c <;> simp [sheetTime, outward]
  have hl : γ (1 / 2 + outward c * P.lev) = 1 / 2 + outward c * P.lev := H.gamma_fixed fun h => by
    rw [add_sub_cancel_left, abs_mul, DualModel.abs_outward, one_mul, abs_of_pos P.lev_pos] at h
    linarith [h.1, P.lev_lt]
  ext z
  constructor
  · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨?_, H.sheet_gamma_le.2 h₂⟩
    rw [← e] at h₁ ⊢
    rw [← hl]
    exact H.sheet_gamma_le.2 h₁
  · rintro ⟨h₁, h₂⟩
    refine ⟨ψ z, ⟨?_, H.sheet_gamma_le.1 (by rwa [hψ'])⟩, hψ' z⟩
    rw [← e]
    refine H.sheet_gamma_le.1 ?_
    rwa [hl, e, hψ']

/-- **The moved stems are threads**, read by an inverse of the change of the times. -/
theorem stems_shows {ψ : ℝ → ℝ} (hψs : ContDiff ℝ ∞ ψ) (hψd : ∀ z, 0 < deriv ψ z)
    (hψ : ∀ z, ψ (γ z) = z) (x : RegionIndex g) (c : Bool) :
    ShowsThread (D.figure.map M) (regionFactor T sl (.inl x)) (fun z => M (P.stem x c (ψ z)))
      {z | sheetTime c z ∈ Icc P.lev (sheetTime c (γ (P.leg x c (oldLeg x) 1).2.2))} := by
  rw [← stem_times H x c]
  exact (P.stem_shows x c).map_height H.smooth (fun z hz => (hP.stem_moved H x c hz).1)
    fun z hz => ⟨by rw [(hP.stem_moved H x c hz).2], hψ z, hψs.contDiffAt, hψd _⟩

/-- The end of an old leg only changes its time. -/
theorem old_end (x : RegionIndex g) (c : Bool) :
    (M (P.leg x c (oldLeg x) 1)).2.2 = γ (P.leg x c (oldLeg x) 1).2.2 := by
  have := (hP.stem_moved H x c ⟨(P.lev_lt_top x c).le, le_rfl⟩).2
  rw [P.stem_top] at this
  rw [this]

/-! ### The slots -/

/-- A slot only changes its time. -/
theorem slot_moved (k : Fin g) (z : ℝ) :
    KeepsViewer (fderiv ℝ M (P.slot k z)) ∧ M (P.slot k z) = P.slot k (γ z) := by
  have hdep : ∀ x' : RegionIndex g, P.room < |(1 / 2 : ℝ) - (crossingCentre x').1| := fun x' => by
    have := hP.width
    simp only [crossingCentre]
    cases regionAbove x' <;> simp [outward] <;> linarith
  have hfar : ∀ x' : RegionIndex g, 4 * P.room < |(rayPlace (.inr k) : ℝ) - rayPlace (.inl x')| :=
    fun x' => by linarith [hP.apart x' (.inr k) (by simp), P.room_pos]
  rw [P.slot_eq, P.slot_eq]
  obtain ⟨-, -, hk, he⟩ := H.free ((1 / 2 : ℝ), rayPlace (.inr k), z) (hP.slots k)
    (.inl fun x' => .inl (hdep x'))
  exact ⟨hk (by norm_num), (he (.inl hfar)).self_of_nhds⟩

/-- **The slots are still shown.** -/
theorem slot_shows (k : Fin g) :
    ShowsThread (D.figure.map M) (regionFactor T sl (.inr k)) (P.slot k)
      (Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) := by
  obtain ⟨ψ, hψs, hψd, hψ, hψ'⟩ := H.exists_gammaInverse
  have hwin : ∀ z, γ z ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ↔
      z ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := fun z => by
    have h := window_iff H (y := P.slot k z)
    rw [(hP.slot_moved H k z).2, P.slot_eq, P.slot_eq] at h
    exact h
  have himg : γ '' Icc (1 / 2 - P.fin) (1 / 2 + P.fin) = Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ (hwin w).2 hw,
      fun hz => ⟨ψ z, (hwin _).1 (by rwa [hψ']), hψ' z⟩⟩
  have e : (fun z => M (P.slot k (ψ z))) = P.slot k := funext fun z => by
    rw [(hP.slot_moved H k (ψ z)).2, hψ']
  have h := (P.slot_shows k).map_height H.smooth (fun z _ => (hP.slot_moved H k z).1)
    (k := γ) (ψ := ψ) fun z _ => ⟨by rw [(hP.slot_moved H k z).2, P.slot_eq], hψ z,
      hψs.contDiffAt, hψd _⟩
  rwa [himg, e] at h

/-! ### The ends and the rest -/

omit hP in
/-- The lines near the ends are shown. -/
theorem end_shows (s : RegionStrand g) (h : Bool) :
    ShowsThread (D.figure.map M) (regionFactor T sl s) (P.endLine s h)
      {z | sheetTime h z ∈ Ico P.fin (1 / 2)} :=
  ⟨(P.end_shows s h).1.map_of_eventually_id fun z hz =>
    end_rest H (h := h) (by rw [(P.end_shows s h).2 z hz]; exact hz.1), (P.end_shows s h).2⟩

/-- **Off the middle there is nothing else.** -/
theorem covered {ψ : ℝ → ℝ} (hψ : ∀ z, ψ (γ z) = z) :
    ∀ z ∈ (D.figure.map M).1, P.lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
      (∃ s h, P.fin ≤ sheetTime h z.1.2.2 ∧ z.1 = P.endLine s h z.1.2.2) ∨
      (∃ x c j, z.1 ∈ (fun t => M (P.leg x c j t)) '' (Icc 0 1 ∩
        {t | (M (P.leg x c j t)).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)})) ∨
      (∃ x c, sheetTime c z.1.2.2 ∈ Icc P.lev (sheetTime c (γ (P.leg x c (oldLeg x) 1).2.2)) ∧
        z.1 = M (P.stem x c (ψ z.1.2.2))) ∨
      ∃ k, z.1.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ∧ z.1 = P.slot k z.1.2.2 := by
  rintro _ ⟨z, hz, rfl⟩ hl hI
  change P.lev ≤ |(M z.1).2.2 - 1 / 2| at hl
  change (M z.1).2.2 ∈ Ioo (0 : ℝ) 1 at hI
  have h01 : P.lev ≤ |z.1.2.2 - 1 / 2| ∧ z.1.2.2 ∈ Ioo (0 : ℝ) 1 := by
    by_cases h : |z.1.2.2 - 1 / 2| ∈ Ioo P.p P.q
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 (h.2.trans P.q_lt)
      exact ⟨(P.lev_lt.trans h.1).le, by linarith, by linarith⟩
    · rw [H.fixed h] at hl hI
      exact ⟨hl, hI⟩
  rcases P.covered z hz h01.1 h01.2 with ⟨s, h, hs, e⟩ | ⟨x, c, j, t, ⟨ht, hwin⟩, e⟩ |
    ⟨x, c, hs, e⟩ | ⟨k, hk, e⟩
  · refine .inl ⟨s, h, ?_, ?_⟩ <;> simp only [(end_rest H hs).self_of_nhds, id]
    · exact hs
    · exact e
  · exact .inr (.inl ⟨x, c, j, t, ⟨ht, (window_iff H).2 hwin⟩, congrArg M e⟩)
  · have hM : (M z.1).2.2 = γ z.1.2.2 := by
      rw [e, (hP.stem_moved H x c hs).2, ← e]
    refine .inr (.inr (.inl ⟨x, c, ?_, ?_⟩)) <;> simp only [hM]
    · exact (stem_times H x c).le ⟨_, hs, rfl⟩
    · rw [hψ]
      exact congrArg M e
  · refine .inr (.inr (.inr ⟨k, (window_iff H).2 hk, ?_⟩))
    change M z.1 = P.slot k (M z.1).2.2
    rw [e, (hP.slot_moved H k _).2, P.slot_eq k (γ z.1.2.2)]
    exact (P.slot_eq k _).symm

omit hP in
/-- **Under the bands all but the rims is deep.** -/
theorem core (y : ℝ × ℝ × ℝ) (hy : (∃ z ∈ (D.figure.map M).1, z.1 = y) ∨
    ∃ w ∈ (D.figure.map M).2, ∃ a, w.1 a = y) (ht : |y.2.2 - 1 / 2| ≤ P.p) :
    (∃ x c out, IsRim x out ∧ y ∈ (fun t => M (P.leg x c (outLeg x out) t)) '' Icc P.tip 1) ∨
      HasExcess R g N y (P.η ≤ ·) := by
  have hy' : ((∃ z ∈ D.figure.1, z.1 = y) ∨ ∃ w ∈ D.figure.2, ∃ a, w.1 a = y) ∧ M y = y := by
    rcases hy with ⟨_, ⟨z, hz, rfl⟩, e⟩ | ⟨_, ⟨w, hw, rfl⟩, a, e⟩
    · change M z.1 = y at e
      subst e
      have h := rest_of_middle H ht
      exact ⟨.inl ⟨z, hz, h.symm⟩, by rw [h, h]⟩
    · change M (w.1 a) = y at e
      subst e
      have h := rest_of_middle H ht
      exact ⟨.inr ⟨w, hw, a, h.symm⟩, by rw [h, h]⟩
  rcases P.core y hy'.1 ht with ⟨x, c, right, hr, t, ht', e⟩ | h
  · refine .inl ⟨x, c, (right == x.isLeft), ?_, t, ht', ?_⟩
    · rw [IsRim, side_beq]
      exact hr
    · change M (P.leg x c (sideLeg x ((right == x.isLeft) == x.isLeft)) t) = y
      rw [side_beq, e]
      exact hy'.2
  · exact .inr h

end IsStraightenable

end LegPicture

end FurtherProofs.Orbifold

end
