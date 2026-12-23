/-
The screen of a book that reads a set of the page at the seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene

/-!
# The screen of a book with a room at the seam

For a compact set of straight points of the page at the slots, off the slits, the screen of a book
has an isotopy that reads, besides the picture, this set near the seam by one map of the page
that does not depend on the time.

## Main definitions

* `FieldTheoryResults.Orbifold.seamRead`: the place in the square of a straight point at the seam.

## Main results

* `FieldTheoryResults.Orbifold.exists_seamScene`: the screen and the isotopy.
* `FieldTheoryResults.Orbifold.boxMap_seamRead`: the round closure at the place of a point.
-/

open Set Filter Function Topology RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (spot bookSpot seamPoint seamSlope slant
  straightPos flatPage columnShift screenPage contDiff_straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule allLetters slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

/-- The place in the square of the screen of the straight point `z` of the page at the seam. -/
def seamRead (E : BookScene C) (z : ℂ) : ℝ × ℝ :=
  let u := flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
    E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
    C.duration 0 (slant (straightPos n z))
  (1 / 2 - u.im, 4 / 3 * (u.re - mid n) + 1 / 2)

/-- Near the seam the page is read as at the seam. -/
theorem flatPage_seam (E : BookScene C) {t : ℝ} (ht : |t| ≤ E.seamTime / 2) (y : ℂ) :
    flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom E.saturation
        C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration t y =
      flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom E.saturation
        C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
        0 y := by
  have hs := E.seamTime_pos
  have hq := E.seamTime_le_quarter
  have h0 : |(0 : ℝ)| ≤ E.seamTime / 2 := by rw [abs_zero]; linarith
  have hc : ∀ t, |t| ≤ E.seamTime / 2 → ∀ x, Coordinates.columnDepth C.point
      (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration t x = 0 :=
    fun t ht x => (E.depth_le t x).2 ⟨0, by rw [Int.cast_zero, sub_zero]; linarith⟩
  have hb₁ : ∀ t, |t| ≤ E.seamTime / 2 → Coordinates.seamBump E.seamTime t = 1 := fun t ht =>
    Coordinates.seamBump_eq_one hs hq (by linarith)
  have hb₂ : ∀ t, |t| ≤ E.seamTime / 2 → Coordinates.seamBump (E.seamTime / 2) t = 1 :=
    fun t ht => Coordinates.seamBump_eq_one (half_pos hs) (by linarith) ht
  simp only [flatPage, columnShift, Coordinates.seamShift, hc t ht, hc 0 h0, hb₁ t ht, hb₁ 0 h0,
    hb₂ t ht, hb₂ 0 h0]

/-- The round closure at the place of a straight point is its point at the seam. -/
theorem boxMap_seamRead (E : BookScene C) (τ : ℝ → ℝ) (z : ℂ) {t h : ℝ}
    (ht : |t| ≤ E.seamTime / 2) (hτ : τ h = t) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ ((seamRead E z).1, (seamRead E z).2, h) =
      spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
        E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
        C.duration t (slant (straightPos n z))) t := by
  rw [Coordinates.boxMap_eq_spot, flatPage_seam E ht]
  show spot n (screenPage n _) (τ h) = _
  rw [hτ]
  refine congrArg (fun u => spot n u t) (Complex.ext ?_ ?_) <;> simp [screenPage, seamRead]
  ring

/-- **The screen with a room at the seam**, with an isotopy that reads the picture and the room. -/
theorem exists_seamScene (C : BookChoices s slack) {r : ℕ} {g : Fin r → Fin n}
    {lk : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hlk : Braid.IsClosedBraidFrom w g lk)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) :
    ∃ (E : BookScene C) (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand lk i s + (0, 0, u)) = Φ 1 (linkStrand lk i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (columnShift C.point
          (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 1 t
          (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time t) k)))) t) ∧
      (∀ p ∈ straightSupport (bookSchedule w) C.straighten, ∀ᶠ x in 𝓝 p,
        Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
          spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
            E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
            C.duration (E.moves x).2.2
            (slant (straightPos n (straightPoint (E.moves x))))) (E.moves x).2.2) ∧
      ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ Z → p.2.2 ∈ Icc (0 : ℝ) E.margin → ∀ᶠ x in 𝓝 p,
        Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
          spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
            E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
            C.duration x.2.2 (slant (straightPos n (straightPoint x)))) x.2.2 := by
  set hr := bookSchedule w
  set S := C.straighten
  have hl := bookFlips_pos w
  have hF : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast hl
  set Q : C(page n × Icc (0 : ℝ) 1, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy (bookWord w) x, 0) := fun _ => rfl
  obtain ⟨M, hM⟩ := exists_isMoved (hr := hr) hl C.straightening hQ C.isWindowMove C.room C.maps
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_seamTime hr
  obtain ⟨ρ', hρ', hq⟩ := Coordinates.exists_seamRoom n
  set ε' := min (δ₀ / 2) (1 / (8 * (bookFlips w).length : ℝ))
  have hε'₀ : 0 < ε' := lt_min (half_pos hδ₀) (by positivity)
  have hε'δ : 2 * ε' ≤ δ₀ := by linarith [min_le_left (δ₀ / 2) (1 / (8 * (bookFlips w).length : ℝ))]
  have hε'l : ε' ≤ 1 / (8 * (bookFlips w).length : ℝ) := min_le_right _ _
  have hε'4 : ε' ≤ 1 / 4 := hε'l.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨τ, hτ, hτd, hτ4, b, hb, hτe⟩ :=
    Coordinates.exists_boxTime (ε := ε' / 4) (by linarith) (by linarith)
  obtain ⟨η₁, hη₁, hreg⟩ := Coordinates.exists_flatScreen_regular n (ε' / 4)
    (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' C.point
    (fun k : Fin (bookFlips w).length => windowTime (bookFlips w).length k.1 0) s.slopes C.width
    C.duration hρ'
    C.duration_pos C.duration_lt
  -- the picture with the room at the seam
  set slab : Set (ℝ × ℝ × ℝ) := (fun y : ℂ × ℝ => toSpace y.1 y.2) '' (Z ×ˢ Icc (0 : ℝ) (ε' / 4))
  have hslab : IsCompact slab := (hZ.prod isCompact_Icc).image (by unfold toSpace; fun_prop)
  have hslabt : ∀ p ∈ slab, p.2.2 ∈ Icc (0 : ℝ) (ε' / 4) ∧ straightPoint p ∈ Z := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact ⟨ht, hz⟩
  have hP := straightSupport_mem hr C.straightening hQ hl
  obtain ⟨-, -, ε₀, hε₀, h₀, h₁⟩ := time_ends hr
  obtain ⟨η₂, hη₂, hiso⟩ := Coordinates.exists_bookIsotopy (Stages.contDiff_staircase _ _) hε₀ h₀
    h₁ ((isCompact_straightSupport hr C.straightening).union hslab)
    (fun p hp => hp.elim (fun hp => (hP p hp).1) fun hp =>
      ⟨(hslabt p hp).1.1, by linarith [(hslabt p hp).1.2]⟩)
    (fun p hp => hp.elim (fun hp => (hP p hp).2) fun hp => by
      have e := (hδ p.2.2).1 (by linarith [(hslabt p hp).1.2])
      show straightPoint p ∈ straightDomain ((centres (bookWord w) ∘ hr.time) p.2.2)
      rw [e]
      exact hZd (hslabt p hp).2) hlk
    (R := fun k => windowRoom hr k (1 / 10)) (O := fun k => windowRoom hr k (1 / 20))
    (W := fun _ => univ) (V := fun k => (C.move k).still) (K := windowPart hr S)
    (f := fun k => (C.move k).apply) (pairwise_disjoint_windowRoom hr (by norm_num))
    (fun k => isOpen_windowRoom hr k _) (fun k => windowRoom_subset_upright hr le_rfl)
    (fun k => isOpen_windowRoom hr k _) (fun k => windowRoom_mono hr k (by norm_num))
    (fun k p hp => (windowRoom_mem_straightDomain hr (by norm_num) hp).2)
    (fun k => isCompact_windowPart hr C.straightening k) C.room
    (fun k p hp => Or.inl hp.1) (fun _ => isOpen_univ) (fun _ => subset_univ _)
    (fun k => (C.move k).isOpen_still) (fun k => (C.move k).contDiff_apply.contDiffOn)
    (fun k p _ => (C.move k).apply_zero p)
    (fun k s p hp => Coordinates.SpiderMove.apply_of_still (C.isWindowMove k).toIsFit hp.1 s)
    (fun k s hs => (Coordinates.SpiderMove.apply_injective (C.isWindowMove k).toIsFit hs).injOn)
    (fun k s hs p _ =>
      Coordinates.SpiderMove.bijective_fderiv_apply (C.isWindowMove k).toIsFit hs p)
    C.maps (fun i => seamPoint n (.inl i)) (seamSlope n) hρ' hε'₀ hε'4
    (fun k t _ => slot_far hr hδ hρ' hε'δ hq k t) C.point
    (fun k : Fin (bookFlips w).length => windowTime (bookFlips w).length k.1 0) s.slopes C.width
    C.duration_pos
    C.duration_lt
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨hinj, hdet, hnear⟩ := hreg η ⟨hη, min_le_left _ _⟩
  obtain ⟨Φ, hΦ, hvert, hstrand, hin, hout⟩ := hiso η ⟨hη, min_le_right _ _⟩
  let E : BookScene C := {
    moves := M, seamTime := ε', seamRoom := ρ', saturation := η, margin := ε' / 4, boxTime := τ
    isMoved := hM
    seamTime_pos := hε'₀
    seamTime_le := hε'l
    seam_still := fun t => ⟨fun h => (hδ t).1 (by linarith), fun h => (hδ t).2 (by linarith)⟩
    seamRoom_pos := hρ'
    seam_apart := hq
    saturation_pos := hη
    injective_correct := hinj
    det_correct := hdet
    correct_near := hnear
    margin_pos := by linarith
    margin_lt := by linarith
    boxTime_eq := ⟨b, hb, hτe⟩
    isBox := Coordinates.isBox_screen hτ hτd hτ4 }
  refine ⟨E, Φ, hΦ, hvert, hstrand, fun p hp => ?_, fun p hpZ hpt => ?_⟩
  · by_cases hk : ∃ k, p ∈ windowPart hr S k
    · obtain ⟨k, hk⟩ := hk
      filter_upwards [hin k p hk, hM.eventually_move k p hk] with x hx hMx
      show _ = spot n (flatPage _ _ _ _ _ _ _ _ _ _ (M x).2.2
        (slant (straightPos n (straightPoint (M x))))) (M x).2.2
      rw [hMx]
      exact hx
    · filter_upwards [hout p (Or.inl hp) fun k hk' => hk ⟨k, mem_windowPart hr le_rfl hp hk'⟩,
        hM.eventually_rest p hp fun k hk' => hk ⟨k, hk'⟩] with x hx hMx
      show _ = spot n (flatPage _ _ _ _ _ _ _ _ _ _ (M x).2.2
        (slant (straightPos n (straightPoint (M x))))) (M x).2.2
      rw [hMx]
      exact hx
  · refine hout p (Or.inr ⟨(straightPoint p, p.2.2), ⟨hpZ, hpt⟩, rfl⟩) fun k hk => ?_
    have ht : ((bookFlips w).length : ℝ) * p.2.2 ≤ 1 / 32 := by
      have h : p.2.2 ≤ 1 / (8 * (bookFlips w).length : ℝ) / 4 := hpt.2.trans (by
        show ε' / 4 ≤ _
        linarith)
      rw [div_div, le_div_iff₀ (by positivity)] at h
      linarith
    linarith [(abs_lt.1 hk.2).1, (k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]

end FieldTheoryResults.Orbifold

end
