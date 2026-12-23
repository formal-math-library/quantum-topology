/-
Straightenings inside a frame round part of a diagram.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameBands
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameStrips
import Canon.Lemmas.FloerLinks.SameLink.Interface

/-!
# Straightenings inside a frame

A homeomorphism that is the identity off the inside of a frame and carries one diagram onto
another, crossings included, is straightened by a motion that stands still off the inside of the
frame.

## Main results

* `FloerLinks.InnerMoves.IsFramed.exists_straightening`: the motion.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SameLink

variable {D : DrawnDiagram} {ε A M : ℝ}

/-- A special point is a point of the diagram. -/
theorem mem_diagramSupport_of_mem_specialPoints {x : ℝ × ℝ} (hx : x ∈ specialPoints D) :
    x ∈ diagramSupport D := by
  rcases mem_specialPoints.1 hx with ⟨e, rfl⟩ | ⟨c, rfl⟩
  · exact mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
  · exact mem_iUnion.2
      ⟨D.overEdge c, mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩⟩

namespace IsFramed

variable (F : IsFramed D ε A M)
include F

/-- The frame is crossed by plain pieces alone when no special point is in it. -/
theorem exists_moves_plain {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hh : IsGridMap D ε A M ∅ h)
    (hout : ∀ x ∈ diagramSupport D, x ∉ openRegion (band ε (-A) A M) → h x = x)
    (hno : ∀ z ∈ specialPoints D, z ∉ openRegion (band ε (-A) A M)) :
    ∃ h', Moves D (openRegion (band ε (-A) A M)) h h' ∧
      ∀ e, h' '' framedPiece D ε (-A) A M e = framedPiece D ε (-A) A M e := by
  classical
  have hA := F.A_pos
  have S : IsFramedBand D ε A M (-A) A ∅ := ⟨F, by simp, by simp, by simp, le_rfl, le_rfl,
    by linarith, by simp⟩
  have hnoK : ∀ z ∈ specialPoints D, z ∉ closedRegion (band ε (-A) A M) :=
    fun z hz h' => hno z hz (F.special z hz h')
  have hdisj : ∀ e e', e ≠ e' →
      Disjoint (framedPiece D ε (-A) A M e) (segment ℝ (D.tail e') (D.head e')) :=
    fun e e' hne => disjoint_left.2 fun x hx hx' =>
      hnoK x (mem_specialPoints_of_mem_segments hne hx.1 hx') hx.2
  have key : ∀ e, (framedPiece D ε (-A) A M e).Nonempty →
      segment ℝ (levelPoint D ε e (-A)) (levelPoint D ε e A) = framedPiece D ε (-A) A M e ∧
        IsChord (band ε (-A) A M) (levelPoint D ε e (-A), levelPoint D ε e A) ∧
        h (levelPoint D ε e (-A)) = levelPoint D ε e (-A) ∧
        h (levelPoint D ε e A) = levelPoint D ε e A := fun e hne => by
    obtain ⟨h1, h2⟩ := S.spans hne
      (fun h' => hnoK _ (tail_mem_specialPoints e) (S.mem_band hne (left_mem_segment ℝ _ _) h'))
      fun h' => hnoK _ (head_mem_specialPoints e) (S.mem_band hne (right_mem_segment ℝ _ _) h')
    exact S.chord hh hne h1 h2
  let E := (Finset.univ : Finset (Fin D.numEdges)).filter fun e =>
    (framedPiece D ε (-A) A M e).Nonempty
  obtain ⟨h', hm, hC⟩ := exists_moves_chords (D := D) (isCompact_band ε (-A) A M)
    (E.image fun e => (levelPoint D ε e (-A), levelPoint D ε e A)) h hh.adapted
    (hh.mapsTo_band F.M_pos hA S.left_mem S.right_mem le_rfl le_rfl)
    (fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨h1, h2, h3, h4⟩ := key e (Finset.mem_filter.1 he).2
      exact ⟨h2, h3, h4, fun x hx => mem_iUnion.2
        ⟨e, (h1 ▸ hx : x ∈ framedPiece D ε (-A) A M e).1⟩⟩)
    (fun s hs s' hs' hne => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hs'
      rw [(key e (Finset.mem_filter.1 he).2).1, (key e' (Finset.mem_filter.1 he').2).1]
      exact (hdisj e e' fun h' => hne (by rw [h'])).mono_right inter_subset_left)
    (fun c s s' hx => by
      obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
      exact Or.inl (F.eventually_notMem hout (hno _ (crossing_mem_specialPoints c))))
  refine ⟨h', hm.1, fun e => ?_⟩
  rcases (framedPiece D ε (-A) A M e).eq_empty_or_nonempty with hem | hne
  · rw [hem, image_empty]
  · rw [← (key e hne).1]
    exact hC _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, hne⟩))

/-- A map moved in the frame until it keeps the pieces in bands that cover it keeps the segments
and fixes the corners. -/
theorem exists_moves_pieces {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (had : IsAdapted D g)
    (hg : ∀ x, x ∉ openRegion (band ε (-A) A M) → g x = x) :
    ∃ h, Moves D (openRegion (band ε (-A) A M)) g h ∧
      ∀ e, h (D.tail e) = D.tail e ∧
        h '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e) := by
  classical
  have hA := F.A_pos
  have hM := F.M_pos
  let O := openRegion (band ε (-A) A M)
  have hfar : ∀ᶠ x in cocompact (ℝ × ℝ), g x = x :=
    Filter.mem_of_superset (isCompact_band ε (-A) A M).compl_mem_cocompact
      fun x hx => hg x fun h' => hx (openRegion_subset_closedRegion h')
  -- it is enough to keep some pieces that cover the frame
  suffices h : ∃ h, Moves D O g h ∧ (∀ z ∈ specialPoints D, z ∈ O → h z = z) ∧
      ∀ x ∈ closedRegion (band ε (-A) A M), ∃ a b, -A ≤ a ∧ b ≤ A ∧ tilt ε x ∈ Icc a b ∧
        ∀ e, h '' framedPiece D ε a b M e = framedPiece D ε a b M e by
    obtain ⟨h, hm, hz, hcov⟩ := h
    have hoff : ∀ x ∈ diagramSupport D, x ∉ O → h x = x := fun x hx hxo =>
      eq_self_of_moves hm hx (hg x hxo) hxo
    refine ⟨h, hm, fun e => ⟨?_, ?_⟩⟩
    · by_cases ht : D.tail e ∈ O
      · exact hz _ (tail_mem_specialPoints e) ht
      · exact hoff _ (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩) ht
    · have key : ∀ y ∈ segment ℝ (D.tail e) (D.head e),
          h y ∈ segment ℝ (D.tail e) (D.head e) ∧
            y ∈ h '' segment ℝ (D.tail e) (D.head e) := by
        intro y hy
        by_cases hyO : y ∈ closedRegion (band ε (-A) A M)
        · obtain ⟨a, b, ha, hb, hyI, hkeep⟩ := hcov y hyO
          have hmem : y ∈ framedPiece D ε a b M e :=
            ⟨hy, mem_closedRegion_band.2 ⟨hyI, (mem_closedRegion_band.1 hyO).2⟩⟩
          exact ⟨(hkeep e ▸ mem_image_of_mem h hmem : h y ∈ framedPiece D ε a b M e).1,
            image_mono inter_subset_left (show y ∈ h '' framedPiece D ε a b M e by
              rw [hkeep e]; exact hmem)⟩
        · have hy' := hoff y (mem_iUnion.2 ⟨e, hy⟩) fun h' =>
            hyO (openRegion_subset_closedRegion h')
          exact ⟨hy'.symm ▸ hy, y, hy, hy'⟩
      exact Subset.antisymm (image_subset_iff.2 fun y hy => (key y hy).1) fun y hy => (key y hy).2
  let Z := (specialPoints D).filter fun z => z ∈ O
  rcases (Z.image (tilt ε)).eq_empty_or_nonempty with hZ | hZ
  · -- no special point in the frame
    have hno : ∀ z ∈ specialPoints D, z ∉ O := fun z hz hzO => by
      have : tilt ε z ∈ Z.image (tilt ε) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz, hzO⟩)
      simp [hZ] at this
    obtain ⟨h₁, hm₁, hh₁⟩ := F.exists_moves_lines ∅ (by simp) had hfar (fun x _ hx => hg x hx)
      fun x _ hx => hg x hx
    obtain ⟨h, hm, hkeep⟩ := F.exists_moves_plain hh₁
      (fun x hx hxo => eq_self_of_moves hm₁ hx (hg x hxo) hxo) hno
    exact ⟨h, hm₁.trans hm, fun z hz hzO => absurd hzO (hno z hz), fun x hx =>
      ⟨-A, A, le_rfl, le_rfl, (mem_closedRegion_band.1 hx).1, hkeep⟩⟩
  obtain ⟨T, a, b, hT, hband, hcover⟩ := exists_bands ((specialPoints D).image (tilt ε)) (-A)
    (hi := A) hZ fun v hv => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      exact (mem_openRegion_band.1 (Finset.mem_filter.1 hz).2).1
  have hT' : ∀ t ∈ T, t ∈ Ioo (-A) A ∧ ∀ z ∈ specialPoints D, tilt ε z ≠ t :=
    fun t ht => ⟨(hT t ht).1, fun z hz hzt => (hT t ht).2 (Finset.mem_image.2 ⟨z, hz, hzt⟩)⟩
  obtain ⟨h₁, hm₁, hh₁⟩ := F.exists_moves_lines T hT' had hfar (fun x _ hx => hg x hx)
    fun x _ hx => hg x hx
  have hnotin : ∀ c, c ∈ insert (-A) (insert A T) → ∀ v ∈ Z.image (tilt ε),
      c ∉ Ioo (a v) (b v) := by
    intro c hc v hv hcI
    obtain ⟨-, -, ha, hb, -, hgap, -⟩ := hband v hv
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hcI.1.not_ge ha
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hcI.2.not_ge hb
    · exact hgap c hc hcI
  have hdone : ∀ W ⊆ Z, ∃ h, IsGridMap D ε A M T h ∧ Moves D O h₁ h ∧ ∀ x ∈ W,
      h x = x ∧ ∀ e, h '' framedPiece D ε (a (tilt ε x)) (b (tilt ε x)) M e =
        framedPiece D ε (a (tilt ε x)) (b (tilt ε x)) M e := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨h₁, hh₁, Moves.of_eqOn fun _ _ => rfl, by simp⟩
    | insert z W hzW ih =>
      intro hsub
      obtain ⟨h, hh, hmh, hW⟩ := ih fun u hu => hsub (Finset.mem_insert_of_mem hu)
      obtain ⟨hz, hzO⟩ := Finset.mem_filter.1 (hsub (Finset.mem_insert_self z W))
      have hzV : tilt ε z ∈ Z.image (tilt ε) :=
        Finset.mem_image_of_mem _ (hsub (Finset.mem_insert_self z W))
      obtain ⟨haz, hbz, haz', hbz', hzI, hgap, huniq⟩ := hband _ hzV
      obtain ⟨h', hh', hm', heq', hz', hpieces⟩ := exists_moves_strip F (fun t ht => (hT t ht).1)
        hh haz hbz haz' hbz' hgap hz
        (mem_openRegion_band.2 ⟨hzI, (mem_openRegion_band.1 hzO).2⟩)
        fun x hx hxK => by
          obtain ⟨hxI, hx2⟩ := mem_closedRegion_band.1 hxK
          have hxF : x ∈ O := F.special x hx
            (mem_closedRegion_band.2 ⟨Icc_subset_Icc haz' hbz' hxI, hx2⟩)
          exact F.injOn hx hz
            (huniq _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hxF⟩)) hxI)
      refine ⟨h', hh', hmh.trans (hm'.mono fun x hx => mem_openRegion_band.2
        ⟨Ioo_subset_Ioo haz' hbz' (mem_openRegion_band.1 hx).1, (mem_openRegion_band.1 hx).2⟩),
        fun x hxW => ?_⟩
      rcases Finset.mem_insert.1 hxW with rfl | hxW'
      · exact ⟨hz', hpieces⟩
      obtain ⟨hfixx, hpx⟩ := hW x hxW'
      obtain ⟨hx, hxO⟩ := Finset.mem_filter.1 (hsub hxW)
      have hxV : tilt ε x ∈ Z.image (tilt ε) := Finset.mem_image_of_mem _ (hsub hxW)
      obtain ⟨hax, hbx, -, -, hxI, -, huniqx⟩ := hband _ hxV
      have hkeep : ∀ y ∈ diagramSupport D, tilt ε y ∈ Icc (a (tilt ε x)) (b (tilt ε x)) →
          h' y = h y := by
        refine fun y hy hyI => heq' y hy fun hin => hzW ?_
        have hyz := (mem_openRegion_band.1
          (hh.mem_band_of_apply_mem hM hA haz hbz haz' hbz' hin)).1
        have h1 : a (tilt ε x) ≤ a (tilt ε z) := le_of_not_gt fun hlt =>
          hnotin _ hax _ hzV ⟨hlt, hyI.1.trans_lt hyz.2⟩
        have h2 : b (tilt ε z) ≤ b (tilt ε x) := le_of_not_gt fun hlt =>
          hnotin _ hbx _ hzV ⟨hyz.1.trans_le hyI.2, hlt⟩
        rwa [F.injOn hz hx (huniqx _ hzV ⟨h1.trans hzI.1.le, hzI.2.le.trans h2⟩)]
      refine ⟨(hkeep x (mem_diagramSupport_of_mem_specialPoints hx)
        (Ioo_subset_Icc_self hxI)).trans hfixx, fun e => ?_⟩
      exact (image_congr fun y hy => hkeep y (mem_iUnion.2 ⟨e, hy.1⟩)
        (mem_closedRegion_band.1 hy.2).1).trans (hpx e)
  obtain ⟨h, -, hmh, hall⟩ := hdone Z Subset.rfl
  refine ⟨h, hm₁.trans hmh, fun z hz hzO => (hall z (Finset.mem_filter.2 ⟨hz, hzO⟩)).1,
    fun x hx => ?_⟩
  obtain ⟨v, hv, hxv⟩ := hcover _ (mem_closedRegion_band.1 hx).1
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨-, -, ha, hb, -⟩ := hband _ hv
  exact ⟨_, _, ha, hb, hxv, (hall z hz).2⟩

/-- **Straightening in a frame.**  The motion stands still off the inside of the frame, is
straight at the crossings of the second diagram and leads back onto the first, segment by
segment. -/
theorem exists_straightening {D' : DrawnDiagram} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hg : ∀ x, x ∉ openRegion (band ε (-A) A M) → g x = x)
    (himage : g '' diagramSupport D = diagramSupport D') (hσ : MatchesCrossings D D' g σ) :
    ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
      (∀ j, ∀ x ∉ openRegion (band ε (-A) A M), motion (l.take j) x = x) ∧
      (∀ j c s s', CrossesAt D' c s s' → IsStraightAt (motion (l.take j))
        (D'.tail (D'.overEdge c)) (D'.head (D'.overEdge c)) s) ∧
      ∀ e, motion l (g (D.tail e)) = D.tail e ∧
        (motion l ∘ g) '' segment ℝ (D.tail e) (D.head e) =
          segment ℝ (D.tail e) (D.head e) := by
  have had : IsAdapted D g := by
    refine ⟨himage.symm ▸ isSegmentUnion_diagramSupport D', fun c s s' hx => ?_⟩
    obtain ⟨t, t', -, -, hu⟩ := hσ.exists_isOverDirection hx
    exact ⟨_, hu⟩
  obtain ⟨h, ⟨l, hl, hstraight, hoff, heq⟩, hkeep⟩ := F.exists_moves_pieces had hg
  refine ⟨l, hl, hoff, fun j c' s s' hx' => ?_, fun e => ⟨?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨t, t', ht, hpt, hu⟩ := hσ.exists_isOverDirection (point_overParam c)
    obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx'
    obtain ⟨rfl, -⟩ := eq_params_of_crossesAt ht
    have := hstraight c _ _ (point_overParam c) _ hu j
    rw [hpt] at this
    exact this.of_direction
  · exact (heq (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)).symm.trans (hkeep e).1
  · exact (image_congr fun y hy => (heq (mem_iUnion.2 ⟨e, hy⟩)).symm).trans (hkeep e).2

end IsFramed

end FloerLinks.InnerMoves
