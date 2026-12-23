/-
Moves that shrink the tangle in a disc.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Soundness
import Canon.Lemmas.FloerLinks.InnerMoves.Move
import Canon.Lemmas.FloerLinks.InnerMoves.Shrunk
import Canon.Lemmas.FloerLinks.InnerMoves.Slide
import Canon.Lemmas.FloerLinks.InnerMoves.StubClear
import Canon.Lemmas.FloerLinks.SameLink.FinalStage

/-!
# Moves to a shrunk tangle

A diagram that fits a disc is cut next to the rim; then the cuts move a little towards the centre,
out to the rim along their segments and, once the stubs point at the centre, the whole tangle
shrinks.  So the diagram and the one with the shrunk tangle are joined by chains of moves, whose
maps of points follow the homothety inside and stand still outside, along free arcs.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_shrunk`: the chains there and back.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {τ ν w : ℝ}

/-- A function that carries a segment of free points into the free points of a second diagram
puts any two of its points on one free arc there. -/
theorem joinedIn_image_segment {F F' : Set (ℝ × ℝ)} {s : ℝ × ℝ → ℝ × ℝ}
    (hs : ContinuousOn s F) (hmap : MapsTo s F F') {a b x y : ℝ × ℝ} (hab : segment ℝ a b ⊆ F)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) : JoinedIn F' (s x) (s y) :=
  ((((convex_segment a b).isPathConnected ⟨x, hx⟩).image' (hs.mono hab)).joinedIn _
    (mem_image_of_mem s hx) _ (mem_image_of_mem s hy)).mono
      (image_subset_iff.2 fun _ hz => hmap (hab hz))

/-- The segments of crossings are not cut. -/
theorem IsInner.start_stop_crossing (h : IsInner D U m) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    {c : Fin D.numCrossings} {P : Fin (cutPieces D (innerCuts D U (stubCuts D U τ))).card}
    (hP : parent P = D.overEdge c ∨ parent P = D.underEdge c) : start P = 0 ∧ stop P = 1 := by
  have hC := isCuts_innerCuts (U := U) (h.isCuts hτ)
  have key : ∀ x ∈ innerCuts D U (stubCuts D U τ) (parent P), x = 0 ∨ x = 1 := fun x hx => by
    rcases mem_stubCuts.1 (innerCuts_subset (h.isCuts hτ) _ hx) with k | k | ⟨-, he, ht⟩ |
      ⟨-, he, ht⟩
    · exact .inl k
    · exact .inr k
    all_goals
      rcases h.crossing_cases (hP.imp Eq.symm Eq.symm) with ⟨-, -, t, t'⟩ | ⟨-, hout⟩
      · exact absurd (by assumption) ht
      · exact absurd he hout
  obtain ⟨hm, -, h1, hm', hlt, -, -⟩ := hC.piece_spec P
  have h0 := (key _ hm).resolve_right h1.ne
  exact ⟨h0, (key _ hm').resolve_left fun e => by linarith [e ▸ hlt, h0]⟩

/-- A diagram is cut next to the rim. -/
theorem IsInner.isSegmentSubdivision_stubCuts (h : IsInner D U m) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsSegmentSubdivision D (cutDiagram D _ (isCuts_innerCuts (U := U) (h.isCuts hτ))) parent
      (Equiv.refl _) := by
  have hC := isCuts_innerCuts (U := U) (h.isCuts hτ)
  refine ⟨fun P => mem_segment_iff.2 ⟨_, hC.Icc_subset P (left_mem_Icc.2
      (hC.piece_spec P).2.2.2.2.1.le), rfl⟩, fun P => mem_segment_iff.2 ⟨_, hC.Icc_subset P
      (right_mem_Icc.2 (hC.piece_spec P).2.2.2.2.1.le), rfl⟩,
    fun P => ⟨_, sub_pos.2 (hC.piece_spec P).2.2.2.2.1, ?_⟩,
    fun e => ⟨pieceFrom e 0 (hC.zero_mem e) zero_ne_one, parent_pieceFrom .., ?_⟩,
    fun e => ?_, fun c => ?_, fun c => ?_⟩
  · show point D (parent P) (stop P) - point D (parent P) (start P) = _
    rw [point_eq, point_eq]
    module
  · show point D (parent _) (start _) = _
    rw [parent_pieceFrom, start_pieceFrom, point_zero]
  · obtain ⟨P, hP, hmem⟩ := exists_piece hC e (x := 1) (right_mem_Icc.2 zero_le_one)
    refine ⟨P, hP, ?_⟩
    show point D (parent P) (stop P) = _
    rw [hP, le_antisymm (hC.piece_spec P).2.2.2.2.2.1 hmem.2, point_one]
  · obtain ⟨h0, h1⟩ := h.start_stop_crossing hτ (.inl (hC.parent_overPiece c))
    refine ⟨hC.parent_overPiece c, ?_, ?_⟩
    · show point D (parent (hC.overPiece c)) (start (hC.overPiece c)) = _
      rw [h0, hC.parent_overPiece, point_zero]
    · show point D (parent (hC.overPiece c)) (stop (hC.overPiece c)) = _
      rw [h1, hC.parent_overPiece, point_one]
  · obtain ⟨h0, h1⟩ := h.start_stop_crossing hτ (.inr (hC.parent_underPiece c))
    refine ⟨hC.parent_underPiece c, ?_, ?_⟩
    · show point D (parent (hC.underPiece c)) (start (hC.underPiece c)) = _
      rw [h0, hC.parent_underPiece, point_zero]
    · show point D (parent (hC.underPiece c)) (stop (hC.underPiece c)) = _
      rw [h1, hC.parent_underPiece, point_one]

/-- The moved ends of a piece of the coarser cuts. -/
theorem IsInner.coarse_standardPosition (h : IsInner D U m) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (M : MovesInside D U (h.isCuts hτ) (standardPosition U o τ ν w D))
    (P : Fin (cutPieces D (innerCuts D U (stubCuts D U τ))).card) :
    coarse U (h.isCuts hτ) (standardPosition U o τ ν w D) P =
        standardPoint U o τ ν w D (parent P) (start P) ∧
      coarse U (h.isCuts hτ) (standardPosition U o τ ν w D)
          ((cutDiagram D _ (isCuts_innerCuts (U := U) (h.isCuts hτ))).succEdge P) =
        standardPoint U o τ ν w D (parent P) (stop P) := by
  refine ⟨?_, ?_⟩
  · rw [coarse, standardPosition, parent_pieceFrom, start_pieceFrom]
  rcases M.segment_cases P with ⟨-, q, hp, -, hl, -, e₂⟩ | ⟨he, -, e₂⟩
  · rw [e₂, h.standardPosition_succEdge hτ, hp, hl]
  · rw [e₂, standardPoint, if_neg (h.point_notMem_interior he ?_)]
    exact (isCuts_innerCuts (h.isCuts hτ)).Icc_subset P
      (right_mem_Icc.2 ((isCuts_innerCuts (U := U) (h.isCuts hτ)).piece_spec P).2.2.2.2.1.le)

/-- The standard positions move inside the disc. -/
theorem IsInner.movesInside_standard (h : IsInner D U m) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (ho : o ∈ interior U) (hw : w ∈ Icc (0 : ℝ) 1)
    (hν : ν = 1 ∧ w = 1 ∨ ν ∈ Ioo (0 : ℝ) 1 ∧ IsClear U m o τ ν w D) :
    MovesInside D U (h.isCuts hτ) (standardPosition U o τ ν w D) := by
  rcases hν with ⟨rfl, rfl⟩ | ⟨hν, hc⟩
  · have : standardPosition U o τ 1 1 D = (cutDiagram D _ (h.isCuts hτ)).tail := funext fun q => by
      have hshift : shift τ 1 (start q) = start q := by
        unfold shift
        split_ifs with k k'
        exacts [(one_mul τ).trans k.symm, by linarith, rfl]
      show standardPoint U o τ 1 1 D (parent q) (start q) = point D (parent q) (start q)
      rw [standardPoint, hshift]
      simp
    rw [this]
    exact movesInside_tail
  refine ⟨h.isPosition_standard hτ ho hν hw hc, fun q => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · by_cases hq : point D (parent q) (start q) ∈ interior U
    · refine .inl ?_
      rw [standardPosition, standardPoint, if_pos hq]
      refine h.homothety_mem_interior ho hν ?_
      by_cases he : InDisc D U (parent q)
      · refine h.point_mem he ?_
        have h0 : 0 ≤ w * τ := mul_nonneg hw.1 hτ.1.le
        have h1 : w * τ ≤ 1 := (mul_le_of_le_one_left hτ.1.le hw.2).trans (by linarith [hτ.2])
        unfold shift
        split_ifs
        exacts [⟨h0, h1⟩, ⟨by linarith, by linarith⟩,
          (h.isCuts hτ).Icc_subset q (left_mem_Icc.2 ((h.isCuts hτ).piece_spec q).2.2.2.2.1.le)]
      · exact absurd hq (h.point_notMem_interior he ((h.isCuts hτ).Icc_subset q
          (left_mem_Icc.2 ((h.isCuts hτ).piece_spec q).2.2.2.2.1.le)))
    · exact .inr (by rw [standardPosition, standardPoint, if_neg hq])
  · rw [standardPosition, standardPoint, if_neg (h.point_notMem_interior hq
      ((h.isCuts hτ).Icc_subset q (left_mem_Icc.2 ((h.isCuts hτ).piece_spec q).2.2.2.2.1.le)))]
  · rw [h.standardPosition_succEdge hτ, standardPoint, if_neg (h.point_notMem_interior hq
      ((h.isCuts hτ).Icc_subset q (right_mem_Icc.2 ((h.isCuts hτ).piece_spec q).2.2.2.2.1.le)))]

/-- **Shrinking by moves.**  A diagram that fits a disc and the one with the tangle shrunk are
joined by chains of moves whose maps of points follow the homothety inside and rest outside. -/
theorem exists_innerChain_shrunk (H : IsInner D U m) (ho : o ∈ interior U) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ D' s s', IsShrunk U m o r D D' ∧ InnerChain U m D D' s ∧ InnerChain U m D' D s' ∧
      ∀ x ∈ freeSupport D,
        (x ∈ interior U → JoinedIn (freeSupport D') (s x) (homothety o r x) ∧
          JoinedIn (freeSupport D) (s' (homothety o r x)) x) ∧
        (x ∉ interior U → JoinedIn (freeSupport D') (s x) x ∧
          JoinedIn (freeSupport D) (s' x) x) := by
  classical
  obtain ⟨τ, hτ, hclear⟩ := H.exists_isClear ho
  have hS := H.isCuts hτ
  have hC := isCuts_innerCuts (U := U) hS
  have hτ0 := hτ.1
  have hτ1 : τ < 1 := by linarith [hτ.2]
  -- the path of shrinkings and shifts
  obtain ⟨ν, w, hνc, hwc, hν₀, hw₀, hν₁, hw₁, hνw⟩ : ∃ ν w : ℝ → ℝ, Continuous ν ∧ Continuous w ∧
      ν 0 = 1 ∧ w 0 = 1 ∧ ν 1 = r ∧ w 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc (0 : ℝ) 1 ∧
        (ν t = 1 ∧ w t = 1 ∨ ν t ∈ Ioo (0 : ℝ) 1 ∧ IsClear U m o τ (ν t) (w t) D) := by
    refine ⟨fun t => 1 - τ * min (3 * t) 1 + max (3 * t - 2) 0 * (r - (1 - τ)),
      fun t => 1 - min (max (3 * t - 1) 0) 1, by fun_prop, by fun_prop, by norm_num, by norm_num,
      by norm_num, by norm_num, fun t ht => ⟨⟨by simp, by simp⟩, ?_⟩⟩
    rcases le_or_gt (2 / 3) t with h3 | h3
    · have key : 1 - τ * 1 + (3 * t - 2) * (r - (1 - τ)) ∈ Ioo (0 : ℝ) 1 := by
        convert convex_Ioo (0 : ℝ) 1 hr (show 1 - τ ∈ Ioo (0 : ℝ) 1 from
            ⟨by linarith, by linarith⟩) (show 0 ≤ 3 * t - 2 by linarith)
          (show 0 ≤ 3 - 3 * t by linarith [ht.2]) (by ring) using 1
        simp only [smul_eq_mul]
        ring
      simp only [min_eq_right (show (1 : ℝ) ≤ 3 * t by linarith),
        max_eq_left (show (0 : ℝ) ≤ 3 * t - 2 by linarith),
        max_eq_left (show (0 : ℝ) ≤ 3 * t - 1 by linarith),
        min_eq_right (show (1 : ℝ) ≤ 3 * t - 1 by linarith), sub_self]
      exact .inr ⟨key, H.isClear_radial ho τ key⟩
    rcases ht.1.eq_or_lt with rfl | hpos
    · exact .inl ⟨by norm_num, by norm_num⟩
    have hz : max (3 * t - 2) 0 = 0 := max_eq_right (by linarith)
    have hm : 0 < min (3 * t) 1 ∧ min (3 * t) 1 ≤ 1 :=
      ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
    simp only [hz, zero_mul, add_zero]
    refine .inr ⟨⟨?_, ?_⟩, hclear _ ⟨?_, ?_⟩ _ ⟨by simp, by simp⟩⟩ <;> nlinarith
  let T : ℝ → Fin (cutPieces D (stubCuts D U τ)).card → ℝ × ℝ := fun t =>
    standardPosition U o τ (ν t) (w t) D
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside D U hS (T t) := fun t ht =>
    H.movesInside_standard hτ ho (hνw t ht).1 (hνw t ht).2
  have hTc : Continuous T := continuous_pi fun q => by
    show Continuous fun t => standardPoint U o τ (ν t) (w t) D (parent q) (start q)
    unfold standardPoint
    split_ifs
    · simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, point, lineMap_apply_module]
      unfold shift
      split_ifs <;> fun_prop
    · exact continuous_const
  set C := cutDiagram D _ hC with hCdef
  let X : ℝ → Fin C.numEdges → ℝ × ℝ := fun t => coarse U hS (T t)
  have hX : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition C (X t) := fun t ht => (hM t ht).isPosition_coarse H
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the ends at the start and at the end
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P,
      X t P = standardPoint U o τ (ν t) (w t) D (parent P) (start P) ∧
      X t (C.succEdge P) = standardPoint U o τ (ν t) (w t) D (parent P) (stop P) := fun t ht P =>
    H.coarse_standardPosition hτ (hM t ht) P
  have hX₀ : ∀ P, X 0 P = point D (parent P) (start P) := fun P => by
    rw [(hends 0 h0I P).1, hν₀, hw₀, standardPoint]
    have hshift : shift τ 1 (start P) = start P := by
      unfold shift
      split_ifs with k k'
      exacts [(one_mul τ).trans k.symm, by rw [k', one_mul], rfl]
    simp [hshift]
  have hX₀' : X 0 = C.tail := funext hX₀
  have hX₀s : ∀ P, X 0 (C.succEdge P) = point D (parent P) (stop P) := fun P => by
    rw [hX₀']
    exact C.tail_succEdge P
  let Y := reposition C (X 1) (hX 1 h1I)
  have hR0 : reposition C (X 0) (hX 0 h0I) = C := by
    have e : ∀ (Z : Fin C.numEdges → ℝ × ℝ) (hZ : IsPosition C Z), Z = C.tail →
        reposition C Z hZ = C := fun Z hZ e => by subst e; exact reposition_tail C
    exact e _ _ hX₀'
  -- where the ends of the pieces in the disc go
  have hmid : ∀ e, InDisc D U e → ∀ x, point D e x ∈ interior U →
      x = 0 ∨ x = τ → standardPoint U o τ r 0 D e x = homothety o r (D.tail e) := by
    rintro e - x hx (rfl | rfl) <;> rw [standardPoint, if_pos hx]
    · rw [shift_zero hτ, point_zero]
    · rw [shift_left, zero_mul, point_zero]
  have hmid' : ∀ e, InDisc D U e → ∀ x, point D e x ∈ interior U →
      x = 1 ∨ x = 1 - τ → standardPoint U o τ r 0 D e x = homothety o r (D.head e) := by
    rintro e - x hx (rfl | rfl) <;> rw [standardPoint, if_pos hx]
    · rw [shift_one hτ, point_one]
    · rw [shift_right hτ, zero_mul, sub_zero, point_one]
  have htype : ∀ P, InDisc D U (parent P) →
      (X 1 P = homothety o r (D.tail (parent P)) ∧
          X 1 (C.succEdge P) = homothety o r (D.head (parent P))) ∨
      (D.tail (parent P) ∉ interior U ∧ start P = 0 ∧ X 1 P = D.tail (parent P) ∧
          X 1 (C.succEdge P) = homothety o r (D.tail (parent P))) ∨
      (D.head (parent P) ∉ interior U ∧ stop P = 1 ∧ X 1 P = homothety o r (D.head (parent P)) ∧
          X 1 (C.succEdge P) = D.head (parent P)) := by
    intro P hP
    obtain ⟨-, q, hp, hs, hl, -, -⟩ := ((hM 1 h1I).segment_cases P).resolve_right fun h => h.1 hP
    rw [(hends 1 h1I P).1, (hends 1 h1I P).2, hν₁, hw₁]
    have hint : point D (parent P) τ ∈ interior U :=
      H.point_mem_interior hP ⟨hτ0, hτ1⟩
    have hint' : point D (parent P) (1 - τ) ∈ interior U :=
      H.point_mem_interior hP ⟨by linarith, by linarith⟩
    rcases H.piece_cases hτ q with ⟨he, -⟩ | ⟨-, ha, hb⟩ | ⟨-, ht, ha, hb⟩ | ⟨-, ht, ha, hb⟩
    · exact absurd hP (hp ▸ he)
    · rw [hp] at ha hb
      rw [← hs, ← hl]
      refine .inl ⟨?_, ?_⟩
      · rcases ha with ⟨k, k'⟩ | ⟨k, -⟩
        exacts [hmid _ hP _ (by rw [k, point_zero]; exact k') (.inl k),
          hmid _ hP _ (by rw [k]; exact hint) (.inr k)]
      · rcases hb with ⟨k, k'⟩ | ⟨k, -⟩
        exacts [hmid' _ hP _ (by rw [k, point_one]; exact k') (.inl k),
          hmid' _ hP _ (by rw [k]; exact hint') (.inr k)]
    · rw [hp] at ht
      rw [← hs, ← hl]
      refine .inr (.inl ⟨ht, ha, ?_, hmid _ hP _ (by rw [hb]; exact hint) (.inr hb)⟩)
      rw [ha, standardPoint, if_neg (by rwa [point_zero]), point_zero]
    · rw [hp] at ht
      rw [← hs, ← hl]
      refine .inr (.inr ⟨ht, hb, hmid' _ hP _ (by rw [ha]; exact hint') (.inr ha), ?_⟩)
      rw [hb, standardPoint, if_neg (by rwa [point_one]), point_one]
  have hout : ∀ P, ¬InDisc D U (parent P) →
      X 1 P = X 0 P ∧ X 1 (C.succEdge P) = X 0 (C.succEdge P) := fun P hP => by
    have k : ∀ a ∈ Icc (start P) (stop P),
        standardPoint U o τ (ν 1) (w 1) D (parent P) a = point D (parent P) a := fun a ha => by
      rw [standardPoint, if_neg (H.point_notMem_interior hP (hC.Icc_subset P ha))]
    exact ⟨(hends 1 h1I P).1.trans ((k _ (left_mem_Icc.2 (hC.piece_spec P).2.2.2.2.1.le)).trans
        (hX₀ P).symm),
      (hends 1 h1I P).2.trans ((k _ (right_mem_Icc.2 (hC.piece_spec P).2.2.2.2.1.le)).trans
        (hX₀s P).symm)⟩
  have hmiddle : ∀ e, InDisc D U e → ∃ P, parent P = e ∧ X 1 P = homothety o r (D.tail e) ∧
      X 1 (C.succEdge P) = homothety o r (D.head e) := fun e he => by
    obtain ⟨P, hP, hmem⟩ := exists_piece hC e (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨P, hP, ?_⟩
    rcases htype P (hP.symm ▸ he) with k | ⟨k, ka, -⟩ | ⟨k, kb, -⟩
    · rwa [hP] at k
    · -- the first piece stops at the first cut
      have hle : stop P ≤ τ := by
        refine ((hC.piece_spec P).2.2.2.2.2.2 τ ?_).resolve_left (by rw [ka]; exact hτ0.not_ge)
        rw [innerCuts_of_inDisc (hP.symm ▸ he)]
        exact mem_stubCuts.2 (.inr (.inr (.inl ⟨rfl, hP.symm ▸ he, k⟩)))
      linarith [hmem.2, hτ.2]
    · have hle : 1 - τ ≤ start P := by
        refine ((hC.piece_spec P).2.2.2.2.2.2 (1 - τ) ?_).resolve_right
          (by rw [kb]; linarith)
        rw [innerCuts_of_inDisc (hP.symm ▸ he)]
        exact mem_stubCuts.2 (.inr (.inr (.inr ⟨rfl, hP.symm ▸ he, k⟩)))
      linarith [hmem.1, hτ.2]
  -- the slides
  have hcorner : ∀ (c : Fin D.numCrossings) P,
      (parent P = D.overEdge c ∨ parent P = D.underEdge c) →
      X 0 P = D.tail (parent P) ∧ X 0 (C.succEdge P) = D.head (parent P) ∧
      if m ≤ (c : ℕ) then X 1 P = homothety o r (D.tail (parent P)) ∧
          X 1 (C.succEdge P) = homothety o r (D.head (parent P))
        else X 1 P = D.tail (parent P) ∧ X 1 (C.succEdge P) = D.head (parent P) := by
    intro c P hP
    obtain ⟨k0, k1⟩ := H.start_stop_crossing hτ hP
    have e₀ : X 0 P = D.tail (parent P) := (hX₀ P).trans (by rw [k0, point_zero])
    have e₁ : X 0 (C.succEdge P) = D.head (parent P) :=
      (hX₀s P).trans (by rw [k1, point_one])
    refine ⟨e₀, e₁, ?_⟩
    rcases H.crossing_cases (hP.imp Eq.symm Eq.symm) with ⟨hm, hin, ht, hh⟩ | ⟨hm, ho'⟩
    · rw [if_pos hm]
      exact (htype P hin).resolve_right fun k => k.elim (fun k => k.1 ht) fun k => k.1 hh
    · rw [if_neg (not_le.2 hm)]
      exact ⟨(hout P ho').1.trans e₀, (hout P ho').2.trans e₁⟩
  have hcross : ∀ (c : Fin C.numCrossings) (a b : ℝ),
      lineMap (X 0 (C.overEdge c)) (X 0 (C.succEdge (C.overEdge c))) a =
          lineMap (X 0 (C.underEdge c)) (X 0 (C.succEdge (C.underEdge c))) b ↔
        lineMap (X 1 (C.overEdge c)) (X 1 (C.succEdge (C.overEdge c))) a =
          lineMap (X 1 (C.underEdge c)) (X 1 (C.succEdge (C.underEdge c))) b := by
    intro (c : Fin D.numCrossings) a b
    obtain ⟨a₀, a₁, a₂⟩ := hcorner c (hC.overPiece c) (.inl (hC.parent_overPiece c))
    obtain ⟨b₀, b₁, b₂⟩ := hcorner c (hC.underPiece c) (.inr (hC.parent_underPiece c))
    change lineMap (X 0 (hC.overPiece c)) (X 0 (C.succEdge (hC.overPiece c))) a =
      lineMap (X 0 (hC.underPiece c)) (X 0 (C.succEdge (hC.underPiece c))) b ↔
      lineMap (X 1 (hC.overPiece c)) (X 1 (C.succEdge (hC.overPiece c))) a =
        lineMap (X 1 (hC.underPiece c)) (X 1 (C.succEdge (hC.underPiece c))) b
    by_cases hm : m ≤ (c : ℕ)
    · rw [if_pos hm] at a₂ b₂
      rw [a₀, a₁, a₂.1, a₂.2, b₀, b₁, b₂.1, b₂.2, ← AffineMap.apply_lineMap,
        ← AffineMap.apply_lineMap, (homothety_injective o hr.1.ne').eq_iff]
    · rw [if_neg hm] at a₂ b₂
      rw [a₀, a₁, a₂.1, a₂.2, b₀, b₁, b₂.1, b₂.2]
  obtain ⟨s, hs, hsmap, hsval⟩ := exists_slide (hX 0 h0I) (hX 1 h1I) hcross
  obtain ⟨s', hs', hs'map, hs'val⟩ := exists_slide (hX 1 h1I) (hX 0 h0I)
    fun c a b => (hcross c a b).symm
  -- the chains
  have hapC : CrossingsApart C := crossingsApart_cutDiagram H.apart
  have hXc : ContinuousOn X (Icc 0 1) :=
    (continuous_pi fun _ => (continuous_apply _).comp hTc).continuousOn
  have hsub := H.isSegmentSubdivision_stubCuts hτ
  have hAD : AgreeOutside D C U m := hR0 ▸ ((hM 0 h0I).agreeOutside H).symm
  have hmove : InnerChain U m (reposition C (X 0) (hX 0 h0I)) Y s :=
    InnerChain.move X hX s hapC hXc
      (fun t ht => ((hM 0 h0I).agreeOutside H).trans ((hM t ht).agreeOutside H).symm)
      (fun t ht => (hM t ht).touchesRimAtEnds H) hs hsmap
  have hback : InnerChain U m Y (reposition C (X 0) (hX 0 h0I)) s' := by
    have key : ∀ (Z : ℝ → Fin C.numEdges → ℝ × ℝ) (hZ : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition C (Z t)),
        Z = (fun t => X (1 - t)) →
        InnerChain U m (reposition C (Z 0) (hZ 0 h0I)) (reposition C (Z 1) (hZ 1 h1I)) s' →
        InnerChain U m Y (reposition C (X 0) (hX 0 h0I)) s' := by
      rintro Z hZ rfl h
      simpa using h
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine key _ (fun t ht => hX _ (hI t ht)) rfl (InnerChain.move (fun t => X (1 - t))
      (fun t ht => hX _ (hI t ht)) s' hapC (hXc.comp (by fun_prop) hI)
      (fun t ht => ((hM _ (hI 0 h0I)).agreeOutside H).trans ((hM _ (hI t ht)).agreeOutside H).symm)
      (fun t ht => (hM _ (hI t ht)).touchesRimAtEnds H) ?_ ?_)
    · simpa using hs'
    · simpa using hs'map
  rw [hR0] at hmove hback
  have hchain := (InnerChain.cut hAD H.apart hapC hsub).trans hmove
  have hchain' := hback.trans (InnerChain.uncut hAD.symm hapC H.apart hsub)
  obtain ⟨hsupp, hfree⟩ := freeSupport_of_isSegmentSubdivision hsub
  refine ⟨Y, _, _, ?_, hchain, hchain', fun x hx => ?_⟩
  · refine ⟨((hM 1 h1I).agreeOutside H).symm, crossingsApart_reposition hapC,
      (hM 1 h1I).touchesRimAtEnds H, rfl, ?_, fun c c' hcc hm => ?_⟩
    · ext z
      constructor
      · rintro ⟨P, hP, rfl⟩
        have hP' := ((hM 1 h1I).inDisc_coarse_iff H P).1 hP
        rcases htype P hP' with ⟨e₁, e₂⟩ | ⟨k, -, e₁, e₂⟩ | ⟨k, -, e₁, e₂⟩
        · exact .inl (.inl ⟨parent P, hP', Prod.ext e₁ e₂⟩)
        · exact .inl (.inr ⟨parent P, hP', k, Prod.ext e₁ e₂⟩)
        · exact .inr ⟨parent P, hP', k, Prod.ext e₁ e₂⟩
      · rintro ((⟨e, he, rfl⟩ | ⟨e, he, ht, rfl⟩) | ⟨e, he, ht, rfl⟩)
        · obtain ⟨P, hP, e₁, e₂⟩ := hmiddle e he
          exact ⟨P, ((hM 1 h1I).inDisc_coarse_iff H P).2 (hP.symm ▸ he),
            Prod.ext e₁.symm e₂.symm⟩
        · set P := pieceFrom e 0 (hC.zero_mem e) zero_ne_one with hPdef
          have hP : parent P = e := parent_pieceFrom ..
          have h0 : start P = 0 := start_pieceFrom ..
          refine ⟨P, ((hM 1 h1I).inDisc_coarse_iff H P).2 (hP.symm ▸ he), ?_⟩
          have hq : X 1 P = D.tail e := by
            rw [(hends 1 h1I P).1, hP, h0, standardPoint, if_neg (by rwa [point_zero]), point_zero]
          rcases htype P (hP.symm ▸ he) with ⟨e₁, -⟩ | ⟨-, -, e₁, e₂⟩ | ⟨-, -, e₁, -⟩
          · refine absurd ?_ ht
            rw [← hq, e₁]
            exact H.homothety_mem_interior ho hr (hP.symm ▸ he.1)
          · exact Prod.ext (e₁.trans (by rw [hP])).symm (e₂.trans (by rw [hP])).symm
          · refine absurd ?_ ht
            rw [← hq, e₁]
            exact H.homothety_mem_interior ho hr (hP.symm ▸ he.2)
        · obtain ⟨P, hP, hmem⟩ := exists_piece hC e (x := 1) h1I
          have h1 : stop P = 1 := le_antisymm (hC.piece_spec P).2.2.2.2.2.1 hmem.2
          refine ⟨P, ((hM 1 h1I).inDisc_coarse_iff H P).2 (hP.symm ▸ he), ?_⟩
          have hq : X 1 (C.succEdge P) = D.head e := by
            rw [(hends 1 h1I P).2, hP, h1, standardPoint, if_neg (by rwa [point_one]), point_one]
          rcases htype P (hP.symm ▸ he) with ⟨-, e₂⟩ | ⟨-, -, -, e₂⟩ | ⟨-, -, e₁, e₂⟩
          · refine absurd ?_ ht
            rw [← hq, e₂]
            exact H.homothety_mem_interior ho hr (hP.symm ▸ he.2)
          · refine absurd ?_ ht
            rw [← hq, e₂]
            exact H.homothety_mem_interior ho hr (hP.symm ▸ he.1)
          · exact Prod.ext (e₁.trans (by rw [hP])).symm (e₂.trans (by rw [hP])).symm
    · obtain rfl : c = c' := Fin.ext hcc
      obtain ⟨-, -, a₂⟩ := hcorner c (hC.overPiece c) (.inl (hC.parent_overPiece c))
      obtain ⟨-, -, b₂⟩ := hcorner c (hC.underPiece c) (.inr (hC.parent_underPiece c))
      rw [if_pos hm, hC.parent_overPiece] at a₂
      rw [if_pos hm, hC.parent_underPiece] at b₂
      exact ⟨a₂.1, a₂.2, b₂.1, b₂.2⟩
  -- the maps of points
  have hxC : x ∈ diagramSupport C := hsupp ▸ hx.1
  obtain ⟨P, hxP⟩ := mem_iUnion.1 hxC
  obtain ⟨v, hv, hxv⟩ : ∃ v ∈ Icc (0 : ℝ) 1, lineMap (X 0 P) (X 0 (C.succEdge P)) v = x := by
    rw [hX₀, hX₀s]
    rwa [segment_eq_image_lineMap] at hxP
  have hsx : s x = lineMap (X 1 P) (X 1 (C.succEdge P)) v := hxv ▸ hsval P v hv
  have hY : reposition C (X 0) (hX 0 h0I) = C := hR0
  by_cases hP : InDisc D U (parent P)
  swap
  · have hxU : x ∉ interior U := by
      refine H.notMem_interior hP ?_
      refine (hxv.symm.trans (congrArg₂ (fun a b => lineMap a b v) (hX₀ P) (hX₀s P))).symm ▸ ?_
      exact (convex_segment _ _).lineMap_mem
        (mem_segment_iff.2 ⟨_, hC.Icc_subset P (left_mem_Icc.2
          (hC.piece_spec P).2.2.2.2.1.le), rfl⟩)
        (mem_segment_iff.2 ⟨_, hC.Icc_subset P (right_mem_Icc.2
          (hC.piece_spec P).2.2.2.2.1.le), rfl⟩) hv
    have hsxx : s x = x := by rw [hsx, (hout P hP).1, (hout P hP).2, hxv]
    have hs'x : s' x = x :=
      (congrArg s' (hsxx.symm.trans hsx)).trans ((hs'val P v hv).trans hxv)
    exact ⟨fun h => absurd h hxU, fun _ =>
      ⟨show JoinedIn _ (s x) x from
          hsxx.symm ▸ JoinedIn.refl (hsxx ▸ hs.2 (by rw [hY, ← hfree]; exact hx)),
        show JoinedIn _ (s' x) x from hs'x.symm ▸ JoinedIn.refl hx⟩⟩
  set e := parent P
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Icc (0 : ℝ) 1, point D e y = x := by
    have := hxP
    change x ∈ segment ℝ (point D e (start P)) (point D e (stop P)) at this
    rw [segment_point (hC.piece_spec P).2.2.2.2.1.le] at this
    obtain ⟨y, hy, rfl⟩ := this
    exact ⟨y, hC.Icc_subset P hy, rfl⟩
  have hsC : ContinuousOn s (freeSupport D) ∧ MapsTo s (freeSupport D) (freeSupport Y) := by
    refine ⟨hs.1.mono fun z hz => ?_, fun z hz => hs.2 ?_⟩ <;> rw [hY]
    · exact hsupp ▸ hz.1
    · exact hfree ▸ hz
  by_cases hplain : D.IsPlain e
  · have hseg : segment ℝ (D.tail e) (D.head e) ⊆ freeSupport D := fun z hz => by
      obtain ⟨u, hu, rfl⟩ := mem_segment_iff.1 hz
      exact ⟨point_mem_diagramSupport hu, fun c hc => (eq_over_or_under
        (mem_segment_iff.2 ⟨u, hu, eq_crossPt hc.1 hc.2⟩)).elim
          (fun k => (hplain c).1 k.symm) fun k => (hplain c).2 k.symm⟩
    have hxe : x ∈ segment ℝ (D.tail e) (D.head e) := mem_segment_iff.2 ⟨y, hy, hxy⟩
    refine ⟨fun hxi => ?_, fun hxn => ?_⟩
    · obtain ⟨Q, hQ, e₁, e₂⟩ := hmiddle e hP
      obtain ⟨x₀, hx₀, hsx₀, hs'x₀⟩ : ∃ x₀ ∈ segment ℝ (D.tail e) (D.head e),
          s x₀ = homothety o r x ∧ s' (homothety o r x) = x₀ := by
        have heq : lineMap (X 1 Q) (X 1 (C.succEdge Q)) y = homothety o r x := by
          rw [e₁, e₂, ← AffineMap.apply_lineMap, ← hxy, point]
        refine ⟨lineMap (X 0 Q) (X 0 (C.succEdge Q)) y, ?_, (hsval Q y hy).trans heq,
          heq ▸ hs'val Q y hy⟩
        refine (congrArg₂ (fun a b => lineMap a b y) (hX₀ Q) (hX₀s Q)).symm ▸ ?_
        rw [hQ]
        exact (convex_segment _ _).lineMap_mem
          (mem_segment_iff.2 ⟨_, hC.Icc_subset Q (left_mem_Icc.2
            (hC.piece_spec Q).2.2.2.2.1.le), rfl⟩)
          (mem_segment_iff.2 ⟨_, hC.Icc_subset Q (right_mem_Icc.2
            (hC.piece_spec Q).2.2.2.2.1.le), rfl⟩) hy
      refine ⟨?_, ?_⟩
      · show JoinedIn _ (s x) _
        rw [← hsx₀]
        exact joinedIn_image_segment hsC.1 hsC.2 hseg hxe hx₀
      · show JoinedIn _ (s' _) x
        rw [hs'x₀]
        exact ((convex_segment _ _).isPathConnected ⟨x, hxe⟩ |>.joinedIn _ hx₀ _ hxe).mono hseg
    · -- an end on the rim stays
      obtain ⟨Q, hQ⟩ : ∃ Q, x = X 0 Q ∧ x = X 1 Q ∨
          x = X 0 (C.succEdge Q) ∧ x = X 1 (C.succEdge Q) := by
        rcases H.eq_end_of_notMem_interior hP hy (hxy.symm ▸ hxn) with rfl | rfl
        · refine ⟨pieceFrom e 0 (hC.zero_mem e) zero_ne_one, .inl ⟨?_, ?_⟩⟩
          · exact ((hX₀ _).trans (by rw [parent_pieceFrom, start_pieceFrom, hxy])).symm
          · refine ((hends 1 h1I _).1.trans ?_).symm
            rw [parent_pieceFrom, start_pieceFrom, standardPoint, if_neg (hxy.symm ▸ hxn), hxy]
        · obtain ⟨Q, hQ, hmem⟩ := exists_piece hC e (x := 1) h1I
          have h1 : stop Q = 1 := le_antisymm (hC.piece_spec Q).2.2.2.2.2.1 hmem.2
          refine ⟨Q, .inr ⟨?_, ?_⟩⟩
          · exact ((hX₀s Q).trans (by rw [hQ, h1, hxy])).symm
          · refine ((hends 1 h1I Q).2.trans ?_).symm
            rw [hQ, h1, standardPoint, if_neg (hxy.symm ▸ hxn), hxy]
      have hsxx : s x = x ∧ s' x = x := by
        rcases hQ with ⟨a, b⟩ | ⟨a, b⟩
        · have k := hsval Q 0 h0I
          have k' := hs'val Q 0 h0I
          rw [lineMap_apply_zero, lineMap_apply_zero, ← a, ← b] at k k'
          exact ⟨k, k'⟩
        · have k := hsval Q 1 h1I
          have k' := hs'val Q 1 h1I
          rw [lineMap_apply_one, lineMap_apply_one, ← a, ← b] at k k'
          exact ⟨k, k'⟩
      exact ⟨show JoinedIn _ (s x) x from hsxx.1.symm ▸ JoinedIn.refl (hsxx.1 ▸ hsC.2 hx),
        show JoinedIn _ (s' x) x from hsxx.2.symm ▸ JoinedIn.refl hx⟩
  · obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain hplain
    obtain ⟨a₀, a₁, a₂⟩ := hcorner c P hc
    rcases H.crossing_cases (hc.imp Eq.symm Eq.symm) with ⟨hm, -, ht, hh⟩ | ⟨-, ho'⟩
    swap
    · exact absurd hP ho'
    rw [if_pos hm] at a₂
    have heq : s x = homothety o r x := by
      rw [hsx, a₂.1, a₂.2, ← AffineMap.apply_lineMap]
      rw [a₀, a₁] at hxv
      rw [hxv]
    have heq' : s' (homothety o r x) = x := by
      rw [← heq, hsx, hs'val P v hv, hxv]
    have hxi : x ∈ interior U :=
      H.strictConvex.convex.interior.segment_subset ht hh (mem_segment_iff.2 ⟨y, hy, hxy⟩)
    exact ⟨fun _ => ⟨show JoinedIn _ (s x) _ from heq.symm ▸ JoinedIn.refl (heq ▸ hsC.2 hx),
      show JoinedIn _ (s' _) x from heq'.symm ▸ JoinedIn.refl hx⟩, fun h => absurd hxi h⟩

end FloerLinks.InnerMoves

end
