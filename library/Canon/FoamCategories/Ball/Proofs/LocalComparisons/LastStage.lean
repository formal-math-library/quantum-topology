/-
The last stage of a motion inside a disc subdivides short cuts there.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LastStageForward
import Canon.Lemmas.FloerLinks.InnerMoves.Move

/-!
# The last stage inside a disc

The last stage of a straightening motion inside a disc, with the pieces of the segments outside
joined again, subdivides a short cut, in the disc alone, of the first diagram.

## Main results

* `FloerLinks.InnerMoves.exists_subdivision_lastStage`: the subdivided short cut.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {n : ℕ}

/-- The diagram cut in the disc agrees with it outside. -/
theorem agreeOutside_innerCuts (H : IsInner D U n) {S : Fin D.numEdges → Finset ℝ}
    (hS : IsCuts D S) :
    AgreeOutside (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) D U n := by
  have h := (movesInside_tail (U := U) (hS := hS)).agreeOutside H
  rwa [reposition_coarse_tail] at h

/-- The cuts in the disc alone keep the pieces of the crossings inside. -/
theorem crossing_innerCuts (H : IsInner D U n) {S : Fin D.numEdges → Finset ℝ} (hS : IsCuts D S)
    {c : Fin D.numCrossings} (hc : n ≤ (c : ℕ)) :
    (start ((isCuts_innerCuts (U := U) hS).overPiece c) = start (hS.overPiece c) ∧
      stop ((isCuts_innerCuts (U := U) hS).overPiece c) = stop (hS.overPiece c)) ∧
    (start ((isCuts_innerCuts (U := U) hS).underPiece c) = start (hS.underPiece c) ∧
      stop ((isCuts_innerCuts (U := U) hS).underPiece c) = stop (hS.underPiece c)) := by
  have hC := isCuts_innerCuts (U := U) hS
  constructor
  · rcases (movesInside_tail (U := U) (hS := hS)).segment_cases (hC.overPiece c) with
      ⟨-, q, hp, hs, hl, -⟩ | ⟨he, -⟩
    · rw [(crossing_piece hS hp hs hl).1.2 rfl]
      exact ⟨hs.symm, hl.symm⟩
    · rw [hC.parent_overPiece] at he
      exact absurd ((H.inDisc_crossing c).1.2 hc) he
  · rcases (movesInside_tail (U := U) (hS := hS)).segment_cases (hC.underPiece c) with
      ⟨-, q, hp, hs, hl, -⟩ | ⟨he, -⟩
    · rw [(crossing_piece hS hp hs hl).2.2 rfl]
      exact ⟨hs.symm, hl.symm⟩
    · rw [hC.parent_underPiece] at he
      exact absurd ((H.inDisc_crossing c).2.2 hc) he

variable {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {S : Fin D'.numEdges → Finset ℝ}
  {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ} {v p m : Fin D'.numCrossings → ℝ × ℝ}

/-- **The subdivided short cut in the disc.**  The last stage, joined again outside the disc,
subdivides a short cut, in the disc alone, of the first diagram. -/
theorem exists_subdivision_lastStage (H₁ : IsInner D U n) (H₂ : IsInner D' U n)
    (hagree : AgreeOutside D D' U n) (hg : ∀ x ∉ interior U, g x = x)
    (H : IsFinalStage D D' g σ S F r R ρ η v p m)
    (hT : MovesInside D' U H.repair.cuts.toIsCuts
      fun q => movedPoint D' F p m η (parent q) (start q))
    {A : Fin (cutPieces D' S).card → Fin D.numEdges}
    (hA₁ : ∀ q, segment ℝ (movedPoint D' F p m η (parent q) (start q))
      (movedPoint D' F p m η (parent q) (stop q)) ⊆ segment ℝ (D.tail (A q)) (D.head (A q)))
    (hcr : ∀ c, A (H.repair.cuts.toIsCuts.overPiece (σ c)) = D.overEdge c ∧
      A (H.repair.cuts.toIsCuts.underPiece (σ c)) = D.underEdge c)
    (hpos : ∀ q, ∃ t : ℝ, 0 < t ∧ movedPoint D' F p m η (parent q) (stop q) -
      movedPoint D' F p m η (parent q) (start q) = t • (D.head (A q) - D.tail (A q))) :
    ∃ S₀, ∃ hS₀ : IsShort D S₀, ∃ P, IsSegmentSubdivision
      (cutDiagram D _ (isCuts_innerCuts (U := U) hS₀.toIsCuts))
      (reposition (cutDiagram D' _ (isCuts_innerCuts (U := U) H.repair.cuts.toIsCuts))
        (coarse U H.repair.cuts.toIsCuts fun q => movedPoint D' F p m η (parent q) (start q))
        (hT.isPosition_coarse H₂)) P σ := by
  classical
  obtain ⟨S₀, hS₀, P, hP⟩ := H.exists_isShort_subdivision hA₁ hcr hpos
  refine ⟨S₀, hS₀, ?_⟩
  have hS := H.repair.cuts.toIsCuts
  have hI := isCuts_innerCuts (U := U) hS
  have hI₀ := isCuts_innerCuts (U := U) hS₀.toIsCuts
  set T : Fin (cutPieces D' S).card → ℝ × ℝ :=
    fun q => movedPoint D' F p m η (parent q) (start q) with hTdef
  set Tc := coarse U hS T with hTc
  set C := cutDiagram D' _ hI with hC
  have hmoved : ∀ q, T ((cutDiagram D' S hS).succEdge q) =
      movedPoint D' F p m η (parent q) (stop q) := H.repair.moved_head
  have hsame := hagree.2.2.2.2.2.2.2.1
  have hsub' : ∀ q, segment ℝ (T q) (T ((cutDiagram D' S hS).succEdge q)) ⊆
      segment ℝ (D.tail (A q)) (D.head (A q)) := fun q => (hmoved q).symm ▸ hA₁ q
  have hpos' : ∀ q, ∃ t : ℝ, 0 < t ∧ T ((cutDiagram D' S hS).succEdge q) - T q =
      t • (D.head (A q) - D.tail (A q)) := fun q => (hmoved q).symm ▸ hpos q
  -- the segment under a piece
  have hover : ∀ Q : Fin (cutPieces D' (innerCuts D' U S)).card, ∃ e : Fin D.numEdges,
      segment ℝ (Tc Q) (Tc (C.succEdge Q)) ⊆ segment ℝ (D.tail e) (D.head e) ∧
      (∃ t : ℝ, 0 < t ∧ Tc (C.succEdge Q) - Tc Q = t • (D.head e - D.tail e)) ∧
      (∀ q, InDisc D' U (parent Q) → parent q = parent Q → start q = start Q → e = A q) ∧
      (¬InDisc D' U (parent Q) → D.tail e = D'.tail (parent Q)) := fun Q => by
    rcases hT.segment_cases Q with ⟨he, q, hq, hs, -, e₁, e₂⟩ | ⟨he, e₁, e₂⟩
    · rw [hTc, e₁, e₂]
      exact ⟨A q, hsub' q, hpos' q, fun q' _ hq' hs' => congrArg A
        (piece_ext (hq.trans hq'.symm) (hs.trans hs'.symm)), fun h => absurd he h⟩
    · obtain ⟨h0, h1⟩ := innerCuts_ends hS he
      rw [h0, point_zero] at e₁
      rw [h1, point_one] at e₂
      have hmem : (D'.tail (parent Q), D'.head (parent Q)) ∈
          {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨_, he, rfl⟩
      rw [← hsame] at hmem
      obtain ⟨e, -, hx⟩ := hmem
      rw [hTc, e₁, e₂, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
      exact ⟨e, subset_rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, fun q h => absurd h he,
        fun _ => rfl⟩
  choose a hsub hfwd hain haout using hover
  -- the pieces inside are pieces of the joined cut
  have hfiner : ∀ q, InDisc D' U (parent q) → ∃ Q, Tc Q = T q := fun q hq =>
    ⟨pieceFrom (parent q) (start q) (by rw [innerCuts_of_inDisc hq]; exact (hS.piece_spec q).1)
      (hS.piece_spec q).2.2.1.ne, congrArg T (piece_ext (by simp) (by simp))⟩
  have hcorner : ∀ e, ∃ Q, Tc Q = D.tail e := fun e => by
    obtain ⟨q, hq⟩ := H.exists_moved_corner e
    by_cases hin : InDisc D' U (parent q)
    · obtain ⟨Q, hQ⟩ := hfiner q hin
      exact ⟨Q, hQ.trans hq⟩
    have hstill : T q = point D' (parent q) (start q) := (hT.still q hin).1
    have hmem : (D'.tail (parent q), D'.head (parent q)) ∈
        {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨_, hin, rfl⟩
    rw [← hsame] at hmem
    obtain ⟨f, -, hf⟩ := hmem
    obtain ⟨-, h0, hlt, -⟩ := hS.piece_spec q
    have hpt : point D f (start q) = point D e 0 := by
      rw [point_zero, ← hq, show movedPoint D' F p m η (parent q) (start q) = _ from hstill,
        point, point, (Prod.mk.inj hf).1, (Prod.mk.inj hf).2]
    have hs0 : start q = 0 := by
      by_cases hfe : f = e
      · subst hfe
        exact point_injective _ hpt
      rcases point_eq_cases hfe ⟨h0, hlt.le⟩ (left_mem_Icc.2 zero_le_one) hpt with
        ⟨g₁, -⟩ | ⟨c, ⟨-, -, -, g₁⟩ | ⟨-, -, -, g₁⟩⟩
      · exact g₁.resolve_right hlt.ne
      · linarith [(underParam_mem (D := D) c).1]
      · linarith [(overParam_mem (D := D) c).1]
    refine ⟨pieceFrom (parent q) 0 (hI.zero_mem _) zero_ne_one, ?_⟩
    exact (congrArg T (piece_ext (by simp) (by simp [hs0]))).trans hq
  have hmarks : ∀ e, ∀ y ∈ innerCuts D U S₀ e, ∃ Q, Tc Q = point D e y := by
    intro e y hy
    by_cases hy0 : y = 0
    · rw [hy0, point_zero]
      exact hcorner e
    by_cases hy1 : y = 1
    · rw [hy1, point_one, ← D.tail_succEdge]
      exact hcorner _
    by_cases he : InDisc D U e
    swap
    · rw [innerCuts_of_not_inDisc he] at hy
      simp [hy0, hy1] at hy
    rw [innerCuts_of_inDisc he] at hy
    obtain ⟨q, -, hq⟩ := hP.exists_first (pieceFrom e y hy hy1)
    change T q = point D (parent (pieceFrom e y hy hy1)) (start (pieceFrom e y hy hy1)) at hq
    rw [parent_pieceFrom, start_pieceFrom] at hq
    by_cases hin : InDisc D' U (parent q)
    · obtain ⟨Q, hQ⟩ := hfiner q hin
      exact ⟨Q, hQ.trans hq⟩
    have hyI := hS₀.subset e y hy
    refine absurd ?_ (H₂.notMem_interior hin (z := T q) ?_)
    · rw [hq]
      exact H₁.point_mem_interior he ⟨hyI.1.lt_of_ne (Ne.symm hy0), hyI.2.lt_of_ne hy1⟩
    · rw [(hT.still q hin).1]
      exact mem_segment_iff.2 ⟨_, hS.Icc_subset q
        (left_mem_Icc.2 (hS.piece_spec q).2.2.2.2.1.le), rfl⟩
  -- the crossings
  have hnum := eq_of_crossing_outside H hagree hg
  have hpair : ∀ c,
      (a (hI.overPiece (σ c)) = D.overEdge c ∧
        Tc (hI.overPiece (σ c)) = point D (D.overEdge c) (start (hI₀.overPiece c)) ∧
        Tc (C.succEdge (hI.overPiece (σ c))) =
          point D (D.overEdge c) (stop (hI₀.overPiece c))) ∧
      (a (hI.underPiece (σ c)) = D.underEdge c ∧
        Tc (hI.underPiece (σ c)) = point D (D.underEdge c) (start (hI₀.underPiece c)) ∧
        Tc (C.succEdge (hI.underPiece (σ c))) =
          point D (D.underEdge c) (stop (hI₀.underPiece c))) := fun c => by
    rcases le_or_gt n (c : ℕ) with hc | hc
    · have hσc := (hnum c).2 hc
      obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := crossing_innerCuts H₁ hS₀.toIsCuts hc
      constructor
      · have he : InDisc D' U (parent (hI.overPiece (σ c))) := by
          rw [hI.parent_overPiece]
          exact (H₂.inDisc_crossing _).1.2 hσc
        obtain ⟨-, q, hq, hs, hl, e₁, e₂⟩ :=
          (hT.segment_cases (hI.overPiece (σ c))).resolve_right fun h => h.1 he
        obtain rfl := (crossing_piece hS hq hs hl).1.2 rfl
        obtain ⟨-, o₁, o₂⟩ := hP.over c
        change T (hS.overPiece (σ c)) = point D (parent (hS₀.toIsCuts.overPiece c))
          (start (hS₀.toIsCuts.overPiece c)) at o₁
        change T ((cutDiagram D' S hS).succEdge (hS.overPiece (σ c))) =
          point D (parent (hS₀.toIsCuts.overPiece c)) (stop (hS₀.toIsCuts.overPiece c)) at o₂
        rw [hS₀.toIsCuts.parent_overPiece] at o₁ o₂
        rw [b₁, b₂, hain _ _ he hq hs]
        exact ⟨(hcr c).1, e₁.trans o₁, e₂.trans o₂⟩
      · have he : InDisc D' U (parent (hI.underPiece (σ c))) := by
          rw [hI.parent_underPiece]
          exact (H₂.inDisc_crossing _).2.2 hσc
        obtain ⟨-, q, hq, hs, hl, e₁, e₂⟩ :=
          (hT.segment_cases (hI.underPiece (σ c))).resolve_right fun h => h.1 he
        obtain rfl := (crossing_piece hS hq hs hl).2.2 rfl
        obtain ⟨-, o₁, o₂⟩ := hP.under c
        change T (hS.underPiece (σ c)) = point D (parent (hS₀.toIsCuts.underPiece c))
          (start (hS₀.toIsCuts.underPiece c)) at o₁
        change T ((cutDiagram D' S hS).succEdge (hS.underPiece (σ c))) =
          point D (parent (hS₀.toIsCuts.underPiece c)) (stop (hS₀.toIsCuts.underPiece c)) at o₂
        rw [hS₀.toIsCuts.parent_underPiece] at o₁ o₂
        rw [b₃, b₄, hain _ _ he hq hs]
        exact ⟨(hcr c).2, e₁.trans o₁, e₂.trans o₂⟩
    · have hσ := (hnum c).1 hc
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hagree.2.2.2.2.2.2.2.2 c (σ c) hσ.symm hc
      constructor
      · have he : ¬InDisc D' U (parent (hI.overPiece (σ c))) := by
          rw [hI.parent_overPiece]
          exact fun h => by have := (H₂.inDisc_crossing _).1.1 h; omega
        have he₀ : ¬InDisc D U (parent (hI₀.overPiece c)) := by
          rw [hI₀.parent_overPiece]
          exact fun h => by have := (H₁.inDisc_crossing _).1.1 h; omega
        obtain ⟨-, e₁, e₂⟩ :=
          (hT.segment_cases (hI.overPiece (σ c))).resolve_left fun h => he h.1
        obtain ⟨s0, s1⟩ := innerCuts_ends hS he
        obtain ⟨r0, r1⟩ := innerCuts_ends hS₀.toIsCuts he₀
        rw [hI.parent_overPiece] at e₁ e₂
        rw [s0, point_zero, ← h₁] at e₁
        rw [s1, point_one, ← h₂] at e₂
        rw [r0, r1, point_zero, point_one]
        refine ⟨tail_injective D ((haout _ he).trans ?_), e₁, e₂⟩
        rw [hI.parent_overPiece, h₁]
      · have he : ¬InDisc D' U (parent (hI.underPiece (σ c))) := by
          rw [hI.parent_underPiece]
          exact fun h => by have := (H₂.inDisc_crossing _).2.1 h; omega
        have he₀ : ¬InDisc D U (parent (hI₀.underPiece c)) := by
          rw [hI₀.parent_underPiece]
          exact fun h => by have := (H₁.inDisc_crossing _).2.1 h; omega
        obtain ⟨-, e₁, e₂⟩ :=
          (hT.segment_cases (hI.underPiece (σ c))).resolve_left fun h => he h.1
        obtain ⟨s0, s1⟩ := innerCuts_ends hS he
        obtain ⟨r0, r1⟩ := innerCuts_ends hS₀.toIsCuts he₀
        rw [hI.parent_underPiece] at e₁ e₂
        rw [s0, point_zero, ← h₃] at e₁
        rw [s1, point_one, ← h₄] at e₂
        rw [r0, r1, point_zero, point_one]
        refine ⟨tail_injective D ((haout _ he).trans ?_), e₁, e₂⟩
        rw [hI.parent_underPiece, h₃]
  exact exists_isSegmentSubdivision (E := reposition C Tc (hT.isPosition_coarse H₂)) hI₀ a hsub
    hfwd hmarks σ (fun c => (hpair c).1) fun c => (hpair c).2

end FloerLinks.InnerMoves
