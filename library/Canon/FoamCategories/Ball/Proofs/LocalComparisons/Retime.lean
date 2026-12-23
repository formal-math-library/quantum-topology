/-
Short cuts inside a disc are joined by moves there.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.Lemmas.FloerLinks.InnerMoves.Coarsen
import Canon.Lemmas.FloerLinks.InnerMoves.Follow
import Canon.Lemmas.FloerLinks.InnerMoves.Move
import Canon.Lemmas.FloerLinks.InnerMoves.Slides
import Canon.Lemmas.FloerLinks.SameLink.Retime

/-!
# Retimed cuts inside a disc

When a diagram fits a disc, any two short cuts of the segments in it give diagrams joined by a
chain of moves inside the disc, whose map slides the points of the diagram along its free arcs.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_of_isShort`: the chain.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink SmallMove

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {S S' : Fin D.numEdges → Finset ℝ}
  {g : Fin D.numEdges → ℝ → ℝ}

/-- The starts of the pieces after a retiming that rests on the segments outside the disc move
inside it. -/
theorem movesInside_of_retiming (H : IsInner D U m) (hg : IsRetiming D S S' g)
    (hout : ∀ e, ¬InDisc D U e → g e = id) (hS : IsCuts D S) :
    MovesInside D U hS fun q => point D (parent q) (g (parent q) (start q)) := by
  have hS' := hg.isCuts hS
  have key : (fun q => (cutDiagram D S' hS').tail (hg.piece hS q)) =
      fun q => point D (parent q) (g (parent q) (start q)) := funext fun q =>
    congrArg₂ (point D) (hg.piece_spec hS q).1 (hg.piece_spec hS q).2.1
  refine ⟨key ▸ hg.isPosition hS hS', fun q => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · by_cases hq : InDisc D U (parent q)
    · obtain ⟨-, h0, h1, -⟩ := hS.piece_spec q
      rcases h0.eq_or_lt with h | h
      · exact .inr (by rw [← h, hg.zero])
      · exact .inl (H.point_mem_interior hq ⟨(hg.zero _).symm.trans_lt (hg.strictMono _ h),
          (hg.strictMono _ h1).trans_eq (hg.one _)⟩)
    · exact .inr (by rw [hout _ hq]; rfl)
  · show point D _ _ = _
    rw [hout _ hq]
    rfl
  · refine (congrFun key ((cutDiagram D S hS).succEdge q)).symm.trans ?_
    refine ((hg.tail_piece_succEdge hS hS' q).trans
      (congrArg₂ (point D) (hg.piece_spec hS q).1 (hg.piece_spec hS q).2.2)).trans ?_
    rw [hout _ hq]
    rfl

/-- The coarser pieces after a retiming start where the retimed starts of the cuts in the disc
are. -/
theorem coarse_of_retiming (hS : IsCuts D S) (g : Fin D.numEdges → ℝ → ℝ) :
    coarse U hS (fun q => point D (parent q) (g (parent q) (start q))) =
      fun P => point D (parent P) (g (parent P) (start P)) :=
  funext fun P => by
    unfold coarse
    simp only [parent_pieceFrom, start_pieceFrom]

/-- Retimings that rest outside the disc keep the cuts in it alone. -/
theorem isRetiming_innerCuts (hg : IsRetiming D S S' g)
    (hout : ∀ e, ¬InDisc D U e → g e = id) :
    IsRetiming D (innerCuts D U S) (innerCuts D U S') g :=
  { hg with
    cuts := fun e => by
      by_cases he : InDisc D U e
      · rw [innerCuts_of_inDisc he, innerCuts_of_inDisc he]
        exact hg.cuts e
      · rw [innerCuts_of_not_inDisc he, innerCuts_of_not_inDisc he, hout e he, Finset.image_id] }

/-- **A retiming that rests outside the disc** gives a chain of moves inside it, with a map that
slides the points along the free arcs. -/
theorem exists_innerChain_of_retiming (H : IsInner D U m) (hg : IsRetiming D S S' g)
    (hout : ∀ e, ¬InDisc D U e → g e = id) (hS : IsCuts D S) (hS' : IsCuts D S') :
    ∃ G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      InnerChain U m (cutDiagram D _ (isCuts_innerCuts (U := U) hS))
        (cutDiagram D _ (isCuts_innerCuts (U := U) hS')) G ∧ Slides D G := by
  have hC := isCuts_innerCuts (U := U) hS
  have hC' := isCuts_innerCuts (U := U) hS'
  obtain ⟨T, hT⟩ : ∃ T : ℝ → Fin (cutDiagram D S hS).numEdges → ℝ × ℝ,
      ∀ t, T t = fun q => point D (parent q) ((1 - t) * start q + t * g (parent q) (start q)) :=
    ⟨_, fun _ => rfl⟩
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside D U hS (T t) := fun t ht => hT t ▸
    movesInside_of_retiming H (hg.partly ht) (fun e he => funext fun s => by
      simp only [hout e he, id]
      ring) hS
  have hcont : Continuous T := continuous_pi fun q => by
    rw [funext fun t => congrFun (hT t) q]
    exact AffineMap.lineMap_continuous.comp (by fun_prop)
  have hT0 : T 0 = (cutDiagram D S hS).tail := (hT 0).trans <| funext fun q => by
    simp [cutDiagram]
  have hT1 : T 1 = fun q => point D (parent q) (g (parent q) (start q)) := (hT 1).trans <| by
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl
  obtain ⟨k', hfol⟩ := exists_isFollowedBy_of_path hcont.continuousOn
    (fun t ht => (hM t ht).position) (Homeomorph.refl (ℝ × ℝ))
  obtain ⟨hchain, -⟩ := innerChain_of_path H (hM 0 (left_mem_Icc.2 zero_le_one))
    (hM 1 (right_mem_Icc.2 zero_le_one)) T hcont.continuousOn hM rfl rfl hfol
  -- the map keeps every segment
  have hkeep : ∀ e, k'.symm (D.tail e) = D.tail e ∧
      k'.symm '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e) := by
    intro e
    have h1 : T 1 = fun q => (cutDiagram D S' hS').tail (hg.piece hS q) := hT1.trans <| funext
      fun q => (congrArg₂ (point D) (hg.piece_spec hS q).1 (hg.piece_spec hS q).2.1).symm
    rw [hT0, h1] at hfol
    obtain ⟨a, b⟩ := hg.image_segment hS hS' hfol e
    have a' : k' (D.tail e) = D.tail e := a
    have b' : k' '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e) := b
    refine ⟨k'.symm_apply_eq.2 a'.symm, ?_⟩
    conv_lhs => rw [← b']
    rw [image_image]
    simp
  refine ⟨k'.symm, ?_, slides_of_keeps hkeep⟩
  -- the start is the first cut diagram
  have hA : ∀ (A : Fin (cutPieces D (innerCuts D U S)).card → ℝ × ℝ)
      (hA : IsPosition (cutDiagram D _ hC) A), A = (cutDiagram D _ hC).tail →
      reposition (cutDiagram D _ hC) A hA = cutDiagram D _ hC := by
    rintro A hA rfl
    exact reposition_tail _
  have hstart : coarse U hS (T 0) = (cutDiagram D _ hC).tail := by
    rw [hT0]
    exact coarse_of_retiming hS fun _ => id
  -- the end is a renaming of the second one
  have hgI := isRetiming_innerCuts (U := U) hg hout
  have hB : coarse U hS (T 1) = fun P => (cutDiagram D _ hC').tail (hgI.piece hC P) := by
    rw [hT1, coarse_of_retiming]
    exact funext fun P =>
      (congrArg₂ (point D) (hgI.piece_spec hC P).1 (hgI.piece_spec hC P).2.1).symm
  have hM1 := hM 1 (right_mem_Icc.2 zero_le_one)
  have hsub := isSegmentSubdivision_of_equiv
    (E := reposition (cutDiagram D _ hC) (coarse U hS (T 1)) (hM1.isPosition_coarse H))
    (E' := cutDiagram D _ hC') (hgI.pieceEquiv hC) (Equiv.refl _)
    (fun P => ⟨(congrFun hB P).symm,
      (hgI.tail_piece_succEdge hC hC' P).symm.trans (congrFun hB _).symm⟩)
    (hgI.piece_overPiece hC hC') (hgI.piece_underPiece hC hC')
  have hagree : AgreeOutside (cutDiagram D _ hC') D U m := by
    have M : MovesInside D U hS' (cutDiagram D S' hS').tail :=
      ⟨isPosition_tail _, fun q => .inr rfl,
        fun q _ => ⟨rfl, (cutDiagram D S' hS').tail_succEdge q⟩⟩
    have h := M.agreeOutside H
    have hid : coarse U hS' (cutDiagram D S' hS').tail = (cutDiagram D _ hC').tail :=
      coarse_of_retiming hS' fun _ => id
    have hre : ∀ (A : Fin (cutPieces D (innerCuts D U S')).card → ℝ × ℝ)
        (hA : IsPosition (cutDiagram D _ hC') A), A = (cutDiagram D _ hC').tail →
        reposition (cutDiagram D _ hC') A hA = cutDiagram D _ hC' := by
      rintro A hA rfl
      exact reposition_tail _
    rwa [hre _ _ hid] at h
  have hcut : InnerChain U m _ (cutDiagram D _ hC') id :=
    .cut ((hM1.agreeOutside H).trans hagree.symm)
      (crossingsApart_reposition (crossingsApart_cutDiagram H.apart))
      (crossingsApart_cutDiagram H.apart) hsub
  rw [hA _ _ hstart] at hchain
  exact hchain.trans hcut

/-- **Short cuts.**  Two short cuts, in the disc alone, of a diagram that fits it are joined by a
chain of moves inside it, with a map that slides the points along the free arcs. -/
theorem exists_innerChain_of_isShort (H : IsInner D U m) (hS : IsShort D S) (hS' : IsShort D S') :
    ∃ G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      InnerChain U m (cutDiagram D _ (isCuts_innerCuts (U := U) hS.toIsCuts))
        (cutDiagram D _ (isCuts_innerCuts (U := U) hS'.toIsCuts)) G ∧ Slides D G := by
  classical
  -- outside the disc take the first cuts
  obtain ⟨R, hR⟩ : ∃ R : Fin D.numEdges → Finset ℝ,
      ∀ e, R e = if InDisc D U e then S' e else S e := ⟨_, fun _ => rfl⟩
  have key : ∀ e, ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ c, e = D.overEdge c → f (overParam D c) = overParam D c) ∧
      (∀ c, e = D.underEdge c → f (underParam D c) = underParam D c) ∧
      R e = (S e).image f ∧ (¬InDisc D U e → f = id) := by
    intro e
    by_cases he : ¬InDisc D U e ∨ D.IsPlain e
    · refine ⟨id, continuous_id, strictMono_id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_,
        fun _ => rfl⟩
      rw [Finset.image_id, hR]
      split_ifs with h
      · rw [hS.plain e (he.resolve_left (not_not.2 h)), hS'.plain e (he.resolve_left (not_not.2 h))]
      · rfl
    obtain ⟨hin, hpl⟩ := not_or.1 he
    rw [not_not] at hin
    rw [hR, if_pos hin]
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hpl
    obtain ⟨c, rfl | rfl⟩ := hpl
    · obtain ⟨a, b, h₁, h₂, h₃, h₄, hs⟩ := hS.over c
      obtain ⟨a', b', h₁', h₂', h₃', h₄', hs'⟩ := hS'.over c
      obtain ⟨f, hf, hm, f0, f1, fc, fa, fb⟩ := exists_kinks h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
      refine ⟨f, hf, hm, f0, f1, fun d hd => ?_, fun d hd => ?_, ?_, fun h => absurd hin h⟩
      · obtain rfl := Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl d) hd)
        exact fc
      · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) hd) Sum.inl_ne_inr
      · simp [hs, hs', Finset.image_insert, f0, f1, fa, fb]
    · obtain ⟨a, b, h₁, h₂, h₃, h₄, hs⟩ := hS.under c
      obtain ⟨a', b', h₁', h₂', h₃', h₄', hs'⟩ := hS'.under c
      obtain ⟨f, hf, hm, f0, f1, fc, fa, fb⟩ := exists_kinks h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
      refine ⟨f, hf, hm, f0, f1, fun d hd => ?_, fun d hd => ?_, ?_, fun h => absurd hin h⟩
      · exact absurd (D.crossing_injective (a₁ := .inr c) (a₂ := .inl d) hd) Sum.inr_ne_inl
      · obtain rfl := Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr d) hd)
        exact fc
      · simp [hs, hs', Finset.image_insert, f0, f1, fa, fb]
  choose g hc hm h₀ h₁ hover hunder hcuts hout using key
  have hg : IsRetiming D S R g :=
    ⟨hc, hm, h₀, h₁, fun c => hover _ c rfl, fun c => hunder _ c rfl, hcuts⟩
  have hR' := hg.isCuts hS.toIsCuts
  have heq : innerCuts D U R = innerCuts D U S' := funext fun e => by
    by_cases he : InDisc D U e
    · rw [innerCuts_of_inDisc he, innerCuts_of_inDisc he, hR, if_pos he]
    · rw [innerCuts_of_not_inDisc he, innerCuts_of_not_inDisc he]
  have hcut : cutDiagram D _ (isCuts_innerCuts (U := U) hR') =
      cutDiagram D _ (isCuts_innerCuts (U := U) hS'.toIsCuts) := by
    congr 1
  exact hcut ▸ exists_innerChain_of_retiming H hg hout hS.toIsCuts hR'

end FloerLinks.InnerMoves
