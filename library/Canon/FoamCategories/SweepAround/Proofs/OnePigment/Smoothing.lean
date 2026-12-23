/-
The oriented resolution inside a disc read along the numbered arcs of the diagram.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.RimComponents
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ArcIndex
import Canon.Lemmas.FloerLinks.Locality.RootPowers
import Canon.Lemmas.FloerLinks.RootValue.ArcRanks
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces

/-!
# The oriented resolution along arcs

In the oriented resolution one leaves a crossing along the other of its segments.  So a colouring
of the resolution inside a disc is one of the places `k ≤ L i` on the numbered arcs in which the
place after a segment has the colour of the place of its partner, the last place standing for the
exit.  The ends on the rim are the first and last places, and the components of the graph on the
boundary of a piece between two oriented resolutions are counted by such colourings.

## Main definitions

* `FloerLinks.OnePigment.partner`: the other segment at the crossing of a segment.
* `FloerLinks.OnePigment.turnStart`: the segment at which a piece of the smoothing begins.
* `FloerLinks.OnePigment.IsPlaceColouring`: colourings of the places.

## Main results

* `FloerLinks.OnePigment.rimEnds_orientedState`: the ends on the rim.
* `FloerLinks.OnePigment.eulerOf_leaving_orientedState`: the segments that leave.
* `FloerLinks.OnePigment.rimCount_eq_card_of_places`: **the count of components.**
-/

noncomputable section

open GlFoam FoamCat Set FloerLinks.OneLine FloerLinks.RootValue
open FloerLinks.MovePlacement (IsArcIndex IsEntry IsExit nextEdge tail_nextEdge)

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {α : Type}

open Classical in
/-- The other segment at the crossing of a segment, or the segment itself if it has none. -/
def partner (D : DrawnDiagram) (e : Fin D.numEdges) : Fin D.numEdges :=
  if h : ∃ c, D.overEdge c = e then D.underEdge h.choose
  else if h : ∃ c, D.underEdge c = e then D.overEdge h.choose else e

theorem partner_overEdge (c : Fin D.numCrossings) : partner D (D.overEdge c) = D.underEdge c := by
  have h : ∃ c', D.overEdge c' = D.overEdge c := ⟨c, rfl⟩
  rw [partner, dif_pos h]
  exact congrArg D.underEdge (Sum.inl_injective
    (D.crossing_injective (a₁ := .inl h.choose) (a₂ := .inl c) h.choose_spec))

theorem partner_underEdge (c : Fin D.numCrossings) :
    partner D (D.underEdge c) = D.overEdge c := by
  have h : ¬ ∃ c', D.overEdge c' = D.underEdge c := fun ⟨c', h⟩ =>
    Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c') (a₂ := .inr c) h)
  have h' : ∃ c', D.underEdge c' = D.underEdge c := ⟨c, rfl⟩
  rw [partner, dif_neg h, dif_pos h']
  exact congrArg D.overEdge (Sum.inr_injective
    (D.crossing_injective (a₁ := .inr h'.choose) (a₂ := .inr c) h'.choose_spec))

theorem partner_of_plain {e : Fin D.numEdges} (he : D.IsPlain e) : partner D e = e := by
  rw [partner, dif_neg fun ⟨c, h⟩ => (he c).1 h, dif_neg fun ⟨c, h⟩ => (he c).2 h]

theorem partner_partner (e : Fin D.numEdges) : partner D (partner D e) = e := by
  by_cases h : D.IsPlain e
  · rw [partner_of_plain h, partner_of_plain h]
  · simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at h
    obtain ⟨c, rfl | rfl⟩ := h
    · rw [partner_overEdge, partner_underEdge]
    · rw [partner_underEdge, partner_overEdge]

theorem partner_strands (c : Fin D.numCrossings) :
    partner D (D.leftStrand c) = D.rightStrand c ∧
      partner D (D.rightStrand c) = D.leftStrand c := by
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;>
    rw [hl, hr, partner_overEdge, partner_underEdge] <;> exact ⟨rfl, rfl⟩

/-- Whether a piece of a ladder is on the way from the lower left. -/
def fromLeft : Fin 8 → Bool :=
  ![true, false, true, false, true, false, false, true]

/-- The segment at which the way through a piece of the smoothing begins. -/
def turnStart (D : DrawnDiagram) : D.Piece → Fin D.numEdges :=
  Sum.elim id fun x => if fromLeft x.2 then D.leftStrand x.1 else D.rightStrand x.1

/-- A piece of the oriented resolution is present. -/
theorem present_iff (hD : D.IsUncoloured) (y : D.Piece) :
    D.pieceThickness (orientedState D) y ≠ 0 ↔
      Sum.elim D.IsPlain (fun x : Fin D.numCrossings × Fin 8 => x.2 ≠ 4 ∧ x.2 ≠ 5) y := by
  rcases y with e | ⟨c, k⟩
  · refine ⟨fun h => D.isPlain_of_present _ h, fun h => ?_⟩
    simp [DrawnDiagram.pieceThickness, show D.IsPlain e from h, (D.colour_pos e).ne']
  · rw [RootValue.pieceThickness_ladder hD]
    fin_cases k <;> simp [orientedState, ladderLabel]

/-- A piece starts at the start of its segment or inside its crossing. -/
theorem pieceTail_cases (y : D.Piece) :
    D.pieceTail y = D.tail (turnStart D y) ∨
      ∃ c k, 4 ≤ k ∧ D.pieceTail y = D.node c k := by
  rcases y with e | ⟨c, k⟩
  · exact .inl rfl
  have key : ∀ j : Fin 8, ladderSource j = (if fromLeft j then 0 else 1) ∨ 4 ≤ ladderSource j := by
    decide
  rcases key k with hk | hk
  · left
    show D.node c (ladderSource k) = _
    rw [hk]
    simp only [turnStart, Sum.elim_inr]
    cases fromLeft k <;> rfl
  · exact .inr ⟨c, _, hk, rfl⟩

/-- A piece stops at the end of the partner of its segment or inside its crossing. -/
theorem pieceHead_cases (hD : D.IsUncoloured) {y : D.Piece}
    (hy : D.pieceThickness (orientedState D) y ≠ 0) :
    D.pieceHead y = D.head (partner D (turnStart D y)) ∨
      ∃ c k, 4 ≤ k ∧ D.pieceHead y = D.node c k := by
  rw [present_iff hD] at hy
  rcases y with e | ⟨c, k⟩
  · exact .inl (by rw [turnStart, Sum.elim_inl, id, partner_of_plain hy]; rfl)
  have key : ∀ j : Fin 8, j ≠ 4 → j ≠ 5 →
      ladderTarget j = (if fromLeft j then 3 else 2) ∨ 4 ≤ ladderTarget j := by decide
  rcases key k hy.1 hy.2 with hk | hk
  · left
    show D.node c (ladderTarget k) = _
    rw [hk]
    simp only [turnStart, Sum.elim_inr]
    cases fromLeft k <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      first
        | (rw [(partner_strands c).1]; rfl)
        | (rw [(partner_strands c).2]; rfl)
  · exact .inr ⟨c, _, hk, rfl⟩

/-- Pieces that follow each other turn with one segment or pass to the next one. -/
theorem turnStart_of_follow (hD : D.IsUncoloured) {y y' : D.Piece}
    (hy : D.pieceThickness (orientedState D) y ≠ 0)
    (hy' : D.pieceThickness (orientedState D) y' ≠ 0) (h : D.pieceTail y' = D.pieceHead y) :
    turnStart D y' = turnStart D y ∨
      D.tail (turnStart D y') = D.head (partner D (turnStart D y)) ∧
        D.pieceHead y = D.head (partner D (turnStart D y)) := by
  rcases pieceHead_cases hD hy with hh | ⟨c, k, hk, hh⟩ <;>
    rcases pieceTail_cases y' with ht | ⟨c', k', hk', ht⟩
  · exact .inr ⟨ht.symm.trans (h.trans hh), hh⟩
  · exact absurd (ht.symm.trans (h.trans hh)) (D.inner_ne_end c' hk' _).2
  · exact absurd (hh.symm.trans (h.symm.trans ht)) (D.inner_ne_end c hk _).1
  · left
    rw [present_iff hD] at hy hy'
    rcases y with e | ⟨b, i⟩
    · exact absurd hh.symm (D.inner_ne_end c hk e).2
    rcases y' with e | ⟨b', i'⟩
    · exact absurd ht.symm (D.inner_ne_end c' hk' e).1
    change D.node b (ladderTarget i) = D.node c k at hh
    change D.node b' (ladderSource i') = D.node c' k' at ht
    obtain ⟨rfl, rfl⟩ := D.inner_inj hk hh.symm
    obtain ⟨rfl, rfl⟩ := D.inner_inj hk' ht.symm
    obtain ⟨rfl, hkk⟩ := D.inner_inj hk' (show D.node c' (ladderSource i') =
      D.node c (ladderTarget i) from h)
    have table : ∀ i j : Fin 8, ladderSource j = ladderTarget i → 4 ≤ ladderTarget i → i ≠ 4 →
        i ≠ 5 → j ≠ 4 → j ≠ 5 → fromLeft j = fromLeft i := by decide
    simp only [turnStart, Sum.elim_inr]
    rw [table i i' hkk hk hy.1 hy.2 hy'.1 hy'.2]

/-- A piece present that starts where a segment does. -/
theorem exists_piece_tail (hD : D.IsUncoloured) (e : Fin D.numEdges) :
    ∃ i, (D.resolution (orientedState D)).tail i = D.tail e ∧
      turnStart D (D.pieceAt (orientedState D) i) = e := by
  obtain ⟨y, hy, ht, hs⟩ : ∃ y : D.Piece, D.pieceThickness (orientedState D) y ≠ 0 ∧
      D.pieceTail y = D.tail e ∧ turnStart D y = e := by
    by_cases he : D.IsPlain e
    · exact ⟨.inl e, (present_iff hD _).2 he, rfl, rfl⟩
    rw [D.isPlain_iff, not_forall] at he
    obtain ⟨c | c, hc⟩ := he <;> rw [not_not] at hc <;> subst hc
    · exact ⟨.inr (c, 0), (present_iff hD _).2 (by simp), rfl, rfl⟩
    · exact ⟨.inr (c, 1), (present_iff hD _).2 (by simp), rfl, rfl⟩
  obtain ⟨i, rfl⟩ := D.exists_pieceAt hy
  exact ⟨i, ht, hs⟩

/-- A piece present that stops where a segment does. -/
theorem exists_piece_head (hD : D.IsUncoloured) (e : Fin D.numEdges) :
    ∃ i, (D.resolution (orientedState D)).head i = D.head e ∧
      turnStart D (D.pieceAt (orientedState D) i) = partner D e := by
  obtain ⟨y, hy, ht, hs⟩ : ∃ y : D.Piece, D.pieceThickness (orientedState D) y ≠ 0 ∧
      D.pieceHead y = D.head e ∧ turnStart D y = partner D e := by
    by_cases he : D.IsPlain e
    · exact ⟨.inl e, (present_iff hD _).2 he, rfl, (partner_of_plain he).symm⟩
    rw [D.isPlain_iff, not_forall] at he
    obtain ⟨c | c, hc⟩ := he <;> rw [not_not] at hc <;> subst hc
    · exact ⟨.inr (c, 6), (present_iff hD _).2 (by simp), rfl, (partner_strands c).1.symm⟩
    · exact ⟨.inr (c, 7), (present_iff hD _).2 (by simp), rfl, (partner_strands c).2.symm⟩
  obtain ⟨i, rfl⟩ := D.exists_pieceAt hy
  exact ⟨i, ht, hs⟩

section Disc

variable (hU : StrictConvex ℝ U) (hUi : (interior U).Nonempty) (hfit : FitsDisc D U m)
include hU hUi hfit

/-- A crossing with one segment in the disc has both there. -/
theorem inDisc_partner {e : Fin D.numEdges} :
    InDisc D U (partner D e) ↔ InDisc D U e := by
  suffices key : ∀ e, InDisc D U e → InDisc D U (partner D e) from
    ⟨fun h => partner_partner (D := D) e ▸ key _ h, key e⟩
  intro e he
  by_cases hp : D.IsPlain e
  · rwa [partner_of_plain hp]
  simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hp
  obtain ⟨c, rfl | rfl⟩ := hp
  all_goals
    have hc : m ≤ (c : ℕ) := not_lt.1 fun hlt => by
      obtain ⟨h₁, h₂⟩ := not_inDisc_of_outer hU.convex hUi hfit hlt
      first | exact h₁ he | exact h₂ he
    simp only [partner_overEdge, partner_underEdge]
    first | exact (hfit.2.2.2 c hc).2 | exact (hfit.2.2.2 c hc).1

/-- A piece lies in the disc with the segment of its way. -/
theorem isInner_iff (i : Fin (D.resolution (orientedState D)).numEdges) :
    IsInner U (D.resolution (orientedState D)) i ↔
      InDisc D U (turnStart D (D.pieceAt (orientedState D) i)) := by
  show D.pieceTail (D.pieceAt _ i) ∈ U ∧ D.pieceHead (D.pieceAt _ i) ∈ U ↔ _
  rcases D.pieceAt (orientedState D) i with e | ⟨c, k⟩
  · rfl
  constructor
  · intro h
    have hc : m ≤ (c : ℕ) := not_lt.1 fun hlt => by
      have hout := fun {z : ℝ × ℝ} (hz : z ∈ interior (convexHull ℝ (corners D c))) =>
        notMem_of_mem_interior hU.convex hUi (hfit.2.2.1 c hlt) hz
      rcases (piece_mem_interior c k).1 with q | q
      exacts [hout q h.1, hout q h.2]
    simp only [turnStart, Sum.elim_inr]
    split_ifs
    exacts [(inDisc_strands hfit hc).1, (inDisc_strands hfit hc).2]
  · intro h
    have hc : m ≤ (c : ℕ) := not_lt.1 fun hlt => by
      obtain ⟨h₁, h₂⟩ := not_inDisc_of_outer hU.convex hUi hfit hlt
      simp only [turnStart, Sum.elim_inr] at h
      rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] at h <;> split_ifs at h <;>
        first | exact h₁ h | exact h₂ h
    obtain ⟨⟨q₁, q₂⟩, q₃, q₄⟩ := hfit.2.2.2 c hc
    have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
      rintro z (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
    exact ⟨hsub (D.node_mem_hull c _), hsub (D.node_mem_hull c _)⟩

/-- A piece at a start of a segment in the disc lies in it. -/
theorem exists_inner_tail (hD : D.IsUncoloured) {e : Fin D.numEdges} (he : InDisc D U e) :
    ∃ i, IsInner U (D.resolution (orientedState D)) i ∧
      (D.resolution (orientedState D)).tail i = D.tail e ∧
      turnStart D (D.pieceAt (orientedState D) i) = e := by
  obtain ⟨i, hi, hs⟩ := exists_piece_tail hD e
  exact ⟨i, (isInner_iff hU hUi hfit i).2 (hs ▸ he), hi, hs⟩

/-- A piece at an end of a segment in the disc lies in it. -/
theorem exists_inner_head (hD : D.IsUncoloured) {e : Fin D.numEdges} (he : InDisc D U e) :
    ∃ i, IsInner U (D.resolution (orientedState D)) i ∧
      (D.resolution (orientedState D)).head i = D.head e ∧
      turnStart D (D.pieceAt (orientedState D) i) = partner D e := by
  obtain ⟨i, hi, hs⟩ := exists_piece_head hD e
  exact ⟨i, (isInner_iff hU hUi hfit i).2
    (hs ▸ (inDisc_partner hU hUi hfit).2 he), hi, hs⟩

/-- Where a segment outside meets one inside, the rim has an end. -/
theorem mem_rimEnds_of_outer (hD : D.IsUncoloured) {e e' : Fin D.numEdges} (he : InDisc D U e)
    (he' : ¬ InDisc D U e') :
    (D.head e' = D.tail e → D.tail e ∈ rimEnds U (D.resolution (orientedState D))) ∧
      (D.tail e' = D.head e → D.head e ∈ rimEnds U (D.resolution (orientedState D))) := by
  classical
  set Γ := D.resolution (orientedState D)
  have hΓ := Locality.isArcEnd_orientedState hU hUi hfit hD
  have out : ∀ {i}, turnStart D (D.pieceAt (orientedState D) i) = e' ∨
      turnStart D (D.pieceAt (orientedState D) i) = partner D e' →
        Γ.tail i ∉ U ∨ Γ.head i ∉ U := fun {i} h => not_and_or.1 fun hin => by
    have := (isInner_iff hU hUi hfit i).1 hin
    rcases h with h | h <;> rw [h] at this
    exacts [he' this, he' ((inDisc_partner hU hUi hfit).1 this)]
  constructor <;> intro hp
  · obtain ⟨f, hf, hft, -⟩ := exists_inner_tail hU hUi hfit hD he
    obtain ⟨i, hi, hs⟩ := exists_piece_head hD e'
    have hfm : f ∈ innerAt U Γ (D.tail e) :=
      Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inl hft), hf⟩
    exact ⟨he.1, f, (innerAt_outer hΓ he.1 hfm (out (.inr hs))
      (by rw [← hp, ← hi]; exact right_mem_segment ℝ _ _)).2.1⟩
  · obtain ⟨f, hf, hfh, -⟩ := exists_inner_head hU hUi hfit hD he
    obtain ⟨i, hi, hs⟩ := exists_piece_tail hD e'
    have hfm : f ∈ innerAt U Γ (D.head e) :=
      Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inr hfh), hf⟩
    exact ⟨he.2, f, (innerAt_outer hΓ he.2 hfm (out (.inl hs))
      (by rw [← hp, ← hi]; exact left_mem_segment ℝ _ _)).2.1⟩

/-- A point at which two pieces inside follow each other is no end on the rim. -/
theorem notMem_rimEnds_of_join (hD : D.IsUncoloured) {e e' : Fin D.numEdges} (he : InDisc D U e)
    (he' : InDisc D U e') (h : D.tail e' = D.head e) :
    D.head e ∉ rimEnds U (D.resolution (orientedState D)) := by
  classical
  intro hp
  obtain ⟨i, hi, hit, -⟩ := exists_inner_tail hU hUi hfit hD he'
  obtain ⟨j, hj, hjh, -⟩ := exists_inner_head hU hUi hfit hD he
  have := eq_of_mem_innerAt hp
    (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inl (hit.trans h)), hi⟩)
    (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inr hjh), hj⟩)
  subst this
  exact (D.resolution (orientedState D)).tail_ne_head i ((hit.trans h).trans hjh.symm)

variable (h : IsArcIndex D U L g)
include h

omit hU hUi hfit in
/-- The segment after the last of an arc leaves. -/
theorem not_inDisc_next (i : Fin a) :
    ¬ InDisc D U (nextEdge D (g i (L i - 1))) :=
  (h.isExit i).2 _ (tail_nextEdge _)

/-- **The ends on the rim are the ends of the arcs.** -/
theorem rimEnds_orientedState (hD : D.IsUncoloured) :
    rimEnds U (D.resolution (orientedState D)) =
      range (fun i => D.tail (g i 0)) ∪ range (fun i => D.head (g i (L i - 1))) := by
  classical
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨-, f, hf⟩ := id hp
    obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1
      (show f ∈ innerAt U (D.resolution (orientedState D)) p by simp [hf])
    have hs := (isInner_iff hU hUi hfit f).1 hfin
    set y := D.pieceAt (orientedState D) f with hy
    have hyp := D.pieceThickness_pieceAt (orientedState D) f
    have node : ∀ c k, 4 ≤ k → p = D.node c k → m ≤ (c : ℕ) → False := by
      intro c k hk hpc hc
      obtain ⟨e, -, he, hep, -, -⟩ :=
        exists_outer_of_mem_rimEnds (Locality.isArcEnd_orientedState hU hUi hfit hD) hp
      have := (isInner_iff hU hUi hfit e).not.1 (fun hi => he.elim (· hi.1) (· hi.2))
      rcases PlaneWeb.mem_segmentsThrough.1 hep with q | q
      · rcases pieceTail_cases (D.pieceAt (orientedState D) e) with ht | ⟨c', k', hk', ht⟩
        · exact (D.inner_ne_end c hk _).1 (hpc.symm.trans (q.symm.trans ht))
        · rcases he' : D.pieceAt (orientedState D) e with e₀ | ⟨b, j⟩
          · exact (D.inner_ne_end c hk e₀).1 (hpc.symm.trans (q.symm.trans
              (congrArg D.pieceTail he')))
          · obtain ⟨rfl, -⟩ := D.inner_inj hk (hpc.symm.trans (q.symm.trans
              (congrArg D.pieceTail he')))
            rw [he'] at this
            simp only [turnStart, Sum.elim_inr] at this
            split_ifs at this
            exacts [this (inDisc_strands hfit hc).1, this (inDisc_strands hfit hc).2]
      · rcases he' : D.pieceAt (orientedState D) e with e₀ | ⟨b, j⟩
        · exact (D.inner_ne_end c hk e₀).2 (hpc.symm.trans (q.symm.trans
            (congrArg D.pieceHead he')))
        · obtain ⟨rfl, -⟩ := D.inner_inj hk (hpc.symm.trans (q.symm.trans
            (congrArg D.pieceHead he')))
          rw [he'] at this
          simp only [turnStart, Sum.elim_inr] at this
          split_ifs at this
          exacts [this (inDisc_strands hfit hc).1, this (inDisc_strands hfit hc).2]
    have inside : ∀ c k, 4 ≤ k → D.pieceTail y = D.node c k ∨ D.pieceHead y = D.node c k →
        m ≤ (c : ℕ) := by
      intro c k hk hck
      rcases hy' : y with e₀ | ⟨b, j⟩
      · rw [hy'] at hck
        rcases hck with q | q
        exacts [absurd q.symm (D.inner_ne_end c hk e₀).1, absurd q.symm (D.inner_ne_end c hk e₀).2]
      · rw [hy'] at hck hs
        obtain rfl : c = b := by
          rcases hck with q | q <;> exact (D.inner_inj hk q.symm).1
        refine not_lt.1 fun hlt => ?_
        obtain ⟨h₁, h₂⟩ := not_inDisc_of_outer hU.convex hUi hfit hlt
        simp only [turnStart, Sum.elim_inr] at hs
        rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] at hs <;>
          split_ifs at hs <;> first | exact h₁ hs | exact h₂ hs
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with q | q
    · rcases pieceTail_cases y with ht | ⟨c, k, hk, ht⟩
      · obtain ⟨i, k, hk, hik⟩ := h.cover _ hs
        refine .inl ⟨i, ?_⟩
        rcases k with _ | k
        · rw [← q]; show _ = D.pieceTail y; rw [ht, ← hik]
        · refine absurd hp ?_
          rw [← q, show (D.resolution (orientedState D)).tail f = D.tail (turnStart D y) from ht,
            ← hik, h.next i k hk]
          exact notMem_rimEnds_of_join hU hUi hfit hD (h.inDisc i k (by omega))
            (h.inDisc i (k + 1) hk) (h.next i k hk)
      · exact (node c k hk (q.symm.trans ht) (inside c k hk (.inl ht))).elim
    · rcases pieceHead_cases hD hyp with ht | ⟨c, k, hk, ht⟩
      · obtain ⟨i, k, hk, hik⟩ := h.cover _ ((inDisc_partner hU hUi hfit).2 hs)
        refine .inr ⟨i, ?_⟩
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hlast | hlt
        · rw [← q]; show _ = D.pieceHead y
          rw [ht, ← hik]
          simp only [show L i - 1 = k by omega]
        · refine absurd hp ?_
          rw [← q, show (D.resolution (orientedState D)).head f =
            D.head (partner D (turnStart D y)) from ht, ← hik]
          exact notMem_rimEnds_of_join hU hUi hfit hD (h.inDisc i k hk) (h.inDisc i (k + 1) hlt)
            (h.next i k hlt)
      · exact (node c k hk (q.symm.trans ht) (inside c k hk (.inr ht))).elim
  · rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨e', he', -⟩ := D.existsUnique_prev (g i 0)
      exact (mem_rimEnds_of_outer hU hUi hfit hD (h.inDisc i 0 (h.length_pos i))
        ((h.isEntry i).2 e' he')).1 he'
    · have hk : L i - 1 < L i := Nat.sub_lt (h.length_pos i) one_pos
      exact (mem_rimEnds_of_outer hU hUi hfit hD (h.inDisc i _ hk)
        (not_inDisc_next h i)).2 (tail_nextEdge _)

omit hU hUi hfit in
/-- The ends of the arcs are different points. -/
theorem rimPoints_injective :
    Function.Injective (Sum.elim (fun i => D.tail (g i 0)) fun i => D.head (g i (L i - 1))) := by
  rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · exact congrArg Sum.inl (h.inj i j 0 (h.length_pos i) 0 (h.length_pos j)
      (D.tail_injective e)).1
  · exact absurd (h.inDisc j _ (Nat.sub_lt (h.length_pos j) one_pos))
      ((h.isEntry i).2 _ e.symm)
  · exact absurd (h.inDisc i _ (Nat.sub_lt (h.length_pos i) one_pos))
      ((h.isEntry j).2 _ e)
  · exact congrArg Sum.inr (h.inj i j _ (Nat.sub_lt (h.length_pos i) one_pos) _
      (Nat.sub_lt (h.length_pos j) one_pos) (D.head_injective e)).1

/-- The rim has two ends for each arc. -/
theorem ncard_rimEnds_orientedState (hD : D.IsUncoloured) :
    (rimEnds U (D.resolution (orientedState D))).ncard = 2 * a := by
  rw [rimEnds_orientedState hU hUi hfit h hD, ← Set.Sum.elim_range, ← image_univ,
    ncard_image_of_injective _ (rimPoints_injective h), ncard_univ, Nat.card_sum,
    Nat.card_fin, two_mul]

/-- The segments that leave have one for each arc as Euler characteristic. -/
theorem eulerOf_leaving_orientedState (hD : D.IsUncoloured)
    [DecidablePred fun e => (D.resolution (orientedState D)).tail e ∉ U ∨
      (D.resolution (orientedState D)).head e ∉ U] :
    (D.resolution (orientedState D)).eulerOf (Finset.univ.filter fun e =>
      (D.resolution (orientedState D)).tail e ∉ U ∨ (D.resolution (orientedState D)).head e ∉ U) =
        (a : ℤ) := by
  classical
  set Γ := D.resolution (orientedState D)
  have h1 := thickness_orientedState hD
  obtain ⟨ht, hh⟩ := Locality.ends_injective_of_thin h1
  refine Eq.trans ?_ ((Locality.eulerOf_leaving (U := U) h1).trans ?_)
  · congr!
  suffices hset : ((Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.head) \
      (Finset.univ.filter fun e => Γ.tail e ∈ U ∧ Γ.head e ∈ U).image Γ.tail =
        Finset.univ.image fun i => D.head (g i (L i - 1)) by
    rw [hset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    exact fun i j e => Sum.inr_injective (rimPoints_injective h (a₁ := .inr i) (a₂ := .inr j) e)
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hno⟩
    obtain ⟨f', hf'⟩ := (Locality.exists_next_of_thin h1 f).1
    have hout : ¬ IsInner U Γ f' := fun hin => hno f' hin hf'
    have hs := (isInner_iff hU hUi hfit f).1 hf
    have hs' := (isInner_iff hU hUi hfit f').not.1 hout
    rcases turnStart_of_follow hD (D.pieceThickness_pieceAt _ f) (D.pieceThickness_pieceAt _ f')
      hf' with e | ⟨e, hhead⟩
    · exact absurd (e ▸ hs) hs'
    · obtain ⟨i, k, hk, hik⟩ := h.cover _ ((inDisc_partner hU hUi hfit).2 hs)
      refine ⟨i, ?_⟩
      rw [show Γ.head f = _ from hhead, ← hik]
      congr 2
      by_contra hne
      have hlt : k + 1 < L i := by omega
      refine hs' ?_
      rw [show turnStart D (D.pieceAt (orientedState D) f') = g i (k + 1) from
        D.tail_injective (e.trans (by rw [← hik, h.next i k hlt]))]
      exact h.inDisc i (k + 1) hlt
  · rintro ⟨i, rfl⟩
    have hk : L i - 1 < L i := Nat.sub_lt (h.length_pos i) one_pos
    obtain ⟨f, hf, hfh, -⟩ := exists_inner_head hU hUi hfit hD (h.inDisc i _ hk)
    refine ⟨⟨f, hf, hfh⟩, fun f' hf' e => ?_⟩
    obtain ⟨-, hp⟩ : _ ∧ D.head (g i (L i - 1)) ∈ rimEnds U Γ :=
      ⟨trivial, (rimEnds_orientedState hU hUi hfit h hD).superset (.inr ⟨i, rfl⟩)⟩
    have := eq_of_mem_innerAt hp
      (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inl e), hf'⟩)
      (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inr hfh), hf⟩)
    subst this
    exact Γ.tail_ne_head f' (e.trans hfh.symm)

end Disc

/-- The colour of the place after a segment is that of the place of its partner. -/
def IsPlaceColouring (D : DrawnDiagram) (L : Fin a → ℕ) (g : Fin a → ℕ → Fin D.numEdges)
    (Q : Fin a → ℕ → α) : Prop :=
  ∀ i k j l, k < L i → l < L j → g j l = partner D (g i k) → Q i (k + 1) = Q j l

section Places

variable {D' : DrawnDiagram} {L' : Fin a → ℕ} {g' : Fin a → ℕ → Fin D'.numEdges}
  (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g) (h' : IsArcIndex D' U L' g')
include hA h

omit h in
/-- The pieces of one way through the smoothing have one colour. -/
theorem colour_eq_start {C : Fin (D.resolution (orientedState D)).numEdges → α}
    (hfol : ∀ e f, IsInner U (D.resolution (orientedState D)) e →
      IsInner U (D.resolution (orientedState D)) f →
      (D.resolution (orientedState D)).tail f = (D.resolution (orientedState D)).head e →
        C f = C e)
    {f i : Fin (D.resolution (orientedState D)).numEdges}
    (hf : IsInner U (D.resolution (orientedState D)) f)
    (hi : (D.resolution (orientedState D)).tail i =
      D.tail (turnStart D (D.pieceAt (orientedState D) f))) :
    C f = C i := by
  obtain ⟨hU, -, hUi, hD, -, hfit, -⟩ := id hA
  obtain ⟨ht, -⟩ := Locality.ends_injective_of_thin (thickness_orientedState hD)
  have hs := (isInner_iff hU hUi hfit f).1 hf
  have hyp := D.pieceThickness_pieceAt (orientedState D) f
  -- a piece before
  have back : ∀ (c : Fin D.numCrossings) (j k : Fin 8)
      (f' : Fin (D.resolution (orientedState D)).numEdges),
      fromLeft j = fromLeft k → ladderTarget j = ladderSource k → j ≠ 4 ∧ j ≠ 5 →
      D.pieceAt (orientedState D) f' = .inr (c, k) → IsInner U (D.resolution (orientedState D)) f' →
      ∃ f₀, D.pieceAt (orientedState D) f₀ = .inr (c, j) ∧
        IsInner U (D.resolution (orientedState D)) f₀ ∧ C f' = C f₀ := by
    intro c j k f' hjk hts hj hf' hin
    obtain ⟨f₀, hf₀⟩ := D.exists_pieceAt ((present_iff hD (.inr (c, j))).2 hj)
    have hin₀ : IsInner U (D.resolution (orientedState D)) f₀ := (isInner_iff hU hUi hfit f₀).2 (by
      have := (isInner_iff hU hUi hfit f').1 hin
      rw [hf'] at this
      rw [hf₀]
      simpa [turnStart, hjk] using this)
    refine ⟨f₀, hf₀, hin₀, hfol f₀ f' hin₀ hin ?_⟩
    show D.pieceTail (D.pieceAt _ f') = D.pieceHead (D.pieceAt _ f₀)
    rw [hf', hf₀]
    exact congrArg (D.node c) hts.symm
  have first : ∀ {f' : Fin (D.resolution (orientedState D)).numEdges},
      D.pieceTail (D.pieceAt (orientedState D) f') =
        D.tail (turnStart D (D.pieceAt (orientedState D) f)) → C f' = C i := fun {f'} e => by
    rw [show f' = i from ht (e.trans hi.symm)]
  rcases hy : D.pieceAt (orientedState D) f with e | ⟨c, k⟩
  · exact first (by rw [hy]; rfl)
  have hk := (present_iff hD _).1 hyp
  rw [hy] at hk
  have table : ∀ j : Fin 8, j ≠ 4 → j ≠ 5 → ladderSource j = (if fromLeft j then 0 else 1) ∨
      let j₁ := ![0, 1, 0, 1, 0, 0, 3, 2] j
      fromLeft j₁ = fromLeft j ∧ ladderTarget j₁ = ladderSource j ∧ (j₁ ≠ 4 ∧ j₁ ≠ 5) ∧
        (ladderSource j₁ = (if fromLeft j₁ then 0 else 1) ∨
          let j₂ := ![0, 1, 0, 1, 0, 0, 3, 2] j₁
          fromLeft j₂ = fromLeft j₁ ∧ ladderTarget j₂ = ladderSource j₁ ∧ (j₂ ≠ 4 ∧ j₂ ≠ 5) ∧
            ladderSource j₂ = (if fromLeft j₂ then 0 else 1)) := by
    decide
  have start : ∀ {f' : Fin (D.resolution (orientedState D)).numEdges} {j : Fin 8},
      D.pieceAt (orientedState D) f' = .inr (c, j) →
      fromLeft j = fromLeft k → ladderSource j = (if fromLeft j then 0 else 1) → C f' = C i := by
    intro f' j hf' hjk hj
    refine first ?_
    rw [hf', hy]
    show D.node c (ladderSource j) = _
    rw [hj, hjk]
    simp only [turnStart, Sum.elim_inr]
    cases fromLeft k <;> rfl
  rcases table k hk.1 hk.2 with h₀ | ⟨e₁, t₁, p₁, h₁ | ⟨e₂, t₂, p₂, h₂⟩⟩
  · exact start hy rfl h₀
  · obtain ⟨f₁, hf₁, -, hC⟩ := back c _ k f e₁ t₁ p₁ hy hf
    exact hC.trans (start hf₁ e₁ h₁)
  · obtain ⟨f₁, hf₁, hin₁, hC⟩ := back c _ k f e₁ t₁ p₁ hy hf
    obtain ⟨f₂, hf₂, -, hC'⟩ := back c _ _ f₁ e₂ t₂ p₂ hf₁ hin₁
    exact hC.trans (hC'.trans (start hf₂ (e₂.trans e₁) h₂))

/-- A colouring of the places colours the pieces along the web. -/
theorem exists_colouring_of_places [Nonempty α] {Q : Fin a → ℕ → α}
    (hQ : IsPlaceColouring D L g Q) :
    ∃ col : Fin (D.resolution (orientedState D)).numEdges → α,
      (∀ e f, IsInner U (D.resolution (orientedState D)) e →
        IsInner U (D.resolution (orientedState D)) f →
        (D.resolution (orientedState D)).tail f = (D.resolution (orientedState D)).head e →
          col f = col e) ∧
      (∀ f i k, k < L i → turnStart D (D.pieceAt (orientedState D) f) = g i k →
        col f = Q i k) := by
  classical
  obtain ⟨hU, -, hUi, hD, -, hfit, -⟩ := id hA
  let col : Fin (D.resolution (orientedState D)).numEdges → α := fun f =>
    if hf : ∃ i k, k < L i ∧ turnStart D (D.pieceAt (orientedState D) f) = g i k then
      Q hf.choose hf.choose_spec.choose
    else Classical.arbitrary α
  have hcol : ∀ f i k, k < L i → turnStart D (D.pieceAt (orientedState D) f) = g i k →
      col f = Q i k := fun f i k hk e => by
    have hf : ∃ i k, k < L i ∧ turnStart D (D.pieceAt (orientedState D) f) = g i k := ⟨i, k, hk, e⟩
    obtain ⟨hk', e'⟩ := hf.choose_spec.choose_spec
    obtain ⟨e₁, e₂⟩ := h.inj _ _ _ hk' _ hk (e'.symm.trans e)
    simp only [col, dif_pos hf]
    exact congr_arg₂ Q e₁ e₂
  refine ⟨col, fun f f' hf hf' hff => ?_, hcol⟩
  obtain ⟨i, k, hk, hik⟩ := h.cover _ ((isInner_iff hU hUi hfit f).1 hf)
  obtain ⟨j, l, hl, hjl⟩ := h.cover _ ((isInner_iff hU hUi hfit f').1 hf')
  rw [hcol f i k hk hik.symm, hcol f' j l hl hjl.symm]
  rcases turnStart_of_follow hD (D.pieceThickness_pieceAt _ f) (D.pieceThickness_pieceAt _ f')
    hff with e | ⟨e, -⟩
  · obtain ⟨rfl, rfl⟩ := h.inj j i l hl k hk (by rw [hjl, hik, e])
    rfl
  · rw [← hjl, ← hik] at e
    obtain ⟨p, q, hq, hpq⟩ := h.cover _ ((inDisc_partner hU hUi hfit).2 (h.inDisc i k hk))
    rw [← hpq] at e
    have hlt : q + 1 < L p := by
      by_contra hcon
      exact (h.isExit p).2 _ (by rw [show L p - 1 = q by omega]; exact e) (h.inDisc j l hl)
    obtain ⟨rfl, rfl⟩ := h.inj j p l hl (q + 1) hlt
      (D.tail_injective (e.trans (h.next p q hlt).symm))
    exact hQ j q i k hq hk (by rw [hpq, partner_partner])

/-- Colours along the web colour the places. -/
theorem exists_places_of_colouring {C : Fin (D.resolution (orientedState D)).numEdges → α}
    (hfol : ∀ e f, IsInner U (D.resolution (orientedState D)) e →
      IsInner U (D.resolution (orientedState D)) f →
      (D.resolution (orientedState D)).tail f = (D.resolution (orientedState D)).head e →
        C f = C e) :
    ∃ R : Fin a → ℕ → α, IsPlaceColouring D L g R ∧
      (∀ f i k, k < L i → IsInner U (D.resolution (orientedState D)) f →
        turnStart D (D.pieceAt (orientedState D) f) = g i k → C f = R i k) ∧
      ∀ f i, IsInner U (D.resolution (orientedState D)) f →
        (D.resolution (orientedState D)).head f = D.head (g i (L i - 1)) → C f = R i (L i) := by
  classical
  obtain ⟨hU, -, hUi, hD, -, hfit, -⟩ := id hA
  obtain ⟨-, hh⟩ := Locality.ends_injective_of_thin (thickness_orientedState hD)
  choose T hTin hT hTs using fun e : {e // InDisc D U e} => exists_inner_tail hU hUi hfit hD e.2
  choose H hHin hH hHs using fun e : {e // InDisc D U e} => exists_inner_head hU hUi hfit hD e.2
  have last : ∀ i, InDisc D U (g i (L i - 1)) := fun i =>
    h.inDisc i _ (Nat.sub_lt (h.length_pos i) one_pos)
  let R : Fin a → ℕ → α := fun i k =>
    if hk : k < L i then C (T ⟨g i k, h.inDisc i k hk⟩) else C (H ⟨g i (L i - 1), last i⟩)
  have hR : ∀ f i k, k < L i → IsInner U (D.resolution (orientedState D)) f →
      turnStart D (D.pieceAt (orientedState D) f) = g i k → C f = R i k := fun f i k hk hf e => by
    simp only [R, dif_pos hk]
    exact colour_eq_start hA hfol hf (by rw [e]; exact hT _)
  refine ⟨R, fun i k j l hk hl e => ?_, hR, fun f i hf e => ?_⟩
  · have hend : C (H ⟨g i k, h.inDisc i k hk⟩) = R j l :=
      hR _ j l hl (hHin _) ((hHs _).trans e.symm)
    rw [← hend]
    by_cases hk' : k + 1 < L i
    · simp only [R, dif_pos hk']
      exact hfol _ _ (hHin _) (hTin _) (((hT _).trans (h.next i k hk')).trans (hH _).symm)
    · simp only [R, dif_neg hk']
      obtain rfl : k = L i - 1 := by omega
      rfl
  · simp only [R, dif_neg (lt_irrefl (L i))]
    rw [hh (e.trans (hH ⟨_, last i⟩).symm)]

include h'

/-- **The components are counted by colourings of the places** through which all others
factor. -/
theorem rimCount_eq_card_of_places {κ : Type} [Fintype κ] [Nonempty κ]
    (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
    (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
    {Q Q' : Fin a → ℕ → κ} (hQ : IsPlaceColouring D L g Q) (hQ' : IsPlaceColouring D' L' g' Q')
    (h0 : ∀ i, Q i 0 = Q' i 0) (hlast : ∀ i, Q i (L i) = Q' i (L' i))
    (hsurj : ∀ x, ∃ i k, (k < L i ∧ Q i k = x) ∨ k < L' i ∧ Q' i k = x)
    (huniv : ∀ R R' : Fin a → ℕ → Set Trace.Space, IsPlaceColouring D L g R →
      IsPlaceColouring D' L' g' R' → (∀ i, R i 0 = R' i 0) → (∀ i, R i (L i) = R' i (L' i)) →
      ∃ G : κ → Set Trace.Space, (∀ i k, k < L i → R i k = G (Q i k)) ∧
        ∀ i k, k < L' i → R' i k = G (Q' i k)) :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) =
      Fintype.card κ := by
  classical
  obtain ⟨hU, -, hUi, hD, hD', hfit, hfit', -⟩ := id hA
  set Γ := D.resolution (orientedState D)
  set Γ' := D'.resolution (orientedState D')
  have hr := rimEnds_orientedState hU hUi hfit h hD
  have hr' := rimEnds_orientedState hU hUi hfit' h' hD'
  have hrim : rimEnds U Γ = rimEnds U Γ' :=
    hr.trans (Eq.trans (by simp only [hs, he]) hr'.symm)
  have atStart : ∀ {E : DrawnDiagram} (hfitE : FitsDisc E U m) (hE : E.IsUncoloured)
      {e : Fin E.numEdges}, InDisc E U e →
      E.tail e ∈ rimEnds U (E.resolution (orientedState E)) →
      ∀ f ∈ innerAt U (E.resolution (orientedState E)) (E.tail e),
        IsInner U (E.resolution (orientedState E)) f ∧
          turnStart E (E.pieceAt (orientedState E) f) = e := by
    intro E hfitE hE e he' hp f hf
    obtain ⟨f₀, hf₀, ht₀, hs₀⟩ := exists_inner_tail hU hUi hfitE hE he'
    rw [eq_of_mem_innerAt hp hf
      (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inl ht₀), hf₀⟩)]
    exact ⟨hf₀, hs₀⟩
  have atEnd : ∀ {E : DrawnDiagram} (hfitE : FitsDisc E U m) (hE : E.IsUncoloured)
      {e : Fin E.numEdges}, InDisc E U e →
      E.head e ∈ rimEnds U (E.resolution (orientedState E)) →
      ∀ f ∈ innerAt U (E.resolution (orientedState E)) (E.head e),
        IsInner U (E.resolution (orientedState E)) f ∧
          (E.resolution (orientedState E)).head f = E.head e ∧
          turnStart E (E.pieceAt (orientedState E) f) = partner E e := by
    intro E hfitE hE e he' hp f hf
    obtain ⟨f₀, hf₀, hh₀, hs₀⟩ := exists_inner_head hU hUi hfitE hE he'
    rw [eq_of_mem_innerAt hp hf
      (Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 (.inr hh₀), hf₀⟩)]
    exact ⟨hf₀, hh₀, hs₀⟩
  have first : ∀ i, InDisc D U (g i 0) ∧ InDisc D' U (g' i 0) := fun i =>
    ⟨h.inDisc i 0 (h.length_pos i), h'.inDisc i 0 (h'.length_pos i)⟩
  have last : ∀ i, InDisc D U (g i (L i - 1)) ∧ InDisc D' U (g' i (L' i - 1)) := fun i =>
    ⟨h.inDisc i _ (Nat.sub_lt (h.length_pos i) one_pos),
      h'.inDisc i _ (Nat.sub_lt (h'.length_pos i) one_pos)⟩
  obtain ⟨col, hfol, hcol⟩ := exists_colouring_of_places hA h hQ
  obtain ⟨col', hfol', hcol'⟩ := exists_colouring_of_places hA.symm h' hQ'
  refine rimCount_eq_card (col := col) (col' := col') (thickness_orientedState hD)
    (thickness_orientedState hD') hrim ⟨hfol, hfol', fun p hp f hf f' hf' => ?_⟩ (fun x => ?_)
    fun C C' hC => ?_
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hr ▸ hp
    · obtain ⟨-, e⟩ := atStart hfit hD (first i).1 hp f hf
      obtain ⟨-, e'⟩ := atStart hfit' hD' (first i).2
        ((hs i).symm ▸ hrim ▸ hp) f' ((hs i).symm ▸ hf')
      rw [hcol f i 0 (h.length_pos i) e, hcol' f' i 0 (h'.length_pos i) e', h0]
    · obtain ⟨-, -, e⟩ := atEnd hfit hD (last i).1 hp f hf
      obtain ⟨-, -, e'⟩ := atEnd hfit' hD' (last i).2
        ((he i).symm ▸ hrim ▸ hp) f' ((he i).symm ▸ hf')
      obtain ⟨j, l, hl, hjl⟩ := h.cover _ ((inDisc_partner hU hUi hfit).2 (last i).1)
      obtain ⟨j', l', hl', hjl'⟩ := h'.cover _ ((inDisc_partner hU hUi hfit').2 (last i).2)
      rw [hcol f j l hl (e.trans hjl.symm), hcol' f' j' l' hl' (e'.trans hjl'.symm),
        ← hQ i _ j l (Nat.sub_lt (h.length_pos i) one_pos) hl hjl,
        ← hQ' i _ j' l' (Nat.sub_lt (h'.length_pos i) one_pos) hl' hjl',
        Nat.sub_add_cancel (n := L i) (m := 1) (h.length_pos i),
        Nat.sub_add_cancel (n := L' i) (m := 1) (h'.length_pos i), hlast]
  · obtain ⟨i, k, ⟨hk, hx⟩ | ⟨hk, hx⟩⟩ := hsurj x
    · obtain ⟨f, hf, -, e⟩ := exists_inner_tail hU hUi hfit hD (h.inDisc i k hk)
      exact .inl ⟨f, hf, (hcol f i k hk e).trans hx⟩
    · obtain ⟨f, hf, -, e⟩ := exists_inner_tail hU hUi hfit' hD' (h'.inDisc i k hk)
      exact .inr ⟨f, hf, (hcol' f i k hk e).trans hx⟩
  · obtain ⟨R, hRp, hR, hRe⟩ := exists_places_of_colouring hA h hC.follow
    obtain ⟨R', hRp', hR', hRe'⟩ := exists_places_of_colouring hA.symm h' hC.followTop
    have point : ∀ {p}, p ∈ rimEnds U Γ → ∃ f ∈ innerAt U Γ p, ∃ f' ∈ innerAt U Γ' p, C f = C' f' :=
      fun {p} hp => by
        obtain ⟨-, f, hf⟩ := id hp
        obtain ⟨-, f', hf'⟩ := id (hrim ▸ hp)
        have m := hf ▸ Finset.mem_singleton_self f
        have m' := hf' ▸ Finset.mem_singleton_self f'
        exact ⟨f, m, f', m', hC.across p hp f m f' m'⟩
    have hfirst : ∀ i, R i 0 = R' i 0 := fun i => by
      have hp : D.tail (g i 0) ∈ rimEnds U Γ := hr.superset (.inl ⟨i, rfl⟩)
      obtain ⟨f, hf, f', hf', e⟩ := point hp
      obtain ⟨hfi, es⟩ := atStart hfit hD (first i).1 hp f hf
      obtain ⟨hfi', es'⟩ := atStart hfit' hD' (first i).2 ((hs i).symm ▸ hrim ▸ hp) f'
        ((hs i).symm ▸ hf')
      rw [← hR f i 0 (h.length_pos i) hfi es, ← hR' f' i 0 (h'.length_pos i) hfi' es', e]
    have hfinal : ∀ i, R i (L i) = R' i (L' i) := fun i => by
      have hp : D.head (g i (L i - 1)) ∈ rimEnds U Γ := hr.superset (.inr ⟨i, rfl⟩)
      obtain ⟨f, hf, f', hf', e⟩ := point hp
      obtain ⟨hfi, eh, -⟩ := atEnd hfit hD (last i).1 hp f hf
      obtain ⟨hfi', eh', -⟩ := atEnd hfit' hD' (last i).2 ((he i).symm ▸ hrim ▸ hp) f'
        ((he i).symm ▸ hf')
      rw [← hRe f i hfi eh, ← hRe' f' i hfi' eh', e]
    obtain ⟨G, hG, hG'⟩ := huniv R R' hRp hRp' hfirst hfinal
    refine ⟨G, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨i, k, hk, hik⟩ := h.cover _ ((isInner_iff hU hUi hfit f).1 hf)
      rw [hR f i k hk hf hik.symm, hcol f i k hk hik.symm, hG i k hk]
    · obtain ⟨i, k, hk, hik⟩ := h'.cover _ ((isInner_iff hU hUi hfit' f).1 hf)
      rw [hR' f i k hk hf hik.symm, hcol' f i k hk hik.symm, hG' i k hk]

end Places

end FloerLinks.OnePigment

end
