/-
The correspondence between the arcs of a drawn link and those of the record of its mirror image.
-/
import Canon.Bridge.Proofs.KhRTwo.Arcs
import Canon.Bridge.Proofs.KhRTwo.Naming
import Canon.Lemmas.FoamCategories.KhRTwo.SideColouring

/-!
# The dictionary of arcs of a drawn link

The starts of the segments of a drawn link name them in the record of its mirror image.  So the
circles of its resolutions are those of the states of the record, and the winding colours colour
the resolutions.

## Main results

* `KhRTwo.exists_isNaming`: the names.
* `KhRTwo.exists_isOver`: every marked point lies over a plain segment.
* `KhRTwo.exists_arcDictionary`: the dictionary.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode FoamCat.KhRTwo GlFoam Set Real
open Canon.LinkHomology Canon.VirtualTangleDiagram

namespace KhRTwo

variable {X : DrawnLink} {comp : Fin X.diagram.numEdges → Fin X.numComponents}
  {u : Fin X.diagram.numEdges → ℝ → ℝ} (H : IsTracing X.diagram X.link X.chart comp u)

/-- The slots of the strands of a crossing with the other sign. -/
theorem slots_eq (E : Canon.LinkDiagram) {c : Fin E.numCrossings} {P : Prop} [Decidable P]
    (h : E.isPositive c = true ↔ ¬P) (l : Bool) :
    E.outSlot c (l == E.isPositive c) = cornerSlot P (bif l then 2 else 3) ∧
      E.inSlot c (l == E.isPositive c) = cornerSlot P (bif l then 0 else 1) := by
  by_cases hp : P <;>
    simp only [hp, not_true_eq_false, not_false_eq_true, iff_true, iff_false,
      Bool.not_eq_true] at h <;>
    cases l <;> simp [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, cornerSlot, h, hp]
  rfl

/-- The starts of the segments name them in the record. -/
theorem exists_isNaming :
    ∃ σ : Fin X.diagram.numCrossings ≃ Fin (mirrorDrawn X).diagram.numCrossings,
      IsNaming X.diagram (mirrorDrawn X).diagram σ (startMark H) ∧ ∀ c, IsAt X c (σ c) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_crossings H
  have hslot := fun c => slots_eq (mirrorDrawn X).diagram (hσ c).2.1
  refine ⟨σ, ⟨fun c => (hσ c).2.1, fun e z hz => ?_, fun e he => ?_, fun c l => ?_, fun c l => ?_,
    fun e z hz => ?_, exists_startMark_eq_inr H, fun e f k => exists_iterate_of_startMark H⟩,
    fun c => (hσ c).1⟩
  · obtain ⟨x, -, rfl⟩ := exists_isLast_of_pointAt_eq hz
    exact congrArg Prod.snd (slotEnd_outSlot (mirrorDrawn X).drawing x)
  · rw [startMark_succEdge]
    exact pointAt_of_isPlain H he (right_mem_Icc.2 zero_le_one)
  · rw [startMark_succEdge_strand H ((hσ c).2.2 l), (hslot c l).1]
  · obtain ⟨z, hz, he⟩ := edge_startMark_strand H ((hσ c).2.2 l)
    exact ⟨z, hz, he.trans (by rw [(hslot c l).2])⟩
  · obtain ⟨x, ⟨t, -, hxt, -⟩, -⟩ := exists_isLast_of_pointAt_eq hz
    obtain ⟨n, s, hs, h⟩ := exists_iterate_param H e (2 * π * t)
    exact ⟨n, fun hp => H.not_isDouble_of_isPlain hp hs
      (h ▸ isDoublePoint_iff.1 ((isDoublePoint_iff_strand _).2 ⟨x, hxt⟩))⟩

/-- **Left colourings** of the record colour the resolutions by sides. -/
theorem IsNaming.isColouring {D : GlFoam.DrawnDiagram} {E : Canon.LinkDiagram}
    {σ : Fin D.numCrossings ≃ Fin E.numCrossings}
    {m : Fin D.numEdges → MarkedPoint E.toUnorientedDiagram} (N : IsNaming D E σ m)
    (hu : D.IsUncoloured) {k : MarkedPoint E.toUnorientedDiagram → Bool}
    (hk : E.IsLeftColouring k) (r : D.State) :
    (D.resolution r).IsColouring fun e => sideColour r (fun e => k (m e)) (D.pieceAt r e) := by
  classical
  have aux : ∀ (p : Bool) (f : Fin 4 → Bool), (∀ s, f (s + 1) =
      !((f s ^^ ![false, p, true, !p] s) ^^ ![false, p, true, !p] (s + 1))) →
      ∀ j, f (if p = true then j - 1 else j) =
        (![false, true, true, false] j ^^ f (if p = true then 0 - 1 else 0)) := by
    decide
  have key : ∀ c j, k (m (cornerEdge D c j)) =
      (![false, true, true, false] j ^^ k (m (cornerEdge D c 0))) := by
    intro c j
    rw [hk.eq_of_samePlace (N.samePlace_cornerEdge c j),
      hk.eq_of_samePlace (N.samePlace_cornerEdge c 0)]
    have h := aux (E.isPositive (σ c)) (fun s => k (.inl (σ c, s))) (fun s => hk.turn (σ c, s)) j
    by_cases hp : D.IsPositive c <;> simpa [cornerSlot, hp, N.positive c] using h
  exact isColouring_sideColour hu (fun e he => congrArg k (N.plain e he))
    (fun c => (key c 1).trans (Bool.true_xor _)) (fun c => (key c 2).trans (Bool.true_xor _))
    fun c => (key c 3).trans (Bool.false_xor _)

/-- Every marked point names a place over a plain segment. -/
theorem exists_isPlain_samePlace (q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram) :
    ∃ e, X.diagram.IsPlain e ∧ (mirrorDrawn X).diagram.SamePlace (startMark H e) q := by
  classical
  obtain ⟨σ, N, -⟩ := exists_isNaming H
  obtain ⟨e, he⟩ : ∃ e, (mirrorDrawn X).diagram.SamePlace (startMark H e) q := by
    rcases q with ⟨c', s⟩ | k
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      refine ⟨_, (N.samePlace_cornerEdge c (if X.diagram.IsPositive c then s else s + 1)).trans
        (.inl ?_)⟩
      by_cases hp : X.diagram.IsPositive c <;> simp [cornerSlot, hp]
    · obtain ⟨e, he⟩ := N.free k
      exact ⟨e, .inl he⟩
  by_cases hp : X.diagram.IsPlain e
  · exact ⟨e, hp, he⟩
  · obtain ⟨f, rfl⟩ := X.diagram.succEdge.surjective e
    have hf := (X.apart f _ (X.diagram.tail_succEdge f)).resolve_right hp
    exact ⟨f, hf, N.plain f hf ▸ he⟩

/-- Every marked point lies over a plain segment. -/
theorem exists_isOver (q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram) :
    ∃ e, X.diagram.IsPlain e ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨e, he, hq⟩ := exists_isPlain_samePlace H q
  exact ⟨e, he, fun s hs => (isOver_startMark H he hs).of_samePlace hq⟩

/-- **The dictionary of arcs** of a drawn link. -/
theorem exists_arcDictionary (X : DrawnLink) : Nonempty (ArcDictionary X) := by
  classical
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨σ, N, hσ⟩ := exists_isNaming H
  have hB : ∀ r c, σ c ∈ mirrorState σ r ↔ ((r c : ℕ) = 0 ↔ X.diagram.IsPositive c) :=
    fun r c => (Finset.mem_filter_univ _).trans (by rw [σ.symm_apply_apply])
  exact ⟨{
    cross := σ
    isAt_iff := fun c x => by
      refine ⟨?_, fun h => h ▸ hσ c⟩
      rintro ⟨p, hp, hx⟩
      obtain ⟨q, hq, hc⟩ := hσ c
      exact crossingPoint_injective (mirrorDrawn X).drawing
        (hx.trans ((congrArg X.chart (Placement.crossPoint_unique hp hq)).trans hc.symm))
    isPositive_cross := N.positive
    mark := startMark H
    signedDot_mark := fun e he s hs q hq => signedDot_eq_of_samePlace ℤ
      (hq.samePlace (isOver_startMark H he (Ioo_subset_Icc_self hs)))
    exists_mark := fun q => by
      obtain ⟨e, he, hq⟩ := exists_isPlain_samePlace H q
      exact ⟨e, he, markedCircle_eq_of_samePlace hq⟩
    circle := fun r e => IsNaming.pieceCircle σ (startMark H) (mirrorState σ r)
      (X.diagram.pieceAt r e.1)
    isCircleMap := fun r => N.isCircleMap X.uncoloured (hB r)
    circle_of_plain := fun r e e₀ h => by rw [h]; rfl
    circle_of_corner := fun r e c k h => by
      have hk : ∀ k, nodeCorner (ladderSource (cornerPiece k)) = k := by decide
      rw [h, IsNaming.pieceCircle, Sum.elim_inr, hk]
    colour := fun r e => sideColour r
      (fun e => windingColour (mirrorDrawn X) (startMark H e)) (X.diagram.pieceAt r e)
    isColouring := N.isColouring X.uncoloured (isLeftColouring_windingColour _)
    pigmentSign_colour := fun r e e₀ h => by
      have he := X.diagram.isPlain_of_present r (h ▸ X.diagram.pieceThickness_pieceAt r e)
      simp only [pigmentSign, h, sideColour, Sum.elim_inl, he, if_true]
      cases windingColour (mirrorDrawn X) (startMark H e₀) <;> rfl }⟩

end KhRTwo

end
