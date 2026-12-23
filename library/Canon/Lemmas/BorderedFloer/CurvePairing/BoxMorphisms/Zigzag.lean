/-
Zigzags in the subdivision are the arcs.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Crossings
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Parts

/-!
# Zigzags

From a crossing, chords and inverse arrows alternate along one arc up to its other crossing, and
the product of their coefficients is the matrix of the arc.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.edgeMatrix_zigzag_short`: arcs between neighbouring sides.
* `BorderedFloer.CurvePairing.ArcSystem.edgeMatrix_zigzag_long`: the longer arcs.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The other end of the crossing at a side of the same parity. -/
theorem endpoint_symm_endWith_idem {i : B.Pos} {k : Fin 4} (h : B.idem i = sideIdem k) :
    B.endSideAt (B.endpoint.symm (B.endWith i k)) = k ∧
      (B.endpoint (B.endpoint.symm (B.endWith i k))).1 = i :=
  ⟨by rw [endSideAt, Equiv.apply_symm_apply, B.side_endWith h], by
    rw [Equiv.apply_symm_apply]; rfl⟩

/-- The middle end of the crossing at an end of an arc on a middle side is that end. -/
theorem middleEnd_endpoint {e : B.Arc × Bool} (he : B.endSideAt e = 1 ∨ B.endSideAt e = 2) :
    B.middleEnd (B.endpoint e).1 = e := by
  have hk : B.middleSide (B.endpoint e).1 = B.endSideAt e := by
    rw [middleSide, ← B.sideIdem_side _ (B.endpoint e).2, Prod.mk.eta]
    show (if sideIdem (B.endSideAt e) = 0 then (2 : Fin 4) else 1) = _
    rcases he with h | h <;> rw [h] <;> decide
  rw [middleEnd, hk]
  exact B.hop_self rfl

/-- A place at the bottom of an arc from the lowest side. -/
theorem isPoint_of_lower_zero {p : B.Arc} (h : B.endSideAt (p, false) = 0) : B.IsPoint p 3 := by
  have := B.endSideAt_lt p
  simp only [IsPoint, h] at this ⊢
  revert this
  generalize B.endSideAt (p, true) = b
  revert b; decide

/-- A place at the top of an arc to the highest side. -/
theorem isPoint_zero_of_upper {p : B.Arc} (h : B.endSideAt (p, true) = 3) : B.IsPoint p 0 := by
  have := B.endSideAt_lt p
  simp only [IsPoint, h] at this ⊢
  revert this
  generalize B.endSideAt (p, false) = a
  revert a; decide

/-- The chord of the bottom segment from a crossing. -/
theorem toPlace_pointStep₃ (i : B.Pos) :
    (B.toPlace i).comp B.pointStep₃ = if B.idem i = 0 then
      B.pointEdge (B.endpoint.symm (B.endWith i 0)).1 3
        (B.lastLink (B.endpoint.symm (B.endWith i 0)).1 1) else none := by
  obtain ⟨x, hx, hox⟩ := B.toPlace_ofPlace i
  rw [hx, Edge.comp_some, Edge.scale_one]
  have hs := B.endSideAt_middleEnd i
  by_cases hi : B.idem i = 0
  · rw [if_pos hi]
    rw [middleSide, if_pos hi] at hs
    rcases hm : B.middleEnd i with ⟨p, y⟩
    rw [hm] at hs
    have hp : B.endpoint.symm (B.endWith i 0) = B.hop 0 (p, y) := by
      rw [← hm, hop, middleEnd, Equiv.apply_symm_apply]; rfl
    rw [toPlace, hm] at hx
    obtain ⟨hxy, -⟩ := B.pointEdge_eq_some hx
    have hx2 : B.crossingEnd x = some (p, y) := by
      cases y
      · have hw : B.endWeight (p, false) = 0 := by simp only [endWeight, hs]; decide
        simp [crossingEnd, hxy, hw, hs]
      · have hw : B.endWeight (p, true) = 2 := by simp only [endWeight, hs]; decide
        simp [crossingEnd, hxy, hw, hs]
    simp [pointStep₃, hx2, hp]
  · rw [if_neg hi]
    rcases hz : B.pointStep₃ x with - | ⟨z, M⟩
    · rfl
    exfalso
    obtain ⟨-, hsrc⟩ := B.pointStep₃_eq_some hz
    rw [middleSide, if_neg hi] at hs
    rw [toPlace] at hx
    rcases hm : B.middleEnd i with ⟨p, y⟩
    rw [hm] at hs hx
    obtain ⟨hxy, -⟩ := B.pointEdge_eq_some hx
    cases y
    · have hw : B.endWeight (p, false) = 1 := by simp only [endWeight, hs]; decide
      simp [hxy, hw] at hsrc
    · have hw : B.endWeight (p, true) = 3 := by simp only [endWeight, hs]; decide
      simp [hxy, hw] at hsrc

/-- The chord of the middle segment from a crossing. -/
theorem toPlace_pointStep₂ (i : B.Pos) :
    (B.toPlace i).comp B.pointStep₂ =
      if B.idem i = 1 ∧ (B.endpoint.symm (B.endWith i 1)).2 = false then
        B.pointEdge (B.endpoint.symm (B.endWith i 1)).1 2
          (B.lastLink (B.endpoint.symm (B.endWith i 1)).1 2) else none := by
  obtain ⟨x, hx, hox⟩ := B.toPlace_ofPlace i
  rw [hx, Edge.comp_some, Edge.scale_one]
  have hs := B.endSideAt_middleEnd i
  rcases hm : B.middleEnd i with ⟨p, y⟩
  rw [toPlace, hm] at hx
  obtain ⟨hxy, -⟩ := B.pointEdge_eq_some hx
  rw [hm] at hs
  by_cases hi : B.idem i = 0
  · rw [middleSide, if_pos hi] at hs
    rw [if_neg (by rw [hi]; simp), pointStep₂, if_neg]
    cases y
    · simp only [hxy, show B.endWeight (p, false) = 0 by simp only [endWeight, hs]; decide]; decide
    · simp only [hxy, show B.endWeight (p, true) = 2 by simp only [endWeight, hs]; decide]; decide
  · have h1 : B.idem i = 1 := by revert hi; generalize B.idem i = z; revert z; decide
    have hmid : B.endpoint.symm (B.endWith i 1) = (p, y) := by
      rw [← hm, middleEnd, middleSide, if_neg hi]
    rw [middleSide, if_neg hi] at hs
    cases y
    · have hw : B.endWeight (p, false) = 1 := by simp only [endWeight, hs]; decide
      simp [pointStep₂, hxy, hw, h1, hmid]
    · have hw : B.endWeight (p, true) = 3 := by simp only [endWeight, hs]; decide
      simp [pointStep₂, hxy, hw, h1, hmid]

/-- The chord of the top segment from a crossing ends at a crossing. -/
theorem toPlace_pointStep₁ (i : B.Pos) :
    ((B.toPlace i).comp B.pointStep₁).comp B.ofPlace =
      if B.idem i = 0 ∧ (B.endpoint.symm (B.endWith i 2)).2 = false then
        some ((B.endpoint ((B.endpoint.symm (B.endWith i 2)).1, true)).1,
          (B.link (B.endpoint.symm (B.endWith i 2)).1).1) else none := by
  obtain ⟨x, hx, hox⟩ := B.toPlace_ofPlace i
  rw [hx, Edge.comp_some, Edge.scale_one]
  have hs := B.endSideAt_middleEnd i
  rcases hm : B.middleEnd i with ⟨p, y⟩
  rw [toPlace, hm] at hx
  obtain ⟨hxy, -⟩ := B.pointEdge_eq_some hx
  rw [hm] at hs
  by_cases hi : B.idem i = 0
  · have hmid : B.endpoint.symm (B.endWith i 2) = (p, y) := by
      rw [← hm, middleEnd, middleSide, if_pos hi]
    rw [middleSide, if_pos hi] at hs
    cases y
    · have hw : B.endWeight (p, false) = 0 := by simp only [endWeight, hs]; decide
      have hb : B.endSideAt (p, true) = 3 := by
        have := B.endSideAt_lt p
        rw [hs] at this
        revert this; generalize B.endSideAt (p, true) = b; revert b; decide
      have hh : B.endSideAt (B.hop 1 (p, true)) = 1 := B.endSideAt_hop (by rw [hb]; decide)
      obtain ⟨z, hz, hz'⟩ := B.toPlace_ofPlace (B.endpoint (p, true)).1
      have hz2 : B.pointEdge (B.hop 1 (p, true)).1 (B.endWeight (B.hop 1 (p, true))) 1 =
          some (z, 1) := by
        rw [← hz, toPlace]
        have : B.middleEnd (B.endpoint (p, true)).1 = B.hop 1 (p, true) := by
          rw [middleEnd, hop, middleSide, if_neg]
          rw [← B.sideIdem_side _ (B.endpoint (p, true)).2]
          show sideIdem (B.endSideAt (p, true)) ≠ 0
          rw [hb]; decide
        rw [this]
      have hz3 : B.pointEdge (B.hop 1 (p, true)).1 (B.endWeight (B.hop 1 (p, true))) (B.link p).1 =
          some (z, (B.link p).1) := by
        obtain ⟨hzy, -⟩ := B.pointEdge_eq_some hz2
        have hp := z.2
        rw [hzy] at hp
        rw [B.pointEdge_of_isPoint hp]
        exact congrArg some (Prod.ext (Subtype.ext hzy.symm) rfl)
      simp [pointStep₁, hxy, hw, hz3, hz', hi, hmid, Edge.scale]
    · have hw : B.endWeight (p, true) = 2 := by simp only [endWeight, hs]; decide
      simp [pointStep₁, hxy, hw, hi, hmid]
  · rw [middleSide, if_neg hi] at hs
    rw [if_neg (fun h => hi h.1), pointStep₁, if_neg]
    · rfl
    cases y
    · simp only [hxy, show B.endWeight (p, false) = 1 by simp only [endWeight, hs]; decide]; decide
    · simp only [hxy, show B.endWeight (p, true) = 3 by simp only [endWeight, hs]; decide]; decide

/-- The arcs between neighbouring sides are single chords. -/
theorem edgeMatrix_zigzag_short :
    edgeMatrix B.toPlace * edgeMatrix B.pointStep₃ * edgeMatrix B.ofPlace =
        edgeMatrix (B.partEdge 0 1) ∧
      edgeMatrix B.toPlace * edgeMatrix B.pointStep₂ * edgeMatrix B.ofPlace =
        edgeMatrix (B.partEdge 1 2) ∧
      edgeMatrix B.toPlace * edgeMatrix B.pointStep₁ * edgeMatrix B.ofPlace =
        edgeMatrix (B.partEdge 2 3) := by
  simp only [edgeMatrix_mul]
  refine ⟨congrArg edgeMatrix ?_, congrArg edgeMatrix ?_, congrArg edgeMatrix ?_⟩ <;> funext i
  · rw [toPlace_pointStep₃]
    by_cases hi : B.idem i = 0
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 0) (hi.trans (by decide))
      rw [if_pos hi, partEdge, if_pos (hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 0) with ⟨q, y⟩
      rw [hq] at he hei
      obtain rfl : y = false := B.eq_false_of_endSideAt_eq_zero he
      rw [B.pointEdge_of_isPoint (B.isPoint_of_lower_zero he)]
      by_cases hb : B.endSideAt (q, true) = 1 <;>
        simp [ofPlace, placeEnd, lastLink, hb, Edge.scale]
    · rw [if_neg hi, partEdge, if_neg (by rw [show sideIdem 0 = 0 by decide]; exact hi)]
      rfl
  · rw [toPlace_pointStep₂]
    by_cases hi : B.idem i = 1
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 1) (hi.trans (by decide))
      rw [partEdge, if_pos (hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 1) with ⟨q, y⟩
      rw [hq] at he hei
      cases y
      · rw [if_pos ⟨hi, rfl⟩]
        have h2 : B.IsPoint q 2 := by
          have := B.endSideAt_lt q
          simp only [IsPoint, he] at this ⊢
          revert this
          generalize B.endSideAt (q, true) = b
          revert b; decide
        rw [B.pointEdge_of_isPoint h2]
        by_cases hb : B.endSideAt (q, true) = 2 <;>
          simp [ofPlace, placeEnd, lastLink, hb, Edge.scale]
      · rw [if_neg (fun h => Bool.noConfusion h.2), if_neg (fun h => Bool.noConfusion h.1)]
        rfl
    · rw [if_neg (fun h => hi h.1), partEdge,
        if_neg (by rw [show sideIdem 1 = 1 by decide]; exact hi)]
      rfl
  · rw [toPlace_pointStep₁, partEdge]
    by_cases hi : B.idem i = 0
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 2) (hi.trans (by decide))
      rw [if_pos (show B.idem i = sideIdem 2 from hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 2) with ⟨q, y⟩
      rw [hq] at he hei
      cases y
      · have hb : B.endSideAt (q, true) = 3 := by
          have := B.endSideAt_lt q
          rw [he] at this
          revert this; generalize B.endSideAt (q, true) = b; revert b; decide
        simp [hi, hb]
      · simp
    · rw [if_neg (fun h => hi h.1), if_neg (by rw [show sideIdem 2 = 0 by decide]; exact hi)]

/-- The longer arcs are zigzags. -/
theorem edgeMatrix_zigzag_long :
    edgeMatrix B.toPlace * edgeMatrix B.pointStep₃ * edgeMatrix B.pointLift *
          edgeMatrix B.pointStep₂ * edgeMatrix B.ofPlace = edgeMatrix (B.partEdge 0 2) ∧
      edgeMatrix B.toPlace * edgeMatrix B.pointStep₂ * edgeMatrix B.pointLift *
          edgeMatrix B.pointStep₁ * edgeMatrix B.ofPlace = edgeMatrix (B.partEdge 1 3) ∧
      edgeMatrix B.toPlace * edgeMatrix B.pointStep₃ * edgeMatrix B.pointLift *
            edgeMatrix B.pointStep₂ * edgeMatrix B.pointLift * edgeMatrix B.pointStep₁ *
          edgeMatrix B.ofPlace = edgeMatrix (B.partEdge 0 3) := by
  simp only [edgeMatrix_mul]
  have hup : ∀ q, B.endSideAt (q, true) = 3 → ∀ h : B.IsPoint q 0,
      (B.pointStep₁ ⟨(q, 0), h⟩).comp B.ofPlace =
        some ((B.endpoint (q, true)).1, (B.link q).1) := fun q hb h => by
    have hh : B.endSideAt (B.hop 1 (q, true)) = 1 := B.endSideAt_hop (by rw [hb]; decide)
    obtain ⟨z, hz, hz'⟩ := B.toPlace_ofPlace (B.endpoint (q, true)).1
    rw [toPlace, show B.middleEnd (B.endpoint (q, true)).1 = B.hop 1 (q, true) by
      conv_rhs => rw [← B.middleEnd_endpoint (e := B.hop 1 (q, true)) (Or.inl hh)]
      simp [hop, endWith]] at hz
    obtain ⟨hzy, -⟩ := B.pointEdge_eq_some hz
    have hp := z.2
    rw [hzy] at hp
    have hz3 : B.pointEdge (B.hop 1 (q, true)).1 (B.endWeight (B.hop 1 (q, true))) (B.link q).1 =
        some (z, (B.link q).1) := by
      rw [B.pointEdge_of_isPoint hp]
      exact congrArg some (Prod.ext (Subtype.ext hzy.symm) rfl)
    simp [pointStep₁, hz3, hz', Edge.scale]
  have hlift : ∀ q, B.endSideAt (q, false) = 0 → ∀ h : B.IsPoint q 3,
      B.pointLift ⟨(q, 3), h⟩ = if B.endSideAt (q, true) = 1 then none
        else B.pointEdge q 1 1 := fun q ha h => by
    have hlt := B.endSideAt_lt q
    simp only [pointLift, show (2 : Fin 4) ≤ 3 by decide, show (3 : Fin 4) + 2 = 1 by decide, if_true]
    split_ifs with hb
    · simp [pointEdge, IsPoint, hb, weightSegment]
    · rfl
  have hmid : ∀ q, ∀ h : B.IsPoint q 2, B.pointLift ⟨(q, 2), h⟩ =
      if B.endSideAt (q, true) = 2 then none else B.pointEdge q 0 1 := fun q h => by
    simp only [pointLift, show (2 : Fin 4) ≤ 2 by decide, show (2 : Fin 4) + 2 = 0 by decide, if_true]
    split_ifs with hb
    · simp [pointEdge, IsPoint, hb, weightSegment]
    · rfl
  refine ⟨congrArg edgeMatrix ?_, congrArg edgeMatrix ?_, congrArg edgeMatrix ?_⟩ <;> funext i <;>
    simp only [Edge.comp_assoc]
  · rw [← Edge.comp_assoc, toPlace_pointStep₃, partEdge]
    by_cases hi : B.idem i = 0
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 0) (hi.trans (by decide))
      rw [if_pos hi, if_pos (show B.idem i = sideIdem 0 from hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 0) with ⟨q, y⟩
      rw [hq] at he hei
      obtain rfl : y = false := B.eq_false_of_endSideAt_eq_zero he
      rw [B.pointEdge_of_isPoint (B.isPoint_of_lower_zero he), Edge.comp_some, hlift q he]
      have hlt := B.endSideAt_lt q
      by_cases hb : B.endSideAt (q, true) = 1
      · simp [hb]
      · have h1 : B.IsPoint q 1 := by
          simp only [IsPoint, he] at hlt ⊢
          revert hlt hb; generalize B.endSideAt (q, true) = b; revert b; decide
        have h2 : B.IsPoint q 2 := by
          simp only [IsPoint, he] at hlt ⊢
          revert hlt hb; generalize B.endSideAt (q, true) = b; revert b; decide
        rw [if_neg hb, B.pointEdge_of_isPoint h1, Edge.comp_some]
        by_cases hb2 : B.endSideAt (q, true) = 2 <;>
          simp [pointStep₂, ofPlace, placeEnd, lastLink, hb, hb2, B.pointEdge_of_isPoint h2,
            Edge.scale]
    · rw [if_neg hi, if_neg (by rw [show sideIdem 0 = 0 by decide]; exact hi)]
      rfl
  · rw [← Edge.comp_assoc, toPlace_pointStep₂, partEdge]
    by_cases hi : B.idem i = 1
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 1) (hi.trans (by decide))
      rw [if_pos (show B.idem i = sideIdem 1 from hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 1) with ⟨q, y⟩
      rw [hq] at he hei
      cases y
      · rw [if_pos ⟨hi, rfl⟩]
        have hlt := B.endSideAt_lt q
        have h2 : B.IsPoint q 2 := by
          simp only [IsPoint, he] at hlt ⊢
          revert hlt; generalize B.endSideAt (q, true) = b; revert b; decide
        rw [B.pointEdge_of_isPoint h2, Edge.comp_some, hmid q h2]
        by_cases hb : B.endSideAt (q, true) = 2
        · simp [hb]
        · have hb3 : B.endSideAt (q, true) = 3 := by
            simp only [he] at hlt
            revert hlt hb; generalize B.endSideAt (q, true) = b; revert b; decide
          have h0 : B.IsPoint q 0 := B.isPoint_zero_of_upper hb3
          rw [if_neg hb, B.pointEdge_of_isPoint h0, Edge.comp_some]
          simp [lastLink, hb3, hup q hb3 h0, Edge.scale]
      · rw [if_neg (fun h => Bool.noConfusion h.2), if_neg (fun h => Bool.noConfusion h.1)]
        rfl
    · rw [if_neg (fun h => hi h.1), if_neg (by rw [show sideIdem 1 = 1 by decide]; exact hi)]
      rfl
  · rw [← Edge.comp_assoc, toPlace_pointStep₃, partEdge]
    by_cases hi : B.idem i = 0
    · obtain ⟨he, hei⟩ := B.endpoint_symm_endWith_idem (k := 0) (hi.trans (by decide))
      rw [if_pos hi, if_pos (show B.idem i = sideIdem 0 from hi.trans (by decide))]
      rcases hq : B.endpoint.symm (B.endWith i 0) with ⟨q, y⟩
      rw [hq] at he hei
      obtain rfl : y = false := B.eq_false_of_endSideAt_eq_zero he
      rw [B.pointEdge_of_isPoint (B.isPoint_of_lower_zero he), Edge.comp_some, hlift q he]
      have hlt := B.endSideAt_lt q
      by_cases hb : B.endSideAt (q, true) = 1
      · simp [hb]
      · have h1 : B.IsPoint q 1 := by
          simp only [IsPoint, he] at hlt ⊢
          revert hlt hb; generalize B.endSideAt (q, true) = b; revert b; decide
        have h2 : B.IsPoint q 2 := by
          simp only [IsPoint, he] at hlt ⊢
          revert hlt hb; generalize B.endSideAt (q, true) = b; revert b; decide
        rw [if_neg hb, B.pointEdge_of_isPoint h1, Edge.comp_some]
        simp only [pointStep₂, if_true, B.pointEdge_of_isPoint h2, Edge.comp_some, hmid q h2]
        by_cases hb2 : B.endSideAt (q, true) = 2
        · simp [hb2]
        · have hb3 : B.endSideAt (q, true) = 3 := by
            simp only [he] at hlt
            revert hlt hb hb2; generalize B.endSideAt (q, true) = b; revert b; decide
          have h0 : B.IsPoint q 0 := B.isPoint_zero_of_upper hb3
          rw [if_neg hb2, B.pointEdge_of_isPoint h0, Edge.comp_some]
          simp [lastLink, hb3, hup q hb3 h0, Edge.scale]
    · rw [if_neg hi, if_neg (by rw [show sideIdem 0 = 0 by decide]; exact hi)]
      rfl

end ArcSystem

end BorderedFloer.CurvePairing
