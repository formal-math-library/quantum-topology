/-
The colours of the regions of a composite diagram, read at its places.
-/
import Canon.Bridge.Proofs.BarNatan.CompositePlaces
import Canon.Bridge.Proofs.BarNatan.RecordColour

/-!
# Colours of a composite diagram

The checkerboard colouring of a composite changes across every arc of the arc diagram and of the
pieces.  It is therefore fixed on the regions of the arc diagram, whatever lies in the holes, and
then on the regions of each piece.

## Main results

* `BarNatan.OrientedPlanarArcCode.leftColour_placePoint`: the colour on the left at a place;
* `BarNatan.OrientedPlanarArcCode.regionColour_inl_eq`: the arc diagram alone fixes the colours
  of its regions;
* `BarNatan.OrientedPlanarArcCode.regionColour_piece_eq`: and with each piece, the colours of
  the regions of that piece.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

theorem loopKind_seamNumber (γ : D.SeamLoop T) :
    D.loopKind T ν (D.seamNumber T J ν hJ γ) = Sum.inr γ := by
  refine (congrArg (Sum.map _ _) (finSumFinEquiv_symm_apply_natAdd _)).trans ?_
  exact congrArg Sum.inr (ν.apply_symm_apply γ)

theorem loopKind_arcLoopNumber (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.loopKind T ν (D.arcLoopNumber T J ν hJ l) = Sum.inl (Sum.inl l) := by
  refine (congrArg (Sum.map _ _) (finSumFinEquiv_symm_apply_castAdd _)).trans ?_
  exact congrArg Sum.inl (congrArg (Sum.map _ _) (finSumFinEquiv_symm_apply_castAdd _))

theorem loopKind_pieceLoopNumber (i : Fin d) (l : Fin (T i).arcs.loops) :
    D.loopKind T ν (D.pieceLoopNumber T J ν hJ i l) = Sum.inl (Sum.inr ⟨i, l⟩) := by
  refine (congrArg (Sum.map _ _) (finSumFinEquiv_symm_apply_castAdd _)).trans ?_
  refine congrArg Sum.inl ((congrArg (Sum.map _ _) (finSumFinEquiv_symm_apply_natAdd _)).trans ?_)
  exact congrArg Sum.inr (finSigmaFinEquiv.symm_apply_apply _)

/-- The regions of the composite at the two ends of an arc of `D` or of a piece. -/
theorem exists_arcSides_eq (z : Place T) :
    ∃ a b : Fin m, D.arcSides T J z = (a, b) ∧
      (D.composite T J ν hJ).leftColour (D.placePoint T J ν hJ z) =
        (D.composite T J ν hJ).regionColour b ∧
      (D.composite T J ν hJ).regionColour a = !(D.composite T J ν hJ).regionColour b := by
  set X := D.composite T J ν hJ
  have hcong : ∀ {w w'}, (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (T i).arcs) substSeam_involutive).r w w' → D.arcSides T J w = D.arcSides T J w' :=
    arcSides_eq_of_curveSetoid hJ
  unfold placePoint
  rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z with (q | x) | γ
  · exact q.elim0
  · rw [hcong (curveSetoid_of_substEndOf_eq_inl _ _ hs)]
    obtain ⟨⟨i, c⟩, p⟩ := x
    rcases hy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨⟨j, e⟩, q⟩
    · exact q.elim0
    have hxy : D.arcSides T J (substIncl (Sum.inr ⟨⟨i, c⟩, p⟩)) =
        D.arcSides T J (substIncl (Sum.inr ⟨⟨j, e⟩, q⟩)) := by
      rw [← hy, substIncl_subst_pair]
      exact hcong ((curveSetoid _ _).symm ((curveSetoid _ _).trans
        (curveSetoid_iterate_throughStep (substArc_involutive _ _) substSeam_involutive _ _)
        (curveSetoid_arc (substArc_involutive _ _) substSeam_involutive _)))
    let x' : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 := Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩
    let y' : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 := Sum.inr ⟨finSigmaFinEquiv ⟨j, e⟩, q⟩
    have hpair : X.arcs.pair x' = y' := by
      have he := congrArg (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (reindexEndSymm_reindexEnd (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) (k := 0)
          finSigmaFinEquiv (Sum.inr ⟨⟨i, c⟩, p⟩))
      exact congrArg (reindexEnd finSigmaFinEquiv) (he.trans hy)
    have hr : ∀ (k : Fin d) (u : Fin (T k).numCrossings) (o : Fin 4),
        X.region (Sum.inr ⟨finSigmaFinEquiv ⟨k, u⟩, o⟩) =
          J (Sum.inr ⟨k, (T k).region (Sum.inr ⟨u, o⟩)⟩) := fun k u o => by
      show (fun w : Σ k, Fin (T k).numCrossings => J (Sum.inr ⟨w.1,
        (T w.1).region (Sum.inr ⟨w.2, o⟩)⟩)) (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, u⟩)) = _
      rw [Equiv.symm_apply_apply]
    have hst : ∀ (k : Fin d) (u : Fin (T k).numCrossings) (o : Fin 4),
        X.start (Sum.inr ⟨finSigmaFinEquiv ⟨k, u⟩, o⟩) = (T k).start (Sum.inr ⟨u, o⟩) :=
      fun k u o => by
      show (fun w : Σ k, Fin (T k).numCrossings => (T w.1).start (Sum.inr ⟨w.2, o⟩))
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k, u⟩)) = _
      rw [Equiv.symm_apply_apply]
    have hflip : (T j).start (Sum.inr ⟨e, q⟩) = !(T i).start (Sum.inr ⟨c, p⟩) := by
      rw [← hst, ← hst]
      exact (congrArg X.start hpair).symm.trans (X.start_pair x')
    have hcol := (congrArg (fun w => X.regionColour (X.region w)) hpair).symm.trans
      (X.regionColour_pair x')
    have hleft : X.leftColour (Sum.inl (X.dartSlot (finSigmaFinEquiv ⟨i, c⟩) p)) =
        X.pointLeftColour x' := by
      rw [OrientedTangleDiagram.leftColour_inl]
      erw [X.slotDart_dartSlot]
    simp only [Sum.elim_inl, Sum.elim_inr]
    erw [hleft]
    simp only [OrientedTangleDiagram.pointLeftColour, x', y', hr, hst] at hcol ⊢
    rcases hp : (T i).start (Sum.inr ⟨c, p⟩) with _ | _
    · refine ⟨J (Sum.inr ⟨j, (T j).region (Sum.inr ⟨e, q⟩)⟩),
        J (Sum.inr ⟨i, (T i).region (Sum.inr ⟨c, p⟩)⟩), ?_, Bool.xor_false _, hcol⟩
      refine Prod.ext ?_ ?_
      · rw [hxy]
        unfold arcSides
        simp only [substIncl, Sum.elim_inr, Sigma.uncurry, hflip, hp]
        rfl
      · unfold arcSides
        simp only [substIncl, Sum.elim_inr, Sigma.uncurry, hp]
        rfl
    · refine ⟨J (Sum.inr ⟨i, (T i).region (Sum.inr ⟨c, p⟩)⟩),
        J (Sum.inr ⟨j, (T j).region (Sum.inr ⟨e, q⟩)⟩), ?_, (Bool.xor_true _).trans hcol.symm,
        (by simpa using (congrArg (fun b => !b) hcol).symm)⟩
      refine Prod.ext ?_ ?_
      · unfold arcSides
        simp only [substIncl, Sum.elim_inr, Sigma.uncurry, hp]
        rfl
      · rw [hxy]
        unfold arcSides
        simp only [substIncl, Sum.elim_inr, Sigma.uncurry, hflip, hp]
        rfl
  · have hγ : seamCrossing hJ γ = D.arcSides T J z := by
      unfold seamCrossing
      rw [← (substEndOf_eq_inr_iff _ _).1 hs]
      rfl
    have hsides : compositeSides hJ ν (D.seamNumber T J ν hJ γ) =
        s((D.arcSides T J z).1, (D.arcSides T J z).2) := by
      unfold compositeSides
      rw [D.loopKind_seamNumber T J ν hJ γ, Sum.elim_inr, hγ]
    refine ⟨(D.arcSides T J z).1, (D.arcSides T J z).2, rfl, ?_, ?_⟩
    · show X.regionColour (compositeLeft hJ ν (D.seamNumber T J ν hJ γ)) = _
      refine congrArg X.regionColour ?_
      unfold compositeLeft
      rw [D.loopKind_seamNumber T J ν hJ γ, Sum.elim_inr]
      exact congrArg Prod.snd hγ
    · have h := X.not_isDiag_regionColour_sides (D.seamNumber T J ν hJ γ)
      erw [show X.sides (D.seamNumber T J ν hJ γ) = _ from hsides, Sym2.map_mk,
        Sym2.mk_isDiag_iff] at h
      revert h
      cases X.regionColour (D.arcSides T J z).1 <;> cases X.regionColour (D.arcSides T J z).2 <;>
        simp

/-- The colour on the left at a place is that of the region on the left of its arc. -/
theorem leftColour_placePoint (z : Place T) :
    (D.composite T J ν hJ).leftColour (D.placePoint T J ν hJ z) =
      (D.composite T J ν hJ).regionColour (D.arcSides T J z).2 := by
  obtain ⟨a, b, hab, h, -⟩ := D.exists_arcSides_eq T J ν hJ z
  rw [hab]
  exact h

/-- The two sides of an arc of `D` or of a piece have different colours. -/
theorem regionColour_substArc (z : Place T) :
    (D.composite T J ν hJ).regionColour (J (Sum.map D.toPlanarArcCode.region
        (Sigma.map id fun i => (T i).region)
        (substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z))) =
      !(D.composite T J ν hJ).regionColour (J (Sum.map D.toPlanarArcCode.region
        (Sigma.map id fun i => (T i).region) z)) := by
  obtain ⟨a, b, hab, -, h⟩ := D.exists_arcSides_eq T J ν hJ z
  unfold arcSides at hab
  split at hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab <;> simp [h]

theorem regionColour_flip_inl (x : ArcEnd (Fin d) (fun i => (ss i).length) 0) :
    (D.composite T J ν hJ).regionColour
        (J (Sum.inl (D.toPlanarArcCode.region (D.toPlanarArcCode.toArcDiagram.pair x)))) =
      !(D.composite T J ν hJ).regionColour (J (Sum.inl (D.toPlanarArcCode.region x))) :=
  D.regionColour_substArc T J ν hJ (Sum.inl x)

theorem regionColour_flip_piece (i : Fin d)
    (x : ArcEnd (Fin (T i).numCrossings) (fun _ => 4) (ss i).length) :
    (D.composite T J ν hJ).regionColour (J (Sum.inr ⟨i, (T i).region ((T i).arcs.pair x)⟩)) =
      !(D.composite T J ν hJ).regionColour (J (Sum.inr ⟨i, (T i).region x⟩)) :=
  D.regionColour_substArc T J ν hJ (Sum.inr ⟨i, x⟩)

/-- The regions of `D` have one colouring, whatever lies in its holes. -/
theorem regionColour_inl_eq (T' : ∀ i, OrientedTangleDiagram (ss i)) {m' : ℕ}
    (J' : D.PieceRegion T' → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J')
    (r : Fin D.toPlanarArcCode.regions) :
    (D.composite T' J' ν' hJ').regionColour (J' (Sum.inl r)) =
      (D.composite T J ν hJ).regionColour (J (Sum.inl r)) := by
  have h := D.toPlanarArcCode.isRegions.2.2.2.1
    (fun r => (D.composite T' J' ν' hJ').regionColour (J' (Sum.inl r)) ^^
      (D.composite T J ν hJ).regionColour (J (Sum.inl r)))
    (fun x => by simp only [regionColour_flip_inl, Bool.not_bne_not]) (fun l => by
      have h1 := (D.composite T' J' ν' hJ').not_isDiag_regionColour_sides
        (D.arcLoopNumber T' J' ν' hJ' l)
      have h2 := (D.composite T J ν hJ).not_isDiag_regionColour_sides
        (D.arcLoopNumber T J ν hJ l)
      have e1 : (D.composite T' J' ν' hJ').sides (D.arcLoopNumber T' J' ν' hJ' l) =
          (D.toPlanarArcCode.sides l).map fun a => J' (Sum.inl a) := by
        show compositeSides hJ' ν' _ = _
        unfold compositeSides
        rw [D.loopKind_arcLoopNumber T' J' ν' hJ' l]
        rfl
      have e2 : (D.composite T J ν hJ).sides (D.arcLoopNumber T J ν hJ l) =
          (D.toPlanarArcCode.sides l).map fun a => J (Sum.inl a) := by
        show compositeSides hJ ν _ = _
        unfold compositeSides
        rw [D.loopKind_arcLoopNumber T J ν hJ l]
        rfl
      erw [e1] at h1
      erw [e2] at h2
      revert h1 h2
      induction D.toPlanarArcCode.sides l using Sym2.ind with
      | _ a b =>
        intro h1 h2
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        replace h1 := fun e => h1 (Sym2.mk_isDiag_iff.2 e)
        replace h2 := fun e => h2 (Sym2.mk_isDiag_iff.2 e)
        revert h1 h2
        generalize (D.composite T' J' ν' hJ').regionColour (J' (Sum.inl a)) = u,
          (D.composite T' J' ν' hJ').regionColour (J' (Sum.inl b)) = u',
          (D.composite T J ν hJ).regionColour (J (Sum.inl a)) = v,
          (D.composite T J ν hJ).regionColour (J (Sum.inl b)) = v'
        exact (by decide : ∀ u u' v v' : Bool, u ≠ u' → v ≠ v' → (u ^^ v) = (u' ^^ v')) u u' v v')
    r (D.toPlanarArcCode.base none)
  have b1 : (D.composite T' J' ν' hJ').regionColour
      (J' (Sum.inl (D.toPlanarArcCode.base none))) = false :=
    (D.composite T' J' ν' hJ').regionColour_base
  have b2 : (D.composite T J ν hJ).regionColour (J (Sum.inl (D.toPlanarArcCode.base none))) =
      false := (D.composite T J ν hJ).regionColour_base
  rw [b1, b2] at h
  simpa using h

section Active

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The regions of a piece outside the hole `0` have one colouring, whatever lies in that hole. -/
theorem regionColour_piece_eq (j : Fin d) (r : Fin (T j).regions) :
    (D.composite (withActive L' T) J' ν' hJ').regionColour (J' (Sum.inr ⟨j.succ, r⟩)) =
      (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨j.succ, r⟩)) := by
  have h := (T j).isRegions.2.2.2.1
    (fun r => (D.composite (withActive L' T) J' ν' hJ').regionColour (J' (Sum.inr ⟨j.succ, r⟩)) ^^
      (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨j.succ, r⟩)))
    (fun x => by
      have h1 := D.regionColour_flip_piece (withActive L' T) J' ν' hJ' j.succ x
      have h2 := D.regionColour_flip_piece (withActive L T) J ν hJ j.succ x
      exact (congrArg₂ xor h1 h2).trans (Bool.not_bne_not _ _)) (fun l => by
      have h1 := (D.composite (withActive L' T) J' ν' hJ').not_isDiag_regionColour_sides
        (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l)
      have h2 := (D.composite (withActive L T) J ν hJ).not_isDiag_regionColour_sides
        (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l)
      have e1 : (D.composite (withActive L' T) J' ν' hJ').sides
          (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l) =
          ((T j).sides l).map fun a => J' (Sum.inr ⟨j.succ, a⟩) := by
        show compositeSides hJ' ν' _ = _
        unfold compositeSides
        rw [D.loopKind_pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l]
        rfl
      have e2 : (D.composite (withActive L T) J ν hJ).sides
          (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l) =
          ((T j).sides l).map fun a => J (Sum.inr ⟨j.succ, a⟩) := by
        show compositeSides hJ ν _ = _
        unfold compositeSides
        rw [D.loopKind_pieceLoopNumber (withActive L T) J ν hJ j.succ l]
        rfl
      erw [e1] at h1
      erw [e2] at h2
      revert h1 h2
      induction (T j).sides l using Sym2.ind with
      | _ a b =>
        intro h1 h2
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        replace h1 := fun e => h1 (Sym2.mk_isDiag_iff.2 e)
        replace h2 := fun e => h2 (Sym2.mk_isDiag_iff.2 e)
        revert h1 h2
        generalize (D.composite (withActive L' T) J' ν' hJ').regionColour
            (J' (Sum.inr ⟨j.succ, a⟩)) = u,
          (D.composite (withActive L' T) J' ν' hJ').regionColour
            (J' (Sum.inr ⟨j.succ, b⟩)) = u',
          (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨j.succ, a⟩)) = v,
          (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨j.succ, b⟩)) = v'
        exact (by decide : ∀ u u' v v' : Bool, u ≠ u' → v ≠ v' → (u ^^ v) = (u' ^^ v')) u u' v v')
    r ((T j).base none)
  have hb := D.regionColour_inl_eq (withActive L T) J ν hJ (withActive L' T) J' ν' hJ'
    (D.toPlanarArcCode.base (some j.succ))
  rw [hJ.2.2.1 j.succ, hJ'.2.2.1 j.succ] at hb
  rw [show (withActive L T j.succ).base none = (T j).base none from rfl,
    show (withActive L' T j.succ).base none = (T j).base none from rfl] at hb
  exact (by decide : ∀ u v w w' : Bool, (u ^^ v) = (w ^^ w') → w = w' → u = v) _ _ _ _ h hb

/-- The colour on the left at a place of the arc diagram does not depend on the holes. -/
theorem leftColour_placePoint_inl_eq
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z)) =
      (D.composite (withActive L T) J ν hJ).leftColour
        (D.placePoint (withActive L T) J ν hJ (Sum.inl z)) := by
  rw [leftColour_placePoint, leftColour_placePoint]
  have h := fun r => D.regionColour_inl_eq (withActive L T) J ν hJ (withActive L' T) J' ν' hJ' r
  have key : ∀ (M : OrientedTangleDiagram s₀) {n : ℕ} (K : D.PieceRegion (withActive M T) → Fin n),
      (D.arcSides (withActive M T) K (Sum.inl z)).2 =
        K (Sum.inl (D.toPlanarArcCode.region (if isStart (withActiveString s₀ ss) [] z = true
          then D.toPlanarArcCode.toArcDiagram.pair z else z))) := by
    intro M n K
    unfold arcSides
    cases hz : isStart (withActiveString s₀ ss) [] z <;> simp [hz, substArc]
  rw [key, key]
  exact h _

/-- The colour on the left at a dart outside the hole `0` does not depend on that hole. -/
theorem leftColour_dart_eq (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p)) =
      (D.composite (withActive L T) J ν hJ).leftColour
        (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p)) := by
  have key : ∀ (M : OrientedTangleDiagram s₀) {n : ℕ}
      (K : D.PieceRegion (withActive M T) → Fin n) (μ : _) (hK : D.IsRegionGluing
          (withActive M T) K),
      (D.composite (withActive M T) K μ hK).leftColour
          (Sum.inl ((D.composite (withActive M T) K μ hK).dartSlot
            (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive M T i).numCrossings)) p)) =
        ((D.composite (withActive M T) K μ hK).regionColour
            (K (Sum.inr ⟨j.succ, (T j).region (Sum.inr ⟨c, p⟩)⟩)) ^^
          (T j).start (Sum.inr ⟨c, p⟩)) := by
    intro M n K μ hK
    rw [OrientedTangleDiagram.leftColour_inl]
    erw [OrientedTangleDiagram.slotDart_dartSlot]
    show ((D.composite (withActive M T) K μ hK).regionColour
      ((fun w : Σ k, Fin (withActive M T k).numCrossings => K (Sum.inr ⟨w.1,
        (withActive M T w.1).region (Sum.inr ⟨w.2, p⟩)⟩))
        (finSigmaFinEquiv.symm (finSigmaFinEquiv
          (⟨j.succ, c⟩ : Σ i, Fin (withActive M T i).numCrossings)))) ^^
      (fun w : Σ k, Fin (withActive M T k).numCrossings =>
        (withActive M T w.1).start (Sum.inr ⟨w.2, p⟩))
        (finSigmaFinEquiv.symm (finSigmaFinEquiv
          (⟨j.succ, c⟩ : Σ i, Fin (withActive M T i).numCrossings)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [key, key, D.regionColour_piece_eq T J ν hJ J' ν' hJ' j]

theorem leftColour_arcLoopNumber_eq (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l)) =
      (D.composite (withActive L T) J ν hJ).leftColour
        (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l)) := by
  rw [OrientedTangleDiagram.leftColour_inr, OrientedTangleDiagram.leftColour_inr]
  show OrientedTangleDiagram.regionColour _ (compositeLeft hJ' ν' _) =
    OrientedTangleDiagram.regionColour _ (compositeLeft hJ ν _)
  unfold compositeLeft
  rw [D.loopKind_arcLoopNumber, D.loopKind_arcLoopNumber]
  exact D.regionColour_inl_eq (withActive L T) J ν hJ (withActive L' T) J' ν' hJ' _

theorem leftColour_pieceLoopNumber_eq (j : Fin d) (l : Fin (T j).arcs.loops) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l)) =
      (D.composite (withActive L T) J ν hJ).leftColour
        (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l)) := by
  rw [OrientedTangleDiagram.leftColour_inr, OrientedTangleDiagram.leftColour_inr]
  show OrientedTangleDiagram.regionColour _ (compositeLeft hJ' ν' _) =
    OrientedTangleDiagram.regionColour _ (compositeLeft hJ ν _)
  unfold compositeLeft
  erw [D.loopKind_pieceLoopNumber, D.loopKind_pieceLoopNumber]
  exact D.regionColour_piece_eq T J ν hJ J' ν' hJ' j _

end Active

end BarNatan.OrientedPlanarArcCode
