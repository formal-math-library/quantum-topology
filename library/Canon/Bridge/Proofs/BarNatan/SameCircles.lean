/-
The circles of two composites whose pieces have the same arcs in their smoothings.
-/
import Canon.Bridge.Proofs.BarNatan.ActSurface

/-!
# Circles of composites with one smoothing

If the hole `0` of an arc diagram gets pieces whose smoothings have the same arcs and no closed
curves, and the other holes agree, then the circles of the two composites correspond place by
place.

## Main definitions and results

* `BarNatan.ArcDiagram.smoothingLoopMap`: loops of a diagram filled with equal arcs;
* `BarNatan.OrientedPlanarArcCode.circleMap`: the correspondence of circles, with
  `circleMap_bijective` and its values at places and darts.
-/

namespace BarNatan

open ArcDiagram

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks 0)
  {O O' : ∀ i, Smoothing (ks i)}

omit [Fintype ι] [DecidableEq ι] in
theorem curveSetoid_of_pair_eq (hp : ∀ i q, (O i).pair q = (O' i).pair q)
    {z w : SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive).r z w) :
    (curveSetoid (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive).r z w := by
  refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 h
  clear h
  induction h' with
  | rel u v huv =>
    refine .rel _ _ (huv.imp_left fun e => e.trans ?_)
    rcases u with u | ⟨i, q | y⟩
    · rfl
    · exact congrArg (fun p => (Sum.inr ⟨i, Sum.inl p⟩ :
        SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0))) (hp i q)
    · exact y.1.elim0
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The loops of a diagram filled with smoothings, carried to one filled with the same arcs. -/
noncomputable def smoothingLoopMap (hp : ∀ i q, (O i).pair q = (O' i).pair q)
    (f : ∀ i, (O i).Loop → (O' i).Loop) : (D.smoothing O).Loop → (D.smoothing O').Loop :=
  Sum.map id (Sum.map (Sigma.map id f) fun γ =>
    ⟨Quotient.map id (fun _ _ => D.curveSetoid_of_pair_eq hp) γ.1, by
      obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
      rw [← hz, Quotient.map_mk]
      exact (D.curveLoop O' z).2⟩)

variable (hp : ∀ i q, (O i).pair q = (O' i).pair q) (f : ∀ i, (O i).Loop → (O' i).Loop)

theorem smoothingLoopMap_bijective (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (D.smoothingLoopMap hp f) := by
  refine Function.bijective_id.sumMap (Function.Bijective.sumMap
    ((Equiv.sigmaCongrRight fun i => Equiv.ofBijective _ (hf i)).bijective) ⟨fun γ γ' h => ?_,
      fun γ => ?_⟩)
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    obtain ⟨w, hw⟩ := Quotient.exists_rep γ'.1
    have h' := congrArg Subtype.val h
    simp only at h'
    rw [← hz, ← hw, Quotient.map_mk, Quotient.map_mk] at h'
    refine Subtype.ext (hz.symm.trans ((Quotient.sound ?_).trans hw))
    exact D.curveSetoid_of_pair_eq (fun i q => (hp i q).symm) (Quotient.exact h')
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨D.curveLoop O z, Subtype.ext ?_⟩
    exact hz

end ArcDiagram

namespace OrientedPlanarArcCode

open OrientedTangleDiagram (dartSlot)
open Canon.LinkHomology (MarkedPoint)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf stateSmoothing)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The hole `0` has the same arcs and no closed curves in the two states, and the other holes
have one state. -/
structure SameSmoothing : Prop where
  /-- The states outside the hole `0`. -/
  state : ∀ j : Fin d,
    pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ
  /-- The arcs in the hole `0`. -/
  pair : ∀ q, (L.smoothing (pieceState (withActive L T) a 0)).pair q =
    (L'.smoothing (pieceState (withActive L' T) a' 0)).pair q
  /-- No closed curve before. -/
  isEmpty : IsEmpty (L.smoothing (pieceState (withActive L T) a 0)).Loop
  /-- No closed curve after. -/
  isEmpty' : IsEmpty (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop

namespace SameSmoothing

variable {D T J ν hJ J' ν' hJ' a a'} (h : SameSmoothing D T J ν hJ J' ν' hJ' a a')
include h

theorem pieces_pair (i : Fin (d + 1)) (q : Fin (withActiveString s₀ ss i).length) :
    ((withActive L T i).smoothing (pieceState (withActive L T) a i)).pair q =
      ((withActive L' T i).smoothing (pieceState (withActive L' T) a' i)).pair q := by
  cases i using Fin.cases with
  | zero => exact h.pair q
  | succ j => exact congrArg (fun u => ((T j).smoothing u).pair q) (h.state j)

/-- The closed curves inside the pieces. -/
noncomputable def loopMap : ∀ i,
    ((withActive L T i).smoothing (pieceState (withActive L T) a i)).Loop →
      ((withActive L' T i).smoothing (pieceState (withActive L' T) a' i)).Loop :=
  Fin.cases (motive := fun i =>
      ((withActive L T i).smoothing (pieceState (withActive L T) a i)).Loop →
        ((withActive L' T i).smoothing (pieceState (withActive L' T) a' i)).Loop)
    (fun l => h.isEmpty.elim l)
    fun j => cast (congrArg (fun u => ((T j).smoothing u).Loop) (h.state j))

theorem loopMap_bijective (i : Fin (d + 1)) : Function.Bijective (h.loopMap i) := by
  cases i using Fin.cases with
  | zero => exact ⟨fun l => h.isEmpty.elim l, fun l => h.isEmpty'.elim l⟩
  | succ j => exact (Equiv.cast (congrArg (fun u => ((T j).smoothing u).Loop)
      (h.state j))).bijective

theorem loopMap_inl (j : Fin d) (l : Fin (T j).arcs.loops) :
    h.loopMap j.succ (Sum.inl l) = Sum.inl l := by
  unfold loopMap
  simp only [Fin.cases_succ]
  have : ∀ (u u' : (T j).State) (e : u = u'),
      cast (congrArg (fun u => ((T j).smoothing u).Loop) e)
        (Sum.inl l : ((T j).smoothing u).Loop) = Sum.inl l := by
    intro u u' e
    subst e
    rfl
  exact this _ _ (h.state j)

theorem loopMap_inner (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4)
    (δ : (T j).arcs.SubstLoop fun c =>
      (crossingSmoothing ((T j).oddOver c) (pieceState (withActive L T) a j.succ c)).toArcDiagram)
    (δ' : (T j).arcs.SubstLoop fun c =>
      (crossingSmoothing ((T j).oddOver c) (pieceState (withActive L' T) a' j.succ c)).toArcDiagram)
    (hδ : Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1)
    (hδ' : Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ'.1) :
    h.loopMap j.succ (Sum.inr (Sum.inr δ)) = Sum.inr (Sum.inr δ') := by
  unfold loopMap
  simp only [Fin.cases_succ]
  have : ∀ (u u' : (T j).State) (e : u = u')
      (δ : (T j).arcs.SubstLoop fun c => (crossingSmoothing ((T j).oddOver c) (u c)).toArcDiagram)
      (δ' : (T j).arcs.SubstLoop fun c =>
        (crossingSmoothing ((T j).oddOver c) (u' c)).toArcDiagram),
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1 →
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ'.1 →
      cast (congrArg (fun u => ((T j).smoothing u).Loop) e)
        (Sum.inr (Sum.inr δ) : ((T j).smoothing u).Loop) = Sum.inr (Sum.inr δ') := by
    intro u u' e δ δ' hδ hδ'
    subst e
    exact congrArg (fun γ => Sum.inr (Sum.inr γ)) (Subtype.ext (hδ.symm.trans hδ'))
  exact this _ _ (h.state j) δ δ' hδ hδ'

end SameSmoothing

variable (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

/-- A circle of a composite as a loop of the smoothing composed from the pieces. -/
noncomputable def circleWorld :=
  ((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a).symm.trans
    (D.worldIso (withActive L T) J ν hJ a).loop

theorem circleWorld_symm_apply (l : _) :
    (D.circleWorld T J ν hJ a hX).symm l = D.worldCircle (withActive L T) J ν hJ a hX l :=
  rfl

variable (h : SameSmoothing D T J ν hJ J' ν' hJ' a a')

/-- The circle after the exchange at each circle before it. -/
noncomputable def circleMap
    (C : (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a)).Circle) :
    (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')).Circle :=
  D.worldCircle (withActive L' T) J' ν' hJ' a' hY
    (D.toPlanarArcCode.toArcDiagram.smoothingLoopMap h.pieces_pair h.loopMap
      (D.circleWorld T J ν hJ a hX C))

theorem circleMap_bijective :
    Function.Bijective (D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h) :=
  ((D.circleWorld T J' ν' hJ' a' hY).symm.bijective.comp
    (ArcDiagram.smoothingLoopMap_bijective _ h.pieces_pair h.loopMap h.loopMap_bijective)).comp
      (D.circleWorld T J ν hJ a hX).bijective

theorem circleMap_of_eq {p : MarkedPoint (D.composite (withActive L T) J ν
      hJ).linkCode.toUnorientedDiagram}
    {l : (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
      (withActive L T j).smoothing (pieceState (withActive L T) a j)).Loop}
    (hl : D.worldCircle (withActive L T) J ν hJ a hX l =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p) =
      D.worldCircle (withActive L' T) J' ν' hJ' a' hY
        (D.toPlanarArcCode.toArcDiagram.smoothingLoopMap h.pieces_pair h.loopMap l) := by
  rw [← hl, ← circleWorld_symm_apply]
  exact congrArg _ (congrArg _ ((D.circleWorld T J ν hJ a hX).apply_symm_apply l))

/-- At a marked point of the arc diagram. -/
theorem circleMap_curve (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.placePoint (withActive L T) J ν hJ (Sum.inl z))) =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z)) :=
  (D.circleMap_of_eq T J ν hJ J' ν' hJ' a a' hX hY h
    (D.worldCircle_curve (withActive L T) J ν hJ a hX z)).trans
      (D.worldCircle_curve (withActive L' T) J' ν' hJ' a' hY z)

/-- At a closed arc of the arc diagram. -/
theorem circleMap_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l))) =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l)) :=
  (D.circleMap_of_eq T J ν hJ J' ν' hJ' a a' hX hY h
    (D.worldCircle_arcLoop (withActive L T) J ν hJ a hX l)).trans
      (D.worldCircle_arcLoop (withActive L' T) J' ν' hJ' a' hY l)

/-- At a closed curve of a piece outside the hole `0`. -/
theorem circleMap_pieceLoop (j : Fin d) (l : Fin (T j).arcs.loops) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l))) =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l)) := by
  refine (D.circleMap_of_eq T J ν hJ J' ν' hJ' a a' hX hY h
    (D.worldCircle_pieceLoop (withActive L T) J ν hJ a hX j.succ l)).trans
      (Eq.trans ?_ (D.worldCircle_pieceLoop (withActive L' T) J' ν' hJ' a' hY j.succ l))
  exact congrArg (fun l => D.worldCircle (withActive L' T) J' ν' hJ' a' hY
    (Sum.inr (Sum.inl ⟨j.succ, l⟩))) (h.loopMap_inl j l)

/-- At a dart outside the hole `0`. -/
theorem circleMap_dart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
            (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p))) =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p)) := by
  rcases (T j).rel_cubeCob_dart (h.state j) c p with ⟨δ, δ', hδ, hδ', -⟩ | ⟨q, hq, hq'⟩
  · refine (D.circleMap_of_eq T J ν hJ J' ν' hJ' a a' hX hY h
      (D.worldCircle_inner (withActive L T) J ν hJ a hX j.succ c p δ hδ)).trans
        (Eq.trans ?_ (D.worldCircle_inner (withActive L' T) J' ν' hJ' a' hY j.succ c p δ' hδ'))
    exact congrArg (fun l => D.worldCircle (withActive L' T) J' ν' hJ' a' hY
      (Sum.inr (Sum.inl ⟨j.succ, l⟩))) (h.loopMap_inner j c p δ δ' hδ hδ')
  · erw [D.closedCircleOf_dartSlot_of_boundary (withActive L T) J ν hJ a hX j.succ c p q hq,
      D.closedCircleOf_dartSlot_of_boundary (withActive L' T) J' ν' hJ' a' hY j.succ c p q hq']
    exact D.circleMap_curve T J ν hJ J' ν' hJ' a a' hX hY h _

end OrientedPlanarArcCode

end BarNatan
