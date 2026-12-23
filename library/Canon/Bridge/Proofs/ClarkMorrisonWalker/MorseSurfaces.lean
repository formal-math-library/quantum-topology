/-
The surfaces of births, deaths, saddles and relabellings in both forms.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BirthJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.JoinClasses
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseSeams
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SaddleJoins
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# The surfaces of Morse steps and relabellings on the codes

Read on the codes with fixed slots, the surface of a birth, a death or a saddle between two states
has the seams along the bijection of the crossings and the joins of any links that connect the
same points through places, and that of a relabelling joins each point with its image.

## Main results

* `ClarkMorrisonWalker.isHomeomorphic_morseSurface`: a Morse step with given links;
* `ClarkMorrisonWalker.isHomeomorphic_relabelSurface`: a relabelling.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open BarNatan BarNatan.OrientedPlanarArcCode
open Canon.LinkHomology (MarkedPoint)

/-- A surface whose seams and joins are known on the codes with fixed slots is there the surface
with those seams and joins. -/
theorem isHomeomorphic_of_codeMate_eq {P P' : Diagram.PD} {o : P.Orientation}
    {o' : P'.Orientation} {s : P.State} {s' : P'.State} {B : Finset (Fin P.numCrossings)}
    {B' : Finset (Fin P'.numCrossings)}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    {join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop}
    (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ s' c = true)
    (hp : IsSeamPairing (Diagram.PD.stateMate mate))
    {mate' : Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B ⊕
        Canon.ClarkMorrisonWalker.StateMark (P'.toLinkDiagram o') B' →
      Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B ⊕
        Canon.ClarkMorrisonWalker.StateMark (P'.toLinkDiagram o') B'}
    (hp' : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B') mate')
    {join' : Canon.ClarkMorrisonWalker.EndPoint (P.toLinkDiagram o) (P'.toLinkDiagram o') →
      Canon.ClarkMorrisonWalker.EndPoint (P.toLinkDiagram o) (P'.toLinkDiagram o') → Prop}
    (hm : Diagram.PD.codeMate hB hB' mate = mate') (hj : Diagram.PD.codeJoin join = join') :
    ((Diagram.PD.stateSurface hp join).toOther.relabel (P.codeRelabelling o hB)
        (P'.codeRelabelling o' hB')).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface hp' join') := by
  subst hm hj
  exact Diagram.PD.toOther_stateSurface_isHomeomorphic hB hB' join hp

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (h : L.numCrossings = L'.numCrossings) (hL : L.numCrossings = 0)
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  (ha : AgreesOutside L L' T a a')
  {B : Finset (Fin (D.composite (withActive L T) J ν hJ).numCrossings)}
  {B' : Finset (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings)}
  (hB : ∀ c, c ∈ B ↔ a c = true) (hB' : ∀ c, c ∈ B' ↔ a' c = true)
  (hp : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a'))))

/-- The joins of an interaction without joins of its own, between the marked points of the
codes. -/
abbrev MorseJoin
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram)
    (q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram) :
    Prop :=
  ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
    (Sum.inr (codePoint _ q))

/-- On the codes, the joins of such an interaction relate points before it to points after it. -/
theorem codeJoin_actJoin :
    Diagram.PD.codeJoin (o := (D.composite (withActive L T) J ν hJ).toCode.2)
        (o' := (D.composite (withActive L' T) J' ν' hJ').toCode.2)
        (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) =
      Canon.ClarkMorrisonWalker.relationJoin (MorseJoin D T J ν hJ J' ν' hJ') := by
  funext z z'
  refine propext ⟨fun hz => ?_, ?_⟩
  · have key : ∃ u v, Sum.map (codePoint (D.composite (withActive L T) J ν hJ))
        (codePoint (D.composite (withActive L' T) J' ν' hJ')) z = Sum.inl u ∧
          Sum.map (codePoint (D.composite (withActive L T) J ν hJ))
            (codePoint (D.composite (withActive L' T) J' ν' hJ')) z' = Sum.inr v := by
      rcases hz with ⟨u, v, _, hu, hv, -, -⟩ | ⟨_, hu, hv⟩ | ⟨_, _, hf, -, -⟩
      exacts [⟨u, v, hu, hv⟩, ⟨_, _, hu, hv⟩, hf.elim]
    obtain ⟨u, v, hu, hv⟩ := key
    rcases z with p | p
    · rcases z' with q | q
      · exact absurd hv Sum.inl_ne_inr
      · exact ⟨p, q, rfl, rfl, hz⟩
    · exact absurd hu Sum.inr_ne_inl
  · rintro ⟨p, q, rfl, rfl, hpq⟩
    exact hpq

include h hL ha in
/-- **The surface of a birth, a death or a saddle** has the seams along the bijection of the
crossings and the joins of any links that connect the same points. -/
theorem isHomeomorphic_morseSurface
    {link : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}
    (hlink : ∀ u v, PlaceJoined (MorseJoin D T J ν hJ J' ν' hJ') u v ↔ PlaceJoined link u v) :
    ((Diagram.PD.stateSurface hp (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).toOther.relabel
        ((D.composite (withActive L T) J ν hJ).toCode.1.codeRelabelling _ hB)
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.codeRelabelling _ hB')).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface
        (Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate
          (D := (D.composite (withActive L T) J ν hJ).linkCode)
          (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode)
          (actCrossingEquiv T h) B B')
        (Canon.ClarkMorrisonWalker.relationJoin link)) := by
  have hm := Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate
    (D := (D.composite (withActive L T) J ν hJ).linkCode)
    (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode) (actCrossingEquiv T h) B B'
  exact (congrArg _ (Canon.ClarkMorrisonWalker.stateSurface_congr_placeJoined hm hlink)).mp
    (isHomeomorphic_of_codeMate_eq hB hB' hp hm
      (codeMate_actMate D T J ν hJ J' ν' hJ' h hL ha hB hB')
      (codeJoin_actJoin D T J ν hJ J' ν' hJ'))

end Act

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
  {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}

/-- On the codes a relabelling joins each point with its image. -/
theorem codeJoin_relabelJoin (h : X.IsRelabelling Y e r π) :
    Diagram.PD.codeJoin (o := X.toCode.2) (o' := Y.toCode.2) (RelabelJoin e r π) =
      Canon.ClarkMorrisonWalker.alongMap h.relabelling.point :=
  funext fun z => funext fun z' => propext (relabelJoin_iff h z z')

/-- **The surface of a relabelling** has the seams along the bijection of the crossings and joins
each point with its image. -/
theorem isHomeomorphic_relabelSurface (h : X.IsRelabelling Y e r π) (ha : ∀ c, a' (e c) = a c)
    {B : Finset (Fin X.numCrossings)} {B' : Finset (Fin Y.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ a c = true) (hB' : ∀ c, c ∈ B' ↔ a' c = true)
    (hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate e (a := a) (a' := a')))) :
    ((Diagram.PD.stateSurface hp (RelabelJoin e r π)).toOther.relabel
        (X.toCode.1.codeRelabelling _ hB) (Y.toCode.1.codeRelabelling _ hB')).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface
        (Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate (D := X.linkCode) (D' := Y.linkCode)
          h.relabelling.crossing B B')
        (Canon.ClarkMorrisonWalker.alongMap h.relabelling.point)) := by
  exact isHomeomorphic_of_codeMate_eq hB hB' hp _ (codeMate_relabelMate h ha hB hB')
    (codeJoin_relabelJoin h)

end ClarkMorrisonWalker
