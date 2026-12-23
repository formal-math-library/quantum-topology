/-
The entries of births, deaths, saddles and relabellings in both forms.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeComplex
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseSurfaces

/-!
# The entries of Morse steps and relabellings on the codes

Read on the codes with fixed slots, an entry of a birth, a death or a saddle inside a diagram is
that of a step that keeps the crossings and has links that connect the same points, and an entry
of a relabelling is the entry of the relabelling of the codes.

## Main definitions and results

* `ClarkMorrisonWalker.recordHom`: morphisms between states of two diagrams on their codes;
* `ClarkMorrisonWalker.recordHom_of_isActEntry_morse`, `recordHom_of_isRelabelEntry`: the entries.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode CategoryTheory
open Canon.LinkHomology (MarkedPoint)
open Canon.ClarkMorrisonWalker (DisorientedLocalCob dottedDisorientedRelations dottedMap
  crossingMate isSeamPairing_crossingMate relationJoin alongMap)

variable {R : Type} [CommRing R] {ω : Rˣ}

variable (R ω) in
/-- Morphisms between states of two diagrams, on their codes with fixed slots. -/
abbrev recordHom (X Y : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) :=
  homEquivOfRelabellings R ω
    (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset a))
    (Y.toCode.1.codeRelabelling Y.toCode.2 (Y.toCode.1.mem_stateFinset a'))

/-- The entry of a relabelling of codes at a state and its copy. -/
theorem disorientedRelabelEntry_of_copy {P Q : Canon.LinkDiagram} (M : P.Relabelling Q)
    {B : Finset (Fin P.numCrossings)} {B' : Finset (Fin Q.numCrossings)}
    (h : B' = B.image M.crossing) :
    dottedMap (Canon.LinkHomology.MovieStep.disorientedRelabelEntry R ω M B B') =
      (Canon.LinkHomology.MovieStep.relabelSign M.crossing B : R) •
        dottedMap (Canon.ClarkMorrisonWalker.stateHom R ω
          (isSeamPairing_crossingMate M.crossing B B') (alongMap M.point)) := by
  rw [Canon.LinkHomology.MovieStep.disorientedRelabelEntry, if_pos h,
    Canon.ClarkMorrisonWalker.dottedMap_smul]

/-- The entry of a relabelling of codes at other states. -/
theorem disorientedRelabelEntry_of_ne {P Q : Canon.LinkDiagram} (M : P.Relabelling Q)
    {B : Finset (Fin P.numCrossings)} {B' : Finset (Fin Q.numCrossings)}
    (h : B' ≠ B.image M.crossing) :
    dottedMap (Canon.LinkHomology.MovieStep.disorientedRelabelEntry R ω M B B') = 0 := by
  rw [Canon.LinkHomology.MovieStep.disorientedRelabelEntry, if_neg h,
    Canon.ClarkMorrisonWalker.dottedMap_zero]

/-- The `B`-smoothings of a copy of a state are the copies of those of the state. -/
theorem stateFinset_eq_image_iff {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) :
    Y.toCode.1.stateFinset a' = (X.toCode.1.stateFinset a).image e ↔ ∀ c, a' (e c) = a c := by
  constructor
  · intro h c
    have hc : e c ∈ Y.toCode.1.stateFinset a' ↔ c ∈ X.toCode.1.stateFinset a :=
      (Finset.ext_iff.1 h (e c)).trans e.injective.mem_finset_image
    exact Bool.eq_iff_iff.2 (((Y.toCode.1.mem_stateFinset a' (e c)).symm.trans hc).trans
      (X.toCode.1.mem_stateFinset a c))
  · intro h
    refine Finset.ext fun c => ?_
    obtain ⟨c, rfl⟩ := e.surjective c
    exact (Y.toCode.1.mem_stateFinset a' (e c)).trans ((Bool.eq_iff_iff.1 (h c)).trans
      ((X.toCode.1.mem_stateFinset a c).symm.trans e.injective.mem_finset_image.symm))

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

include h hL in
/-- **An entry of a birth, a death or a saddle** is, on the codes, one surface between a state and
its copy, for any links that connect the same points as its joins, and zero otherwise. -/
theorem recordHom_of_isActEntry_morse
    {link : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}
    (hlink : ∀ u v, PlaceJoined (MorseJoin D T J ν hJ J' ν' hJ') u v ↔ PlaceJoined link u v)
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    {x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x) :
    recordHom R ω _ _ a a' x =
      if (D.composite (withActive L' T) J' ν' hJ').toCode.1.stateFinset a' =
          ((D.composite (withActive L T) J ν hJ).toCode.1.stateFinset a).image
            (actCrossingEquiv T h) then
        dottedMap (Canon.ClarkMorrisonWalker.stateHom R ω
          (isSeamPairing_crossingMate (D := (D.composite (withActive L T) J ν hJ).linkCode)
            (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode) (actCrossingEquiv T h)
            ((D.composite (withActive L T) J ν hJ).toCode.1.stateFinset a)
            ((D.composite (withActive L' T) J' ν' hJ').toCode.1.stateFinset a'))
          (relationJoin link))
      else 0 := by
  rcases hx with ⟨ha, k, mate, join, ⟨rfl, rfl, rfl⟩, hp, rfl⟩ | ⟨hno, rfl⟩
  · refine Eq.trans ?_
      (if_pos ((stateFinset_eq_image_iff _ a a').2 ((agreesOutside_iff T h hL a a').1 ha))).symm
    refine (congrArg _ (one_smul R _)).trans ((homEquivOfRelabellings_ofSurface _ _ _).trans ?_)
    exact congrArg otherClass (Quotient.sound (isHomeomorphic_morseSurface D T J ν hJ J' ν' hJ'
      h hL ha _ _ hp hlink))
  · refine (map_zero _).trans (Eq.symm (if_neg ?_))
    intro he
    exact hno ((agreesOutside_iff T h hL a a').2 ((stateFinset_eq_image_iff _ a a').1 he))
      1 id (fun _ _ => False) ⟨rfl, rfl, rfl⟩

end Act

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- The sign of a relabelling is that of the relabelling of the codes. -/
theorem relabelSign_eq (h : X.IsRelabelling Y e r π) (a : Fin X.numCrossings → Bool) :
    relabelSign e a = Canon.LinkHomology.MovieStep.relabelSign (D := X.linkCode)
      (D' := Y.linkCode) h.relabelling.crossing (X.toCode.1.stateFinset a) := by
  refine (OrientedTangleDiagram.cubeInvSign_eq_inversionsOn e _).trans ?_
  refine congrArg (fun S => (-1 : ℤ) ^ Canon.LinkHomology.inversionsOn e S) ?_
  refine Finset.ext fun c => ?_
  refine Iff.trans ?_ Finset.mem_filter.symm
  refine Iff.trans ?_ (and_iff_right (Finset.mem_univ _)).symm
  refine Iff.trans ?_ (X.toCode.1.isDisorientedAt_toLinkDiagram X.toCode.2
    (X.toCode.1.mem_stateFinset a) c).symm
  exact (Bool.eq_iff_iff.1 (congrFun (X.decide_mem_stateSet _) c)
    |> fun k => (decide_eq_true_iff.symm.trans k).trans decide_eq_true_iff)

/-- **An entry of a relabelling** is the entry of the relabelling of the codes. -/
theorem recordHom_of_isRelabelEntry (h : X.IsRelabelling Y e r π)
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    {x : stateObject R ω X a ⟶ stateObject R ω Y a'} (hx : IsRelabelEntry e r π a a' x) :
    recordHom R ω X Y a a' x = dottedMap (Canon.LinkHomology.MovieStep.disorientedRelabelEntry
      R ω h.relabelling (X.toCode.1.stateFinset a) (Y.toCode.1.stateFinset a')) := by
  rcases hx with ⟨-, ⟨ha, hp, rfl⟩ | ⟨hno, rfl⟩⟩
  · refine Eq.trans ?_ (disorientedRelabelEntry_of_copy h.relabelling
      ((stateFinset_eq_image_iff e a a').2 ha)).symm
    refine (map_smul _ _ _).trans ?_
    refine congrArg₂ (· • ·) (congrArg (fun n : ℤ => (n : R)) (relabelSign_eq h a)) ?_
    refine (homEquivOfRelabellings_ofSurface _ _ _).trans ?_
    exact congrArg otherClass (Quotient.sound (isHomeomorphic_relabelSurface h ha _ _ hp))
  · exact (map_zero _).trans (disorientedRelabelEntry_of_ne h.relabelling
      fun he => hno ((stateFinset_eq_image_iff e a a').1 he)).symm

end ClarkMorrisonWalker
