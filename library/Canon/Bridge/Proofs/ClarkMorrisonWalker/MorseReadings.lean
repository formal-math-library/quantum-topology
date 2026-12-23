/-
Births, deaths and saddles inside diagrams as steps between relabellings.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedMorse
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseEntries

/-!
# The readings of Morse steps

A birth, a death or a saddle inside a diagram is read on the codes as the step between two
relabellings, the band and the relabellings being those of the undotted theory.  Its entries are
the entries of the composite of the three maps.

## Main results

* `ClarkMorrisonWalker.recordHom_saddle`, `recordHom_birth`, `recordHom_death`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode CategoryTheory
open BarNatan.OrientedTangleDiagram (flat turnback circles)
open Canon.LinkHomology (MarkedPoint identityRelabelling keptPoint)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry sameStateEntry saddleJoin birthJoin
  deathJoin)
open Canon.ClarkMorrisonWalker (dottedMap stateHom relationJoin
  isSeamPairing_crossingMate dressed_saddleEntry dressed_birthEntry dressed_deathEntry)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- One surface or zero, regarded as dotted. -/
theorem dottedMap_ite {p : Prop} [Decidable p]
    {X Y : Canon.ClarkMorrisonWalker.UndottedDisorientedCob R ω}
    (x : X ⟶ Y) : dottedMap (if p then x else 0) = if p then dottedMap x else 0 := by
  split <;> simp

/-- The composite of a saddle between relabellings, with its last state given as such. -/
theorem dottedMap_dressed_saddle {P Q : Canon.LinkDiagram} {band : P.SaddleBand}
    (M : (P.saddle band).Relabelling Q) (hM : StrictMono M.crossing)
    (B : Finset (Fin P.numCrossings)) (S : Finset (Fin P.numCrossings))
    (B' : Finset (Fin Q.numCrossings)) (hB' : B' = S.image M.crossing) :
    dottedMap (disorientedRelabelEntry R ω (identityRelabelling P) B
          (B.image (identityRelabelling P).crossing) ≫
        sameStateEntry R ω (D := P) (D' := P.saddle band) rfl (saddleJoin band)
            (B.image (identityRelabelling P).crossing) S ≫
          disorientedRelabelEntry R ω M S B') =
      if B' = B.image M.crossing then
        dottedMap (stateHom R ω (isSeamPairing_crossingMate (D := P) (D' := Q) M.crossing B B')
          (relationJoin (Canon.LinkHomology.saddleLink M)))
      else 0 := by
  subst hB'
  exact (congrArg dottedMap (dressed_saddleEntry band M hM B S)).trans (dottedMap_ite _)

/-- The composite of a birth between relabellings, with its last state given as such. -/
theorem dottedMap_dressed_birth {P Q : Canon.LinkDiagram} (M : P.addCircle.Relabelling Q)
    (hM : StrictMono M.crossing) (B : Finset (Fin P.numCrossings))
    (S : Finset (Fin P.numCrossings)) (B' : Finset (Fin Q.numCrossings))
    (hB' : B' = S.image M.crossing) :
    dottedMap (disorientedRelabelEntry R ω (identityRelabelling P) B
          (B.image (identityRelabelling P).crossing) ≫
        sameStateEntry R ω (D := P) (D' := P.addCircle) rfl (birthJoin P)
            (B.image (identityRelabelling P).crossing) S ≫
          disorientedRelabelEntry R ω M S B') =
      if B' = B.image M.crossing then
        dottedMap (stateHom R ω (isSeamPairing_crossingMate (D := P) (D' := Q) M.crossing B B')
          (relationJoin fun p q => q = M.point (keptPoint P p)))
      else 0 := by
  subst hB'
  exact (congrArg dottedMap (dressed_birthEntry M hM B S)).trans (dottedMap_ite _)

/-- The composite of a death between relabellings, with its last state given as such. -/
theorem dottedMap_dressed_death {P Q : Canon.LinkDiagram} (M : Q.Relabelling P.addCircle)
    (hM : StrictMono M.crossing) (e : Fin Q.numCrossings ≃ Fin P.numCrossings)
    (he : ∀ c, e c = M.crossing c)
    {link : MarkedPoint Q.toUnorientedDiagram → MarkedPoint P.toUnorientedDiagram → Prop}
    (hlink : ∀ q p, link q p ↔ M.point q = keptPoint P p)
    (B : Finset (Fin Q.numCrossings)) (S : Finset (Fin P.numCrossings))
    (B' : Finset (Fin P.numCrossings)) (hB' : B' = S.image (identityRelabelling P).crossing) :
    dottedMap (disorientedRelabelEntry R ω M B (B.image M.crossing) ≫
        sameStateEntry R ω (D := P.addCircle) (D' := P) rfl (deathJoin P) (B.image M.crossing) S ≫
          disorientedRelabelEntry R ω (identityRelabelling P) S B') =
      if B' = B.image e then
        dottedMap (stateHom R ω (isSeamPairing_crossingMate (D := Q) (D' := P) e B B')
          (relationJoin link))
      else 0 := by
  subst hB'
  obtain rfl : e = M.crossing := Equiv.ext he
  obtain rfl : link = fun q p => M.point q = keptPoint P p :=
    funext fun q => funext fun p => propext (hlink q p)
  exact (congrArg dottedMap (dressed_deathEntry M hM B S)).trans (dottedMap_ite _)

section Saddle

variable {d : ℕ} {s : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds s) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (flat s) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (flat s) T))) ≃
    D.SeamLoop (withActive (flat s) T))
  (hJ : D.IsRegionGluing (withActive (flat s) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (turnback s) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback s) T))) ≃
    D.SeamLoop (withActive (turnback s) T))
  (hJ' : D.IsRegionGluing (withActive (turnback s) T) J')
  {b : (D.composite (withActive (flat s) T) J ν hJ).linkCode.SaddleBand} {k₁ k₂ l₁ l₂ : Fin 4}
  (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂)

/-- **An entry of a saddle** is that of a saddle along its band between two relabellings. -/
theorem recordHom_saddle
    {a : Fin (D.composite (withActive (flat s) T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive (turnback s) T) J' ν' hJ').numCrossings → Bool}
    {x : stateObject R ω (D.composite (withActive (flat s) T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive (turnback s) T) J' ν' hJ') a'}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x)
    {S : Finset (Fin (D.composite (withActive (flat s) T) J ν hJ).linkCode.numCrossings)}
    (hS : (D.composite (withActive (turnback s) T) J' ν' hJ').toCode.1.stateFinset a' =
      S.image h.relabelling.crossing) :
    let B : Finset (Fin (D.composite (withActive (flat s) T) J ν hJ).linkCode.numCrossings) :=
      (D.composite (withActive (flat s) T) J ν hJ).toCode.1.stateFinset a
    let B' : Finset
        (Fin (D.composite (withActive (turnback s) T) J' ν' hJ').linkCode.numCrossings) :=
      (D.composite (withActive (turnback s) T) J' ν' hJ').toCode.1.stateFinset a'
    recordHom R ω _ _ a a' x =
      dottedMap (disorientedRelabelEntry R ω (identityRelabelling _) B
          (B.image (identityRelabelling _).crossing) ≫
        sameStateEntry R ω (D := (D.composite (withActive (flat s) T) J ν hJ).linkCode)
            (D' := (D.composite (withActive (flat s) T) J ν hJ).linkCode.saddle b) rfl
            (saddleJoin b) (B.image (identityRelabelling _).crossing) S ≫
          disorientedRelabelEntry R ω h.relabelling S B') := by
  refine ((recordHom_of_isActEntry_morse D T J ν hJ J' ν' hJ' (numCrossings_flat_turnback s) rfl
    (placeJoined_saddle_iff D T J ν hJ J' ν' hJ' h) hx).trans ?_)
  exact (dottedMap_dressed_saddle h.relabelling
    (actCrossingEquiv_strictMono (L := flat s) (L' := turnback s) (T := T)
      (h := numCrossings_flat_turnback s)) _ S _ hS).symm

end Saddle

section Birth

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
  {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (circles 1 fun _ => b) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circles 1 fun _ => b) T))) ≃
    D.SeamLoop (withActive (circles 1 fun _ => b) T))
  (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) T) J')
  {a : Fin (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').numCrossings → Bool}

/-- **An entry of a birth** is that of a birth of a free circle followed by a relabelling. -/
theorem recordHom_birth
    {x : stateObject R ω (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ') a'}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x)
    {S : Finset
      (Fin (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.numCrossings)}
    (hS : (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').toCode.1.stateFinset a' =
      S.image (D.bornRelabelling T b J ν hJ J' ν' hJ').crossing) :
    let X := D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ
    let Y := D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ'
    let B : Finset (Fin X.linkCode.numCrossings) := X.toCode.1.stateFinset a
    let B' : Finset (Fin Y.linkCode.numCrossings) := Y.toCode.1.stateFinset a'
    recordHom R ω _ _ a a' x =
      dottedMap (disorientedRelabelEntry R ω (identityRelabelling _) B
          (B.image (identityRelabelling _).crossing) ≫
        sameStateEntry R ω (D := X.linkCode) (D' := X.linkCode.addCircle) rfl
            (birthJoin X.linkCode) (B.image (identityRelabelling _).crossing) S ≫
          disorientedRelabelEntry R ω (D.bornRelabelling T b J ν hJ J' ν' hJ') S B') := by
  refine ((recordHom_of_isActEntry_morse D T J ν hJ J' ν' hJ' rfl rfl
    (placeJoined_birth_iff D T b J ν hJ J' ν' hJ') hx).trans ?_)
  exact (dottedMap_dressed_birth (D.bornRelabelling T b J ν hJ J' ν' hJ')
    (actCrossingEquiv_strictMono (L := circles 0 Fin.elim0) (L' := circles 1 fun _ => b) (T := T)
      (h := rfl)) _ S _ hS).symm

/-- **An entry of a death** is that of a relabelling followed by the death of a free circle. -/
theorem recordHom_death
    {x : stateObject R ω (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ') a' ⟶
      stateObject R ω (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ) a}
    (hx : IsActEntry D T J' ν' hJ' J ν hJ MorseAllowed a' a x)
    {S : Finset
      (Fin (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.numCrossings)}
    (hS : (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).toCode.1.stateFinset a =
      S.image (identityRelabelling
        (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode).crossing) :
    let X := D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ
    let Y := D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ'
    let P := Canon.LinkDiagram.Relabelling.between (identityRelabelling X.linkCode.addCircle)
      (D.bornRelabelling T b J ν hJ J' ν' hJ')
    let B : Finset (Fin X.linkCode.numCrossings) := X.toCode.1.stateFinset a
    let B' : Finset (Fin Y.linkCode.numCrossings) := Y.toCode.1.stateFinset a'
    recordHom R ω _ _ a' a x =
      dottedMap (disorientedRelabelEntry R ω P B' (B'.image P.crossing) ≫
        sameStateEntry R ω (D := X.linkCode.addCircle) (D' := X.linkCode) rfl
            (deathJoin X.linkCode) (B'.image P.crossing) S ≫
          disorientedRelabelEntry R ω (identityRelabelling X.linkCode) S B) := by
  refine ((recordHom_of_isActEntry_morse D T J' ν' hJ' J ν hJ rfl rfl
    (placeJoined_death_iff D T b J ν hJ J' ν' hJ') hx).trans ?_)
  set M := D.bornRelabelling T b J ν hJ J' ν' hJ'
  have he := actCrossingEquiv_strictMono (L := circles 0 Fin.elim0)
    (L' := circles 1 fun _ => b) (T := T) (h := rfl)
  refine (dottedMap_dressed_death (R := R) (ω := ω)
    (Q := (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').linkCode)
    (Canon.LinkDiagram.Relabelling.between (identityRelabelling
      (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.addCircle) M)
    (fun c c' hc => ?_) _ (fun c => ?_) (fun q p => ?_) _ S _ hS).symm
  · exact he.lt_iff_lt.1 (lt_of_eq_of_lt (M.crossing.apply_symm_apply c)
      (lt_of_lt_of_eq hc (M.crossing.apply_symm_apply c').symm))
  · exact (actCrossingEquiv_symm_apply (L := circles 0 Fin.elim0)
      (L' := circles 1 fun _ => b) (T := T) (h := rfl) c).symm
  · constructor
    · rintro rfl
      rcases p with ⟨c, v⟩ | k
      · exact congrArg Sum.inl (Prod.ext (M.crossing.symm_apply_apply c) rfl)
      · exact congrArg Sum.inr (M.circle.symm_apply_apply _)
    · intro hq
      refine Eq.trans ?_ (congrArg M.point hq)
      rcases q with ⟨c, v⟩ | k
      · exact congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply c).symm rfl)
      · exact congrArg Sum.inr (M.circle.apply_symm_apply k).symm

end Birth

end ClarkMorrisonWalker
