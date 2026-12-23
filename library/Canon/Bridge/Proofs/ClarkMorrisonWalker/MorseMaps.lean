/-
Chain maps of steps from those of their readings.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeRead
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseReadings
import Canon.ClarkMorrisonWalker.StepMap

/-!
# Chain maps of Morse steps and relabellings

Between any two states a birth, a death, a saddle or a relabelling has exactly one entry.  A step
whose entries are those of a composite of maps of the codes has exactly one map, the composite
read on the diagrams.

## Main results

* `Canon.ClarkMorrisonWalker.mapEntry_dressed`: the entries of a step between relabellings;
* `ClarkMorrisonWalker.isMorseMap_iff`, `isStepMap_relabel_iff`: the maps of the steps.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology
open LinkHomology.MovieStep (disorientedRelabelEntry)

variable {R : Type} [CommRing R] {ω : Rˣ} {D E E' D' : LinkDiagram}
  {hD : IsSquareZero R ω D} {hE : IsSquareZero R ω E} {hE' : IsSquareZero R ω E'}
  {hD' : IsSquareZero R ω D'}

/-- The entry of a map between the maps of two relabellings passes through the copy of the first
state and the preimage of the last. -/
theorem mapEntry_dressed (M : D.Relabelling E) (N : E'.Relabelling D')
    {α : disorientedComplex D hD ⟶ disorientedComplex E hE}
    (χ : disorientedComplex E hE ⟶ disorientedComplex E' hE')
    {β : disorientedComplex E' hE' ⟶ disorientedComplex D' hD'}
    (hα : (LinkHomology.MovieStep.relabel M).IsDisorientedStepMap α)
    (hβ : (LinkHomology.MovieStep.relabel N).IsDisorientedStepMap β)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    mapEntry (α ≫ χ ≫ β) B B' =
      disorientedRelabelEntry R ω M B (B.image M.crossing) ≫
        mapEntry χ (B.image M.crossing) (B'.image N.crossing.symm) ≫
          disorientedRelabelEntry R ω N (B'.image N.crossing.symm) B' := by
  rw [mapEntry_comp, Finset.sum_eq_single (B.image M.crossing), mapEntry_comp,
    Finset.sum_eq_single (B'.image N.crossing.symm), hα, hβ]
  · intro B₂ _ hne
    rw [hβ, disorientedRelabelEntry, if_neg, Limits.comp_zero]
    intro h
    exact hne (by rw [show B' = B₂.image N.crossing from h, Finset.image_image,
      Equiv.symm_comp_self, Finset.image_id])
  · simp
  · intro B₁ _ hne
    rw [hα, disorientedRelabelEntry, if_neg, Limits.zero_comp]
    exact hne
  · simp

end Canon.ClarkMorrisonWalker

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode CategoryTheory
open Canon.ClarkMorrisonWalker (dottedMap mapEntry)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Seams that pair entries with exits on the codes with fixed slots do so on the diagrams. -/
theorem isSeamPairing_of_codeMate {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    {s : P.State} {s' : P'.State} {B : Finset (Fin P.numCrossings)}
    {B' : Finset (Fin P'.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ s' c = true)
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    (h : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
      (Diagram.PD.codeMate hB hB' mate)) :
    IsSeamPairing (Diagram.PD.stateMate mate) := by
  refine ⟨fun m => (Diagram.PD.codeEndMark hB hB').injective ?_, fun m => ?_⟩
  · rw [← Diagram.PD.codeMate_codeEndMark, ← Diagram.PD.codeMate_codeEndMark, h.1]
  · rw [← Diagram.PD.isEntry_codeEndMark hB hB', ← Diagram.PD.isEntry_codeEndMark hB hB' m,
      ← Diagram.PD.codeMate_codeEndMark, h.2]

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

/-- Between any two states a Morse step has an entry. -/
theorem exists_isActEntry_morse (h : L.numCrossings = L'.numCrossings) (hL : L.numCrossings = 0)
    (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool) :
    ∃ x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
        stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a',
      IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x := by
  by_cases ha : AgreesOutside L L' T a a'
  · have hp : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' id
        (a := a) (a' := a'))) := by
      refine isSeamPairing_of_codeMate
        ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a)
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a') ?_
      rw [codeMate_actMate D T J ν hJ J' ν' hJ' h hL ha]
      exact Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate _ _ _
    exact ⟨_, .inl ⟨ha, 1, id, fun _ _ => False, ⟨rfl, rfl, rfl⟩, hp, rfl⟩⟩
  · exact ⟨0, .inr ⟨fun h' => absurd h' ha, rfl⟩⟩

variable
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive L T) J ν hJ).linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive L' T) J' ν' hJ').linkCode}

/-- **The map of a Morse step** is the one map with the entries of its reading. -/
theorem isMorseMap_iff (σ : LocalStep L L')
    (h : L.numCrossings = L'.numCrossings) (hL : L.numCrossings = 0)
    {f : Canon.ClarkMorrisonWalker.disorientedComplex
        (D.composite (withActive L T) J ν hJ).linkCode hX' ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex
        (D.composite (withActive L' T) J' ν' hJ').linkCode hY'}
    (hf : ∀ a a' x, IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x →
      recordHom R ω _ _ a a' x = dottedMap (mapEntry f
        ((D.composite (withActive L T) J ν hJ).toCode.1.stateFinset a)
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.stateFinset a')))
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')} :
    IsMorseMap φ ↔ φ = Diagram.PD.readChainMap f := by
  refine ⟨fun hφ => eq_readChainMap fun a a' => hf a a' _ (hφ.2 a a'), ?_⟩
  rintro rfl
  refine ⟨⟨hL, h.symm.trans hL, ⟨σ⟩⟩, fun a a' => ?_⟩
  obtain ⟨x, hx⟩ := exists_isActEntry_morse (R := R) (ω := ω) D T J ν hJ J' ν' hJ' h hL a a'
  rwa [(recordHom R ω _ _ a a').injective
    ((recordHom_chainEntry_readChainMap f a a').trans (hf a a' x hx).symm)]

end Act

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω X.linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω Y.linkCode}

/-- Between any two states a relabelling has an entry. -/
theorem exists_isRelabelEntry (h : X.IsRelabelling Y e r π) (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) :
    ∃ x : stateObject R ω X a ⟶ stateObject R ω Y a', IsRelabelEntry e r π a a' x := by
  by_cases ha : ∀ c, a' (e c) = a c
  · have hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate e (a := a) (a' := a'))) := by
      refine isSeamPairing_of_codeMate (X.toCode.1.mem_stateFinset a)
        (Y.toCode.1.mem_stateFinset a') ?_
      rw [codeMate_relabelMate h ha]
      exact Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate _ _ _
    exact ⟨_, h, .inl ⟨ha, hp, rfl⟩⟩
  · exact ⟨0, h, .inr ⟨ha, rfl⟩⟩

/-- **The map of a relabelling** is that of the relabelling of the codes, read. -/
theorem isStepMap_relabel_iff (h : X.IsRelabelling Y e r π)
    {f : Canon.ClarkMorrisonWalker.disorientedComplex X.linkCode hX' ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex Y.linkCode hY'}
    (hf : (Canon.LinkHomology.MovieStep.relabel h.relabelling).IsDisorientedStepMap f)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} :
    IsStepMap (.relabel e r π h) φ ↔ φ = Diagram.PD.readChainMap f := by
  have hf' : ∀ a a' x, IsRelabelEntry e r π a a' x → recordHom R ω X Y a a' x =
      dottedMap (mapEntry f (X.toCode.1.stateFinset a) (Y.toCode.1.stateFinset a')) :=
    fun a a' x hx => (recordHom_of_isRelabelEntry h hx).trans (congrArg dottedMap (hf _ _).symm)
  refine ⟨fun hφ => eq_readChainMap fun a a' => hf' a a' _ (hφ a a'), ?_⟩
  rintro rfl a a'
  obtain ⟨x, hx⟩ := exists_isRelabelEntry (R := R) (ω := ω) h a a'
  rwa [(recordHom R ω X Y a a').injective
    ((recordHom_chainEntry_readChainMap f a a').trans (hf' a a' x hx).symm)]

end ClarkMorrisonWalker
