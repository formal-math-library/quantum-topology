import Canon.ClarkMorrisonWalker.StepMap
import Canon.Lemmas.Export.LinkHom.BaseChangeThirdMove

/-!
# Chain maps of steps of movies under a change of coefficients

A ring map that carries the parameter to the parameter carries the chain maps of every step of a
movie of link diagrams to chain maps of that step.

## Main results

* `Export.isKinkMap_baseChange`, `Export.isBigonMap_baseChange`, `Export.isMorseMap_baseChange`;
* `Export.isStepMap_baseChange`.
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker BarNatan Sum
open BarNatan.OrientedTangleDiagram (strand kink parallel bigon)

namespace Export

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {ω : Rˣ} {ω' : Sˣ}

/-- The class of a dotted or undotted state surface is carried to the same class. -/
theorem isStateSurfaceClass_map (hω : f ω = ω') {P : Diagram.PD} {o : P.Orientation} {s : P.State}
    {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    {join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop}
    {dot : Option ((P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops))}
    {x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')} (hx : IsStateSurfaceClass mate join dot x) :
    IsStateSurfaceClass mate join dot ((disCobBaseChange hω).map x) := by
  obtain ⟨h, hx⟩ := hx
  refine ⟨h, ?_⟩
  cases dot with
  | none =>
    subst hx
    exact disCobBaseChange_ofSurface hω _
  | some p =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨e, he, disCobBaseChange_ofSurface hω _⟩

/-- The price of a dot at a curl is carried to that over the other ring. -/
theorem map_kinkDotCoeff (hω : f ω = ω') (a : Bool) :
    f (kinkDotCoeff R ω a) = kinkDotCoeff S ω' a := by
  have hinv : f ((ω⁻¹ : Rˣ) : R) = ((ω'⁻¹ : Sˣ) : S) :=
    (Units.eq_inv_of_mul_eq_one_left (u := ω') (by
      rw [← hω, ← map_mul, Units.mul_inv, map_one]))
  cases a <;> simp [kinkDotCoeff, hω, hinv]

section Act

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- A map adding a curl stays one over the other coefficients. -/
theorem isKinkMap_baseChange (hω : f ω = ω') {b a : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (strand a) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (kink b a) T) (m := m') J' ν' hJ')}
    (hφ : IsKinkMap b a φ) : IsKinkMap b a (baseChangeChainMap hω φ) := by
  intro s t
  have he := chainEntry_baseChangeChainMap hω φ s t
  rcases hφ s t with ⟨ha, ⟨hc, hx⟩ | ⟨c, y, z, hc, hy, hz, e⟩⟩ | ⟨ha, e⟩
  · exact Or.inl ⟨ha, Or.inl ⟨hc, he ▸ isStateSurfaceClass_map hω hx⟩⟩
  · exact Or.inl ⟨ha, Or.inr ⟨c, _, _, hc, isStateSurfaceClass_map hω hy,
      isStateSurfaceClass_map hω hz, he.trans ((congrArg _ e).trans ((Functor.map_sub _).trans
        (congrArg (_ - ·) ((disCobBaseChange_smul hω _ z).trans
          (congrArg (· • _) (map_kinkDotCoeff hω a))))))⟩⟩
  · exact Or.inr ⟨ha, he.trans ((congrArg _ e).trans (Functor.map_zero _ _ _))⟩

/-- A map adding a bigon stays one over the other coefficients. -/
theorem isBigonMap_baseChange (hω : f ω = ω') {a c : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (parallel a c) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a c) T) (m := m') J' ν' hJ')}
    (hφ : IsBigonMap a c φ) : IsBigonMap a c (baseChangeChainMap hω φ) := by
  intro s t
  have he := chainEntry_baseChangeChainMap hω φ s t
  rcases hφ s t with ⟨ha, y, hy, e⟩ | ⟨ha, e⟩
  · exact Or.inl ⟨ha, _, isStateSurfaceClass_map hω hy, he.trans ((congrArg _ e).trans
      ((disCobBaseChange_smul hω _ y).trans (congrArg (· • _) (map_intCast f _))))⟩
  · exact Or.inr ⟨ha, he.trans ((congrArg _ e).trans (Functor.map_zero _ _ _))⟩

variable {s₀ : List Bool} {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- A map of a birth, a death or a saddle stays one over the other coefficients. -/
theorem isMorseMap_baseChange (hω : f ω = ω')
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')}
    (hφ : IsMorseMap φ) : IsMorseMap (baseChangeChainMap hω φ) := by
  refine ⟨hφ.1, fun a a' => ?_⟩
  rw [chainEntry_baseChangeChainMap]
  rcases hφ.2 a a' with ⟨ha, k, mate, join, ⟨hk, hm, hj⟩, h, e⟩ | ⟨hno, e⟩
  · exact Or.inl ⟨ha, f k, mate, join, ⟨by rw [hk, map_one], hm, hj⟩, h,
      (congrArg _ e).trans ((disCobBaseChange_smul hω k _).trans
        (congrArg (f k • ·) (disCobBaseChange_ofSurface hω _)))⟩
  · refine Or.inr ⟨fun ha k mate join hp => ?_, (congrArg _ e).trans (Functor.map_zero _ _ _)⟩
    exact hno ha 1 mate join ⟨rfl, hp.2⟩

end Act

/-- An entry of a relabelling stays one over the other coefficients. -/
theorem isRelabelEntry_map (hω : f ω = ω') {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool} {x : stateObject R ω X a ⟶ stateObject R ω Y a'}
    (hx : IsRelabelEntry e r π a a' x) :
    IsRelabelEntry e r π a a' ((disCobBaseChange hω).map x) := by
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨ha, h, rfl⟩ | ⟨ha, rfl⟩
  · exact Or.inl ⟨ha, h, (disCobBaseChange_smul hω _ _).trans
      (congrArg₂ (· • ·) (map_intCast f _) (disCobBaseChange_ofSurface hω _))⟩
  · exact Or.inr ⟨ha, Functor.map_zero _ _ _⟩

/-- A homotopy equivalence with its coefficients changed. -/
def baseChangeHomotopyEquiv (hω : f ω = ω') {X Y : OrientedTangleDiagram []}
    (e : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y)) :
    HomotopyEquiv (recordComplex S ω' X) (recordComplex S ω' Y) where
  hom := baseChangeChainMap hω e.hom
  inv := baseChangeChainMap hω e.inv
  homotopyHomInvId := ((Homotopy.ofEq (baseChangeChainMap_comp hω _ _).symm).trans
    (baseChangeHomotopy hω e.homotopyHomInvId)).trans (Homotopy.ofEq (baseChangeChainMap_id hω))
  homotopyInvHomId := ((Homotopy.ofEq (baseChangeChainMap_comp hω _ _).symm).trans
    (baseChangeHomotopy hω e.homotopyInvHomId)).trans (Homotopy.ofEq (baseChangeChainMap_id hω))

/-- A chain map of a step stays one over the other coefficients. -/
theorem isStepMap_baseChange (hω : f ω = ω') {X Y : OrientedTangleDiagram []}
    {σ : MovieStep X Y} {φ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsStepMap σ φ) :
    IsStepMap σ (baseChangeChainMap hω φ) := by
  cases σ with
  | relabel e r π h =>
    intro a a'
    exact (chainEntry_baseChangeChainMap hω φ a a').symm ▸ isRelabelEntry_map hω (hφ a a')
  | act D σ T J ν hJ J' ν' hJ' =>
    cases σ with
    | r1 b a =>
      obtain ⟨h2, e, rfl, he⟩ := hφ
      exact ⟨sq_eq_neg_one_map hω h2, baseChangeHomotopyEquiv hω e, rfl,
        isKinkMap_baseChange hω he⟩
    | r1Inv b a => exact ⟨sq_eq_neg_one_map hω hφ.1, isKinkMap_baseChange hω hφ.2⟩
    | r2 a c =>
      obtain ⟨h2, e, rfl, he⟩ := hφ
      exact ⟨sq_eq_neg_one_map hω h2, baseChangeHomotopyEquiv hω e, rfl,
        isBigonMap_baseChange hω he⟩
    | r2Inv a c => exact ⟨sq_eq_neg_one_map hω hφ.1, isBigonMap_baseChange hω hφ.2⟩
    | r3 h a b c => exact ⟨sq_eq_neg_one_map hω hφ.1, isThirdMoveMap_baseChange hω hφ.2⟩
    | r3Inv h a b c =>
      obtain ⟨h2, e, rfl, he⟩ := hφ
      exact ⟨sq_eq_neg_one_map hω h2, baseChangeHomotopyEquiv hω e, rfl,
        isThirdMoveMap_baseChange hω he⟩
    | birth b => exact isMorseMap_baseChange hω hφ
    | death b => exact isMorseMap_baseChange hω hφ
    | saddle a => exact isMorseMap_baseChange hω hφ

end Export

end
