/-
The chain maps that add a bigon are determined by their rule.
-/
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy

/-!
# Uniqueness of the chain map that adds a bigon

Over every ring and at every unit the rule of a second move fixes each entry of its chain map:
the surface is given by its seams and joins, and its coefficient is prescribed.  So two chain
maps that satisfy the rule are equal.

## Main result

* `Export.eq_of_isStepMap_r2Inv`: at most one chain map of a step that adds a bigon.
-/

namespace Export

open BarNatan CategoryTheory ClarkMorrisonWalker
open BarNatan.OrientedTangleDiagram (bigon parallel)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A class of a state surface without dots is determined by its seams and joins. -/
theorem eq_of_isStateSurfaceClass_none {P : Diagram.PD} {o : P.Orientation} {s : P.State}
    {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    {join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop}
    {x y : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')}
    (hx : IsStateSurfaceClass mate join none x) (hy : IsStateSurfaceClass mate join none y) :
    x = y := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rfl

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a c) T))) ≃
    D.SeamLoop (withActive (parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a c) T))) ≃
    D.SeamLoop (withActive (bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (bigon a c) T) J')

/-- **A step that adds a bigon has at most one chain map.** -/
theorem eq_of_isStepMap_r2Inv
    {φ ψ : recordComplex R ω (D.composite (withActive (parallel a c) T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a c) T) J' ν' hJ')}
    (hφ : IsStepMap (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') φ)
    (hψ : IsStepMap (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') ψ) : φ = ψ := by
  suffices h : ∀ s t, chainEntry φ s t = chainEntry ψ s t from
    HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun p q =>
      (chainEntry_eq_f φ p q).symm.trans ((h p.1 q.1).trans (chainEntry_eq_f ψ p q))
  intro s t
  rcases hφ.2 s t with ⟨hs, x, hx, ex⟩ | ⟨hs, ex⟩ <;>
    rcases hψ.2 s t with ⟨hs', y, hy, ey⟩ | ⟨hs', ey⟩
  · rw [ex, ey, eq_of_isStateSurfaceClass_none hx hy]
  · exact absurd hs hs'
  · exact absurd hs' hs
  · rw [ex, ey]

end Export
