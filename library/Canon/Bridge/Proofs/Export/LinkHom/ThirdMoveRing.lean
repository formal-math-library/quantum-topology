import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Lemmas.Export.LinkHom.BaseChangeStepMap

/-!
# Degree-zero maps of third moves over every ring with a square root of minus one

The maps over the Gaussian integers of a third move and of the move back are read over any
commutative ring with a unit whose square is minus one.

## Main result

* `Export.exists_degreeZero_thirdMoveMaps_ring`.
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker BarNatan
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}
variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

/-- A third move has maps of degree zero over every ring with a square root of minus one. -/
theorem exists_degreeZero_thirdMoveMaps_ring (hω : (ω : R) ^ 2 = -1) :
    let X := D.composite (withActive (triangle h a b c) T) J ν hJ
    let Y := D.composite (withActive (triangle' h a b c) T) J' ν' hJ'
    (∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ ∧
        IsHomogeneous φ (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2 0) ∧
      ∃ ψ : recordComplex R ω Y ⟶ recordComplex R ω X,
        IsStepMap (MovieStep.act D (.r3Inv h a b c) T J' ν' hJ' J ν hJ) ψ ∧
          IsHomogeneous ψ (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
            (X.toCode.1.disorientedComplex X.toCode.2 R ω).2 0 := by
  intro X Y
  obtain ⟨g, hg⟩ := exists_ringHom_gaussianI ω hω
  obtain ⟨e, he, hd, hd'⟩ := exists_degreeZero_homotopyEquiv_of_hasMoveStepReading
    (σ := MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ')
    (hasMoveStepReading_r3 D T J ν hJ J' ν' hJ')
  let e' : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y) :=
    baseChangeHomotopyEquiv hg e
  have he' : IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') e'.hom :=
    ⟨hω, isThirdMoveMap_baseChange hg he.2⟩
  exact ⟨⟨e'.hom, he', isHomogeneous_baseChangeChainMap hg hd⟩, e'.inv,
    ⟨hω, e'.symm, rfl, he'.2⟩, isHomogeneous_baseChangeChainMap hg hd'⟩

end Export

end
