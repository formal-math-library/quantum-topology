/-
Every third move has a chain map that simplifying both sides constructs.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ThirdMoveRing
import Canon.Lemmas.ClarkMorrisonWalker.ThirdMoveSimplification

/-!
# The map of a third move by simplification exists

Each of the eight variations of the third move, in any surroundings and over every ring in which
`ω ^ 2 = -1`, has the chain map that Clark, Morrison and Walker construct by simplifying both sides.

## Main result

* `ClarkMorrisonWalker.exists_isSimplifyingMap`
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Triangle

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

variable (D T J ν hJ J' ν' hJ') in
/-- **Every third move has a map that the simplifications construct**, over every ring with
`ω ^ 2 = -1`. -/
theorem exists_isSimplifyingMap (hω : (ω : R) ^ 2 = -1) :
    ∃ φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ'), IsSimplifyingMap h a b c φ :=
  let ⟨⟨_, hφ, _⟩, _⟩ := Export.exists_degreeZero_thirdMoveMaps_ring D T J ν hJ J' ν' hJ' hω
  hφ.2.exists_isSimplifyingMap.imp fun _ => And.left

end ClarkMorrisonWalker
