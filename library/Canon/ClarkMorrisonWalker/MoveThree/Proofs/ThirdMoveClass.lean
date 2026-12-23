/-
The homotopy class of the chain maps of a third move.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree

/-!
# The class of a third move

Over the Gaussian integers with `ω = i` the maps of a third move in any surroundings are one
homotopy class, and it is that of a homotopy equivalence.  So `IsThirdMoveMap` names one
morphism of the homotopy category, an isomorphism, for each of the eight variations.

## Main result

* `FurtherTheory.exists_homotopyEquiv_isThirdMoveMap`
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory

open CategoryTheory BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Canon.LinkDiagram (SlidTriangle)
open _root_.ClarkMorrisonWalker

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T)}
  {hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T)}
  {hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J'}

/-- **A third move has one class of maps, a homotopy equivalence**: there is an equivalence `e`
whose map is a map of the move, and a chain map is one of the move exactly when it is homotopic to
that of `e`. -/
theorem exists_homotopyEquiv_isThirdMoveMap :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ))
        (recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ')),
      IsThirdMoveMap h a b c e.hom ∧
        ∀ φ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
            recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
          IsThirdMoveMap h a b c φ ↔ Nonempty (Homotopy φ e.hom) := by
  have hX := Export.isPlanar_linkTangle (firstRecord D T J ν hJ)
  have hY := Export.isPlanar_linkTangle (secondRecord D T J' ν' hJ')
  obtain ⟨S, S', pre, move, post, -, ho, hc, hread, -⟩ :=
    hasMoveStepReading_r3 D T J ν hJ J' ν' hJ' hX hY
  obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hc
  have hl₁ := Canon.LinkHomology.isLeftColouring_of_comp_point pre
    (firstRecord D T J ν hJ).isLeftColouring_leftColour e₁
  have hl₂ : S'.IsLeftColouring c₂ :=
    (funext e₂ : (fun p => (secondRecord D T J' ν' hJ').leftColour (post.point p)) = c₂) ▸
      (secondRecord D T J' ν' hJ').isLeftColouring_leftColour.comp_point post
  have hkeep : move.KeepsColours c₁ c₂ :=
    hstep.keepsColours hl₁ hl₂ (by cases move <;> exact ho)
  have hS := SlidTriangle.isPlanar_of_relabelling pre.inverse hX
  have hS' := SlidTriangle.isPlanar_of_relabelling post hY
  obtain ⟨-, β, hβ, -, -⟩ := (move.exists_disorientedMaps hS hS' hl₁ hl₂ hkeep
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)).2
  obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel pre
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  obtain ⟨γ, hγ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel post
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  have hmap : IsReadMap ⟨S, S', pre, .move move, post⟩
      (Diagram.PD.readChainMap (ω := gaussianI) (α ≫ β ≫ γ)) :=
    ⟨α, β, γ, hα, hβ, hγ, rfl⟩
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isReadMap hS hS' hl₁ hl₂ hkeep hmap
  have hthird : IsThirdMoveMap h a b c e.hom := by
    rw [he]; exact (hread _ hmap).2
  refine ⟨e, hthird, fun φ => ⟨fun hφ => hφ.homotopic hthird, ?_⟩⟩
  rintro ⟨H⟩
  obtain ⟨hω, φ₀, ⟨H₀⟩, hφ₀⟩ := hthird
  exact ⟨hω, φ₀, ⟨H.trans H₀⟩, hφ₀⟩

end FurtherTheory

end
