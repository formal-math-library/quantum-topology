import Canon.Bridge.Proofs.Export.LinkHom.InverseLift
import Canon.Bridge.Proofs.Export.LinkHom.KinkStepMap
import Canon.Bridge.Proofs.Export.LinkHom.RegionComparisons
import Canon.Export.LinkHom.FirstMoveMap.Statements
import Canon.Lemmas.BarNatan.MovieLocalInverse
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Lemmas.Export.LinkHom.LiftDegree
import Canon.Lemmas.Export.LinkHom.StepLift

/-!
# The maps of first moves: proof
-/

open CategoryTheory BarNatan

namespace Export

-- the instance path of the statement
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- The map of a first move is unique and lifts Bar-Natan's up to a unit, in both directions.

Route: Clark, Morrison and Walker read a first move at the coloured circles of the strand and of
the curl, where the comparisons turn Bar-Natan's map into the disoriented one up to a unit.
`Export.exists_kinkStepMap` does this: agreeing colourings agree at every point and its image on
the codes (`Export.colour_kinkImage_of_actJoin`), the comparisons become comparisons of the codes
coloured at every state (`Export.FormalComparison.exists_codeComparison`), and there the map
exists, is the only one of the move and is a lift (`Export.exists_kinkMap_of_isColouredAt`).
Bar-Natan's two maps of the move are inverse up to homotopy
(`BarNatan.LocalStep.exists_cubeEquivData_r1`), and comparisons carry these homotopies to the
disoriented complexes, so every map taking the curl out is homotopic to one lift
(`Export.exists_inverse_lift_act`), itself such a map and of degree zero
(`Export.IsLiftUpToUnit.isHomogeneous`).
A lift of the entries of a step is a lift of its chain map
(`Export.IsLiftUpToUnit.exists_isScalarLift_map`).
The colours on the left of the two records agree outside the disk and colour comparisons
(`Export.exists_comparisons_coloursAgreeOutside`).
Departure: the surfaces are compared on the translated codes with fixed slots, not on pictures. -/
theorem exists_firstMoveMap_isLiftUpToUnit_proved :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsFirstMove σ τ →
    (∃ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
      ColoursAgreeOutside σ k k' ∧
      (∃ κ : FormalComparison R ω X, κ.IsColouredBy k) ∧
      ∃ κ' : FormalComparison R ω Y, κ'.IsColouredBy k') ∧
    ∀ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    ColoursAgreeOutside σ k k' →
    ∀ (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y),
    κ.IsColouredBy k → κ'.IsColouredBy k' →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    ∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      (∀ φ' : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap σ φ' ↔ φ' = φ) ∧
      ClarkMorrisonWalker.IsHomogeneous φ s s' 0 ∧
      (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
        IsScalarLift κ κ' (u : R) φ
          (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ σ))) ∧
      ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
          (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 ∧
        (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
          IsScalarLift κ' κ (u : R) ψ
            (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ τ))) ∧
        ∀ ψ' : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
            (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
          ClarkMorrisonWalker.IsStepMap τ ψ' → Nonempty (Homotopy ψ' ψ) := by
  intro R _ ω hω X Y σ τ h
  cases h with
  | curl b a D T J ν hJ J' ν' hJ' =>
    refine ⟨exists_comparisons_coloursAgreeOutside hω D _ T J ν hJ J' ν' hJ',
      fun k k' hkk κ κ' hκ hκ' => ?_⟩
    obtain ⟨φ, hφ, hd, ⟨ψ, hψ, hdψ⟩, hlift⟩ :=
      exists_kinkStepMap D T J ν hJ J' ν' hJ' hω k k' hkk κ κ' hκ hκ'
    obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r1 b a
    obtain ⟨F, hF⟩ := LocalStep.exists_localEquiv_r1 b a
    obtain ⟨ψ₁, hψ₁, hinv⟩ := exists_inverse_lift_act D T J' ν' hJ' J ν hJ κ κ' E hE hE'
      (fun x y h => (congrFun₂ hF x y).symm.trans (F.support x y h)) hlift
    have key : ∀ ψ', ClarkMorrisonWalker.IsStepMap (.act D (.r1 b a) T J' ν' hJ' J ν hJ) ψ' →
        Nonempty (Homotopy ψ' ψ₁) := by
      rintro ψ' ⟨-, e, rfl, he⟩
      exact hinv e ((hφ e.inv).1 ⟨hω, he⟩)
    obtain ⟨H⟩ := key ψ hψ
    obtain ⟨-, e, rfl, he⟩ := hψ
    exact ⟨φ, hφ, hd, hlift.exists_isScalarLift_map, ψ₁, ⟨hω, ⟨ψ₁, e.inv,
        (H.symm.compRight e.inv).trans e.homotopyHomInvId,
        (H.symm.compLeft e.inv).trans e.homotopyInvHomId⟩, rfl, he⟩,
      hψ₁.isHomogeneous (n := 0) fun y x => by
        simpa only [MovieStep.eulerDegree, LocalStep.eulerDegree, MovieStep.entry] using
          MovieStep.entry_mem_homogeneous (.act D (.r1 b a) T J' ν' hJ' J ν hJ) y x,
      hψ₁.exists_isScalarLift_map, key⟩

end Export
