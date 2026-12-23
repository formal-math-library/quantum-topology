/-
The maps of a third move and the composites of other moves that perform the same isotopy.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AllReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Lemmas.Export.LinkHom.MovieMapUnique

/-!
# The maps of a third move as composites

Clark, Morrison and Walker write out one variation of the third move and take the others as
composites with second moves, read off squares of movies of isotopic cobordisms.  Over every ring
with `ω ^ 2 = -1` these composites are the maps of the move: over the Gaussian integers with `ω = i`
by the values of movies, and over the others by a change of coefficients, as the maps of a movie
agree up to homotopy.

## Main results

* `FurtherTheory.exists_isMovieMap`: a movie that presents a cobordism has maps.
* `FurtherTheory.nonempty_homotopy_thirdMove_movieMap`: they are the maps of the third move that
  performs the same isotopy.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory

open CategoryTheory BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (triangle triangle')
open _root_.ClarkMorrisonWalker

attribute [local instance 10000] CategoryStruct.toQuiver

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **A movie that presents a cobordism has chain maps** over every ring with `ω ^ 2 = -1`. -/
theorem exists_isMovieMap (hω : (ω : R) ^ 2 = -1) {X Y : OrientedTangleDiagram []} {μ : Movie X Y}
    {F : Knot.Frame X.toCode} {K : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {G : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F.link G.link}
    (hμ : μ.toKnot.Represents F K G S) :
    ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y, IsMovieMap μ φ := by
  obtain ⟨f, hf⟩ := Export.exists_ringHom_gaussianI ω hω
  obtain ⟨φ, hφ⟩ := ((stepValues_of_hasStepReading
    (hasStepReading_of_thirdMove hasMoveStepReading_r3)).movie μ F K G S hμ).1
  exact ⟨_, Export.isMovieMap_baseChange hf hφ⟩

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

/-- **A third move has the maps of every movie of the same isotopy**, so of the composites of
another variation with second moves, over every ring with `ω ^ 2 = -1`: if the move shows the
cobordism `S` and a movie presents one isotopic to it relative to the boundary, a map of the move is
homotopic to every map of the movie. -/
theorem nonempty_homotopy_thirdMove_movieMap
    {F : Knot.Frame (D.composite (withActive (triangle h a b c) T) J ν hJ).toCode}
    {G : Knot.Frame (D.composite (withActive (triangle' h a b c) T) J' ν' hJ').toCode}
    {S S' : Knot.LinkCobordism F.link G.link}
    (hS : (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ').toKnot.IsShownBy F G S)
    {μ : Movie (D.composite (withActive (triangle h a b c) T) J ν hJ)
      (D.composite (withActive (triangle' h a b c) T) J' ν' hJ')}
    {K : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hμ : μ.toKnot.Represents F K G S') (hiso : S.IsotopicB S')
    {φ ψ : recordComplex R ω (D.composite (withActive (triangle h a b c) T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (triangle' h a b c) T) J' ν' hJ')}
    (hφ : IsThirdMoveMap h a b c φ) (hψ : IsMovieMap μ ψ) : Nonempty (Homotopy φ ψ) := by
  let one : Movie _ _ := @Quiver.Path.cons _ movieQuiver _ _ _
    (@Quiver.Path.nil _ movieQuiver _) (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ')
  have hone : one.toKnot.Represents F [] G S :=
    (Knot.Movie.represents_single _ F [] G S).2 ⟨rfl, hS⟩
  have hmap : IsMovieMap one φ := ⟨𝟙 _, φ, rfl, ⟨hφ.1, hφ⟩, (Category.id_comp φ).symm⟩
  let V := stepValues_of_hasStepReading (hasStepReading_of_thirdMove hasMoveStepReading_r3)
  obtain ⟨f, hf⟩ := Export.exists_ringHom_gaussianI ω hφ.1
  obtain ⟨φ', hφ'⟩ := (V.movie one F [] G S hone).1
  obtain ⟨ψ', hψ'⟩ := (V.movie μ F K G S' hμ).1
  have H := HomotopyCategory.homotopyOfEq _ _ (V.map_eq hiso hone hμ hφ' hψ')
  exact ⟨((Export.homotopic_of_isMovieMap hmap (Export.isMovieMap_baseChange hf hφ')).some.trans
    (Export.baseChangeHomotopy hf H)).trans
      (Export.homotopic_of_isMovieMap (Export.isMovieMap_baseChange hf hψ') hψ).some⟩

end FurtherTheory

end
