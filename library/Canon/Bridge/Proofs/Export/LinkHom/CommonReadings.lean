/-
Steps whose formal and disoriented maps are read by one dressed step of the codes.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStep
import Canon.Bridge.Proofs.BarNatan.KinkStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonStepReading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkChain
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings
import Canon.BarNatan.MovieMap

/-!
# Common readings of the maps of a step

A step has two kinds of maps, the formal map between the brackets and the disoriented maps.  A
common reading is one dressed step between the codes that reads both.  Putting in a curl, taking
it out, making a bigon and removing it have common readings.

## Main definition

* `Export.HasCommonReading`: one dressed step reads the formal and the disoriented maps.

## Main results

* `Export.hasCommonReading_r1Inv`, `Export.hasCommonReading_r1`;
* `Export.hasCommonReading_r2Inv`, `Export.hasCommonReading_r2`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep OrientedPlanarArcCode withActive withActiveString)
open BarNatan.OrientedTangleDiagram (kink strand bigon parallel)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (DressedStep)
open ClarkMorrisonWalker

namespace Export

/-- One dressed step of the codes, with its points off the bigon and keeping the left colours,
has the formal map of the step and reads, up to homotopy, all its disoriented maps. -/
def HasCommonReading {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : Prop :=
  ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar) (so : LinearOrder X.State)
    (so' : LinearOrder Y.State),
    ∃ μ : DressedStep X.linkCode Y.linkCode, μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧
      μ.Compat X.leftColour Y.leftColour ∧
      μ.IsKobMap hX hY ((toKobUpToSign ℤ).map
        (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so'))) ∧
      ∀ φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y,
        IsStepMap σ φ → ∃ ψ, IsReadMap μ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ

section Kink

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- Putting in a curl has a common reading. -/
theorem hasCommonReading_r1Inv :
    HasCommonReading (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ') := fun hX hY so so' =>
  ⟨D.kinkStep T J ν hJ J' ν' hJ', D.underlies_kinkStep T J ν hJ J' ν' hJ', trivial,
    D.compat_kinkStep T J ν hJ J' ν' hJ',
    MovieStep.isKobMap_kinkStep D T J ν hJ J' ν' hJ' hX hY so so',
    (isStepMap_iff_kinkStep D T J ν hJ J' ν' hJ' hX hY).2⟩

/-- Taking out a curl has a common reading: that of putting it in, read backwards. -/
theorem hasCommonReading_r1 :
    HasCommonReading (MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ) := fun hY hX so' so =>
  ⟨D.unkinkStep T J ν hJ J' ν' hJ', D.underlies_unkinkStep T J ν hJ J' ν' hJ', trivial,
    D.compat_unkinkStep T J ν hJ J' ν' hJ',
    MovieStep.isKobMap_unkinkStep D T J ν hJ J' ν' hJ' hY hX so' so, by
      rintro φ ⟨hω, e, rfl, he⟩
      exact exists_isReadMap_reversed hX hY (pre := (D.kinkStep T J ν hJ J' ν' hJ').pre)
        (m := .one (D.kinkData T J ν hJ J' ν' hJ'))
        (post := (D.kinkStep T J ν hJ J' ν' hJ').post) trivial
        (D.compat_kinkStep T J ν hJ J' ν' hJ') e
        ((isStepMap_iff_kinkStep D T J ν hJ J' ν' hJ' hX hY).2 e.inv ⟨hω, he⟩)⟩

end Kink

section Bigon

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

/-- Making a bigon has a common reading. -/
theorem hasCommonReading_r2Inv :
    HasCommonReading (MovieStep.act D (BarNatan.LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') :=
  fun hX hY so so' =>
  ⟨D.bigonReadingInv T J ν hJ J' ν' hJ', D.underlies_bigonReadingInv T J ν hJ J' ν' hJ',
    D.hasOuterPoints_bigonReadingInv T J ν hJ J' ν' hJ',
    D.compat_bigonReadingInv T J ν hJ J' ν' hJ' hY,
    MovieStep.isKobMap_bigonReadingInv D T J ν hJ J' ν' hJ' hX hY so so',
    (isStepMap_iff_bigonReadingInv D T J ν hJ J' ν' hJ' hX hY).2⟩

/-- Removing a bigon has a common reading: that of making it, read backwards. -/
theorem hasCommonReading_r2 :
    HasCommonReading (MovieStep.act D (BarNatan.LocalStep.r2 a c) T J' ν' hJ' J ν hJ) :=
  fun hY hX so' so =>
  ⟨D.bigonReading T J ν hJ J' ν' hJ', D.underlies_bigonReading T J ν hJ J' ν' hJ',
    D.hasOuterPoints_bigonReading T J ν hJ J' ν' hJ',
    D.compat_bigonReading T J ν hJ J' ν' hJ' hY,
    MovieStep.isKobMap_bigonReading D T J ν hJ J' ν' hJ' hY hX so' so, by
      rintro φ ⟨hω, e, rfl, he⟩
      exact exists_isReadMap_reversed hX hY (pre := (D.bigonReadingInv T J ν hJ J' ν' hJ').pre)
        (m := .two (D.bigonTwoData T J ν hJ J' ν' hJ'))
        (post := (D.bigonReadingInv T J ν hJ J' ν' hJ').post)
        (D.hasOuterPoints_bigonReadingInv T J ν hJ J' ν' hJ')
        (D.compat_bigonReadingInv T J ν hJ J' ν' hJ' hY) e
        ((isStepMap_iff_bigonReadingInv D T J ν hJ J' ν' hJ' hX hY).2 e.inv ⟨hω, he⟩)⟩

end Bigon

end Export

end
