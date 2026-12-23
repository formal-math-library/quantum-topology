/-
The chain maps of first moves inside diagrams, read from those of the moves of the codes.
-/
import Canon.Bridge.Proofs.BarNatan.KinkCircles
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkExist
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings

/-!
# The maps of first moves inside diagrams

A chain map has the entries of a first move inside a diagram just when it is the composite of the
map of the move of the codes with the maps of the two renumberings, read between the diagrams.
So putting a curl in is read by a first move of the codes.

## Main results

* `ClarkMorrisonWalker.forall_isActEntry_kink_iff`.
* `ClarkMorrisonWalker.hasMoveStepReading_r1Inv`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory
open BarNatan.OrientedTangleDiagram (kink strand)
open Canon.LinkHomology (ReidemeisterMove)
open Canon.ClarkMorrisonWalker (disorientedComplex mapEntry)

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

section Entries

variable {R : Type} [CommRing R] {ω : Rˣ}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive (strand a) T) J ν hJ).linkCode}
  {hS : Canon.ClarkMorrisonWalker.IsSquareZero R ω (D.kinkCode T J ν hJ J' ν' hJ')}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode}
  {ρ : disorientedComplex (D.composite (withActive (strand a) T) J ν hJ).linkCode hX' ⟶
    disorientedComplex (D.composite (withActive (strand a) T) J ν hJ).linkCode hX'}
  (hρ : (Canon.LinkHomology.MovieStep.relabel
    (D.circleRelabelling T J ν hJ J' ν' hJ')).IsDisorientedStepMap ρ)
  {φ₁ : disorientedComplex (D.composite (withActive (strand a) T) J ν hJ).linkCode hX' ⟶
    disorientedComplex (D.kinkCode T J ν hJ J' ν' hJ') hS}
  (hφ₁ : (ReidemeisterMove.one (D.kinkData T J ν hJ J' ν' hJ')).IsDisorientedMoveMap φ₁)
  {ρ' : disorientedComplex (D.kinkCode T J ν hJ J' ν' hJ') hS ⟶
    disorientedComplex (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode hY'}
  (hρ' : (Canon.LinkHomology.MovieStep.relabel
    (D.orderBack T J ν hJ J' ν' hJ')).IsDisorientedStepMap ρ')

include hρ hφ₁ hρ'

/-- **The maps with the entries of a first move inside a diagram** are read from that of the move
of the codes between the renumberings. -/
theorem forall_isActEntry_kink_iff
    (φ : recordComplex R ω (D.composite (withActive (strand a) T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (kink b a) T) J' ν' hJ')) :
    (∀ s t, IsActEntry D T J ν hJ J' ν' hJ' (KinkAllowed b a) s t (chainEntry φ s t)) ↔
      φ = Diagram.PD.readChainMap (ρ ≫ φ₁ ≫ ρ') := by
  have hval : ∀ (s : (D.composite (withActive (strand a) T) J ν hJ).State)
      (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State) x,
      IsActEntry D T J ν hJ J' ν' hJ' (KinkAllowed b a) s t x →
      recordHom R ω _ _ s t x = Canon.ClarkMorrisonWalker.dottedMap (mapEntry (ρ ≫ φ₁ ≫ ρ')
        ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s)
        ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t)) :=
    fun s t x hx => (recordHom_of_isActEntry_kink D T J ν hJ J' ν' hJ' hx (hφ₁.2 _ _)).trans
      (congrArg _ (Canon.ClarkMorrisonWalker.mapEntry_dressed _ _ φ₁ hρ hρ' _ _).symm)
  constructor
  · intro hφ
    exact eq_readChainMap fun s t => hval s t _ (hφ s t)
  · rintro rfl s t
    obtain ⟨x, hx⟩ := exists_isActEntry_kink (R := R) (ω := ω) D T J ν hJ J' ν' hJ' s t
    obtain rfl : x = chainEntry (Diagram.PD.readChainMap (ρ ≫ φ₁ ≫ ρ')) s t :=
      (recordHom R ω _ _ s t).injective
        ((hval s t x hx).trans (recordHom_chainEntry_readChainMap _ s t).symm)
    exact hx

end Entries


/-- The maps of putting in a curl are, up to homotopy, those read by its first move. -/
theorem isStepMap_iff_kinkStep
    (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
    (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar) :
    (∀ φ, IsReadMap (D.kinkStep T J ν hJ J' ν' hJ') φ →
        IsStepMap (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ') φ) ∧
      ∀ φ, IsStepMap (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap (D.kinkStep T J ν hJ J' ν' hJ') ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ρ, φ₁, ρ', hρ, hφ₁, hρ', rfl⟩
    exact ⟨by decide, (isKinkMap_iff_isActEntry D T J ν hJ J' ν' hJ' (by decide)).2
      ((forall_isActEntry_kink_iff D T J ν hJ J' ν' hJ' hρ hφ₁ hρ' _).2 rfl)⟩
  · rintro φ ⟨hω, hφ⟩
    obtain ⟨ρ, φ₁, ρ', hρ, hφ₁, hρ'⟩ := (D.kinkStep T J ν hJ J' ν' hJ').exists_disorientedMaps hX
      (D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY)
      (OrientedTangleDiagram.isLeftColouring_leftColour _)
      (OrientedTangleDiagram.isLeftColouring_leftColour _) (D.compat_kinkStep T J ν hJ J' ν' hJ')
      trivial
    exact ⟨_, ⟨ρ, φ₁, ρ', hρ, hφ₁, hρ', rfl⟩, congrArg _
      ((forall_isActEntry_kink_iff D T J ν hJ J' ν' hJ' hρ hφ₁ hρ' φ).1
        ((isKinkMap_iff_isActEntry D T J ν hJ J' ν' hJ' hω).1 hφ))⟩

/-- **Putting a curl in has the maps of a first move of the renumbered codes.** -/
theorem hasMoveStepReading_r1Inv :
    HasMoveStepReading (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ') := fun hX hY =>
  ⟨_, _, _, .one (D.kinkData T J ν hJ J' ν' hJ'), _, D.underlies_kinkStep T J ν hJ J' ν' hJ',
    trivial, D.compat_kinkStep T J ν hJ J' ν' hJ',
    isStepMap_iff_kinkStep D T J ν hJ J' ν' hJ' hX hY⟩

end ClarkMorrisonWalker

end
