/-
The reading of the maps that create a bigon.
-/
import Canon.Bridge.Proofs.BarNatan.BigonRelations
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonSigns
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonUnique
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings

/-!
# The maps that create a bigon

The creation of a bigon inside a diagram is read as a second move of the renumbered codes.  The
composite of its maps with those of the renumberings is, read between the diagrams, a map of the
step, and the step has no other map.

## Main result

* `ClarkMorrisonWalker.hasMoveStepReading_r2Inv`: the creation of a bigon is read by a move.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode CategoryTheory
open BarNatan.OrientedTangleDiagram (bigon parallel)
open Canon.ClarkMorrisonWalker (IsBigonEntry StateHom dottedMap edgeMap gaussianUnitI
  isSquareZero mapEntry mapEntry_eq_sign_smul_of_isDisorientedAt)
open Canon.LinkHomology (identityRelabelling)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

variable
  {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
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

/-- The entries of a composite of maps of the reading, read between the diagrams. -/
theorem recordHom_chainEntry_bigonRead
    {α : Canon.ClarkMorrisonWalker.disorientedComplex (D.flatComposite T J ν hJ).linkCode
        (isSquareZero GaussianInt gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (D.flatComposite T J ν hJ).linkCode
        (isSquareZero GaussianInt gaussianUnitI _)}
    {β : Canon.ClarkMorrisonWalker.disorientedComplex (D.flatComposite T J ν hJ).linkCode
        (isSquareZero GaussianInt gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (D.bigonCode T J ν hJ J' ν' hJ')
        (isSquareZero GaussianInt gaussianUnitI _)}
    {γ : Canon.ClarkMorrisonWalker.disorientedComplex (D.bigonCode T J ν hJ J' ν' hJ')
        (isSquareZero GaussianInt gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (D.bigonComposite T J' ν' hJ').linkCode
        (isSquareZero GaussianInt gaussianUnitI _)}
    (hα : (Canon.LinkHomology.MovieStep.relabel
      (identityRelabelling (D.flatComposite T J ν hJ).linkCode)).IsDisorientedStepMap α)
    (hγ : (Canon.LinkHomology.MovieStep.relabel
      ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ'))).IsDisorientedStepMap γ)
    (s : (D.flatComposite T J ν hJ).State) (t : (D.bigonComposite T J' ν' hJ').State) :
    recordHom GaussianInt gaussianI (D.flatComposite T J ν hJ) (D.bigonComposite T J' ν' hJ') s t
        (chainEntry (Diagram.PD.readChainMap (ω := gaussianI) (α ≫ β ≫ γ)) s t) =
      dressedBigonEntry D T J ν hJ J' ν' hJ' s t
        (mapEntry β ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
          (bigonStates D T J ν hJ J' ν' hJ' t)) := by
  refine (recordHom_chainEntry_readChainMap _ s t).trans (congrArg dottedMap ?_)
  have key : ∀ {B₁} (_ : B₁ = ((D.flatComposite T J ν hJ).toCode.1.stateFinset s).image
        (identityRelabelling (D.flatComposite T J ν hJ).linkCode).crossing) {B₂}
      (_ : B₂ = ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t).image
        ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
          (D.bigonLast T J ν hJ J' ν' hJ')).crossing.symm),
      mapEntry (α ≫ β ≫ γ) ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
          ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t) =
        disorientedRelabelEntry GaussianInt gaussianUnitI
            (identityRelabelling (D.flatComposite T J ν hJ).linkCode) _ B₁ ≫
          mapEntry β B₁ B₂ ≫ disorientedRelabelEntry GaussianInt gaussianUnitI
            ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
              (D.bigonLast T J ν hJ J' ν' hJ')) B₂ _ := by
    rintro _ rfl _ rfl
    exact Canon.ClarkMorrisonWalker.mapEntry_dressed _ _ β hα hγ _ _
  exact key Finset.image_id.symm rfl

/-- The maps of making a bigon are, up to homotopy, those read by its second move. -/
theorem isStepMap_iff_bigonReadingInv
    (hX : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
    (hY : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar) :
    (∀ φ, IsReadMap (D.bigonReadingInv T J ν hJ J' ν' hJ') φ →
        IsStepMap (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') φ) ∧
      ∀ φ, IsStepMap (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap (D.bigonReadingInv T J ν hJ J' ν' hJ') ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  have hS := D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hY
  have hcc := D.compat_bigonReadingInv T J ν hJ J' ν' hJ' hY
  have ho := D.hasOuterPoints_bigonReadingInv T J ν hJ J' ν' hJ'
  obtain ⟨c₁, c₂, f₁, hstep, f₂⟩ := id hcc
  have hl₁ : (D.flatComposite T J ν hJ).linkCode.IsLeftColouring c₁ :=
    Canon.LinkHomology.isLeftColouring_of_comp_point
      (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
      (D.flatComposite T J ν hJ).isLeftColouring_leftColour f₁
  have hl₂ : (D.bigonCode T J ν hJ J' ν' hJ').IsLeftColouring c₂ :=
    (funext f₂ : (fun p => (D.bigonComposite T J' ν' hJ').leftColour
      (((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')).point p)) = c₂) ▸
      (D.bigonComposite T J' ν' hJ').isLeftColouring_leftColour.comp_point _
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hX hl₁.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hS
    hl₂.isCanonicalColour
  have hkeep := hstep.keepsColours hl₁ hl₂ ho
  have hlt : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA <
      (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB := Nat.lt_succ_self _
  have hlast : ∀ x, (D.bigonTwoData T J ν hJ J' ν' hJ').old x <
      (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA := fun x => x.isLt
  have hmk : ∀ ψ, IsReadMap (D.bigonReadingInv T J ν hJ J' ν' hJ') ψ →
      IsStepMap (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') ψ := by
    rintro _ ⟨α, β, γ, hα, hβ, hγ, rfl⟩
    refine ⟨by decide, isBigonMap_iff_isActEntry.2 fun s t => ?_⟩
    obtain ⟨x, hx, ex⟩ := exists_isActEntry_of_isBigonEntry D T J ν hJ J' ν' hJ' s t
      (hβ.2 _ _) fun h hd mate hm hv hc => by
        refine (mapEntry_eq_sign_smul_of_isDisorientedAt _ hβ hlt hκ.isColouredAt hκ'.isColouredAt
          hl₁.isCanonicalColour hl₂.isCanonicalColour hkeep hlast
          ((bigonStates_iff D T J ν hJ J' ν' hJ' s t).2 h) hd hm hv hc).trans
            (congrArg (· • _) ?_)
        show (if (D.bigonCode T J ν hJ J' ν' hJ').isPositive _ = false then _ else _) = _
        rw [isPositive_bigonTwoData_crossingA]
        simp [ite_not]
    rwa [(recordHom GaussianInt gaussianI _ _ s t).injective
      ((recordHom_chainEntry_bigonRead D T J ν hJ J' ν' hJ' hα hγ s t).trans ex.symm)]
  have hread : ∀ φ : recordComplex GaussianInt gaussianI (D.flatComposite T J ν hJ) ⟶
      recordComplex GaussianInt gaussianI (D.bigonComposite T J' ν' hJ'),
      (∀ s t, IsActEntry D T J ν hJ J' ν' hJ' (BigonAllowed a c) s t (chainEntry φ s t)) →
      HasBigonReadEntries (D.bigonTwoData T J ν hJ J' ν' hJ')
        ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
          (D.bigonLast T J ν hJ J' ν' hJ')) φ := fun φ hφ s t =>
    exists_isBigonEntry_of_isActEntry D T J ν hJ J' ν' hJ' s t (hφ s t)
  refine ⟨hmk, fun φ hφ => ?_⟩
  obtain ⟨α, β, γ, hα, hβ, hγ⟩ :=
    (D.bigonReadingInv T J ν hJ J' ν' hJ').exists_disorientedMaps hX hS
      (D.flatComposite T J ν hJ).isLeftColouring_leftColour
      (D.bigonComposite T J' ν' hJ').isLeftColouring_leftColour hcc ho
  have hψ : IsReadMap (D.bigonReadingInv T J ν hJ J' ν' hJ')
      (Diagram.PD.readChainMap (ω := gaussianI) (α ≫ β ≫ γ)) :=
    ⟨α, β, γ, hα, hβ, hγ, rfl⟩
  exact ⟨_, hψ, congrArg _ (eq_readChainMap_of_isBigonEntry hκ.isColouredAt hκ'.isColouredAt
    hl₁.isCanonicalColour hl₂.isCanonicalColour hkeep
    (hread φ (isBigonMap_iff_isActEntry.1 hφ.2))
    (hread _ (isBigonMap_iff_isActEntry.1 (hmk _ hψ).2)))⟩

/-- **The creation of a bigon is read by a second move.** -/
theorem hasMoveStepReading_r2Inv :
    HasMoveStepReading (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') := fun hX hY =>
  ⟨_, _, _, .two (D.bigonTwoData T J ν hJ J' ν' hJ'),
    (D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ'), D.underlies_bigonReadingInv T J ν hJ J' ν' hJ',
    D.hasOuterPoints_bigonReadingInv T J ν hJ J' ν' hJ',
    D.compat_bigonReadingInv T J ν hJ J' ν' hJ' hY,
    isStepMap_iff_bigonReadingInv D T J ν hJ J' ν' hJ' hX hY⟩

end ClarkMorrisonWalker

end
