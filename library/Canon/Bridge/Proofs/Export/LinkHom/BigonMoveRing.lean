/-
The maps that create a bigon over every ring with a square root of minus one.
-/
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveLift
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Bridge.Proofs.Export.LinkHom.StateEntries
import Canon.Lemmas.Export.LinkHom.BaseChangeStepMap
import Canon.Lemmas.Export.LinkHom.BigonMapUnique

/-!
# The maps that create a bigon over every ring with a square root of minus one

The map over the Gaussian integers, read over a commutative ring with a unit whose square is minus
one, is the only map of the step there.  It has degree zero and a homotopy inverse of degree zero,
and one unit makes each of its entries that unit times the conjugate of the entry of Bar-Natan's
map by the isomorphisms of two comparisons.

## Main results

* `Export.exists_degreeZero_bigonMoveMaps_ring`: the map and its inverse;
* `Export.exists_unit_chainEntry_bigonMap`: the entries.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

open CategoryTheory ClarkMorrisonWalker BarNatan
open BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (bigon parallel)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)
open Canon.LinkHomology (PointColouring ReidemeisterMove)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}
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

/-- **A second move has one map over every ring with a square root of minus one**, of degree zero
with a map of the move back of degree zero. -/
theorem exists_degreeZero_bigonMoveMaps_ring (hω : (ω : R) ^ 2 = -1) :
    let X := D.composite (withActive (parallel a c) T) J ν hJ
    let Y := D.composite (withActive (bigon a c) T) J' ν' hJ'
    ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsStepMap (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ') φ ∧
        IsHomogeneous φ (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2 0 ∧
        (∃ ψ : recordComplex R ω Y ⟶ recordComplex R ω X,
          IsStepMap (MovieStep.act D (.r2 a c) T J' ν' hJ' J ν hJ) ψ ∧
            IsHomogeneous ψ (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
              (X.toCode.1.disorientedComplex X.toCode.2 R ω).2 0 ∧
            Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) ∧ Nonempty (Homotopy (ψ ≫ φ) (𝟙 _))) ∧
        ∀ φ', IsStepMap (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ') φ' → φ' = φ := by
  intro X Y
  obtain ⟨g, hg⟩ := exists_ringHom_gaussianI ω hω
  obtain ⟨e, he, hd, hd'⟩ := exists_degreeZero_homotopyEquiv_of_hasMoveStepReading
    (hasMoveStepReading_r2Inv D T J ν hJ J' ν' hJ')
  have he' : IsStepMap (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ')
      (baseChangeHomotopyEquiv hg e).hom :=
    isStepMap_baseChange hg he
  refine ⟨_, he', isHomogeneous_baseChangeChainMap hg hd,
    ⟨(baseChangeHomotopyEquiv hg e).inv, ⟨hω, (baseChangeHomotopyEquiv hg e).symm, rfl, he'.2⟩,
      isHomogeneous_baseChangeChainMap hg hd', ⟨(baseChangeHomotopyEquiv hg e).homotopyHomInvId⟩,
      ⟨(baseChangeHomotopyEquiv hg e).homotopyInvHomId⟩⟩,
    fun φ' hφ' => eq_of_isStepMap_r2Inv D T J ν hJ J' ν' hJ' hφ' he'⟩

/-- **A map that creates a bigon is one unit times the formal move between two comparisons**, over
every ring to which the Gaussian integers map. -/
theorem exists_unit_chainEntry_bigonMap {g : GaussianInt →+* R} (hg : g gaussianI = ω)
    {hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar}
    {hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar}
    {k : PointColouring (D.flatComposite T J ν hJ).linkCode}
    {k' : PointColouring (D.bigonComposite T J' ν' hJ').linkCode}
    (hk : Canon.LinkHomology.IsCanonicalColour _
      (Finset.univ.filter fun i => (D.flatComposite T J ν hJ).linkCode.isPositive i = false) k)
    (hk' : Canon.LinkHomology.IsCanonicalColour _
      (Finset.univ.filter fun i => (D.bigonComposite T J' ν' hJ').linkCode.isPositive i = false) k')
    (hkeep : (ReidemeisterMove.two (D.bigonTwoData T J ν hJ J' ν' hJ')).KeepsColours k fun p =>
      k' (((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')).point p))
    {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hY}
    {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hX}
    (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B) :
    ∃ u : Rˣ, ∀ φ : recordComplex R ω (D.flatComposite T J ν hJ) ⟶
        recordComplex R ω (D.bigonComposite T J' ν' hJ'),
      IsStepMap (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ') φ →
      ∀ s t, chainEntry φ s t = (u : R) •
        (((disCobBaseChange hg).mapIso (stateComparisonIso _ κ s)).inv ≫
          (LinkHom.seamlessCob R ω).map
            (D.actEntry (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' s t) ≫
          ((disCobBaseChange hg).mapIso (stateComparisonIso _ κ' t)).hom) := by
  obtain ⟨u, hu⟩ := exists_unit_recordHom_bigonMap D T J ν hJ J' ν' hJ' hk hk' hkeep hκ hκ'
  obtain ⟨e, he, -⟩ := exists_degreeZero_homotopyEquiv_of_hasMoveStepReading
    (hasMoveStepReading_r2Inv D T J ν hJ J' ν' hJ')
  refine ⟨Units.map g.toMonoidHom u, fun φ hφ s t => ?_⟩
  rw [eq_of_isStepMap_r2Inv D T J ν hJ J' ν' hJ' hφ (isStepMap_baseChange hg he),
    chainEntry_baseChangeChainMap]
  have h : chainEntry e.hom s t = (u : GaussianInt) •
      ((stateComparisonIso _ κ s).inv ≫ (LinkHom.seamlessCob GaussianInt gaussianI).map
          (D.actEntry (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' s t) ≫
        (stateComparisonIso _ κ' t).hom) := by
    refine (recordHom GaussianInt gaussianI (D.flatComposite T J ν hJ)
      (D.bigonComposite T J' ν' hJ') s t).injective ((hu e.hom he s t).trans ?_)
    exact (((recordHom GaussianInt gaussianI (D.flatComposite T J ν hJ)
      (D.bigonComposite T J' ν' hJ') s t).map_smul _ _).trans
        (congrArg (_ • ·) (recordHom_conj_stateComparisonIso κ κ' s t _))).symm
  refine ((congrArg (disCobBaseChange hg).map h).trans (disCobBaseChange_smul hg _ _)).trans
    (congrArg (g u • ·) ?_)
  refine ((disCobBaseChange hg).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((disCobBaseChange hg).map_comp _ _).trans
    (congrArg (· ≫ _) (disCobBaseChange_seamlessCob hg _))

end Export

end
