/-
The maps that create a bigon against the formal second move.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStep
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonStepReading
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepUnits

/-!
# The maps that create a bigon are one unit times the formal move

Let comparisons of the codes of the two diagrams of a step that creates a bigon be coloured by
colourings that the move keeps.  Over the Gaussian integers one unit makes every entry of every
map of the step that unit times what the comparisons make of the entry of Bar-Natan's map.

## Main results

* `Export.changeRing_relabelEntry`: the entries of a relabelling keep their form;
* `Export.exists_unit_recordHom_bigonMap`: the maps of the step as one unit times the formal one.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Export

open CategoryTheory
open BarNatan (OrientedPlanarArcCode OrientedTangleDiagram withActive withActiveString LocalStep
  MovieStep)
open BarNatan.OrientedTangleDiagram (bigon parallel codeEntry)
open Canon.ClarkMorrisonWalker (FormalComparison dottedMap gaussianUnitI isSquareZero mapEntry
  plainFunctor)
open Canon.LinkHomology (PointColouring ReidemeisterMove identityRelabelling)
open ClarkMorrisonWalker (gaussianI recordComplex recordHom chainEntry HasBigonReadEntries)

/-- The entry of a relabelling keeps its form under a change of coefficients. -/
theorem changeRing_relabelEntry {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {D D' : Canon.LinkDiagram} (hD : (Canon.VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (Canon.VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) (M : D.Relabelling D')
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    (Canon.BarNatan.UndottedCob.changeRing f 0).map
        (Canon.LinkHomology.MovieStep.relabelEntry R hD hD' M B B') =
      Canon.LinkHomology.MovieStep.relabelEntry S hD hD' M B B' := by
  unfold Canon.LinkHomology.MovieStep.relabelEntry
  split_ifs
  · refine (Canon.BarNatan.UndottedCob.changeRing_map_smul f _ _).trans ?_
    exact congrArg₂ (· • ·) (by rw [map_pow, map_neg, map_one])
      (Canon.LinkHomology.changeRing_pointSurface f _ _)
  · exact Functor.map_zero _ _ _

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

/-- **A map that creates a bigon is one unit times the lift of the formal move**, between
comparisons coloured by colourings that the move keeps. -/
theorem exists_unit_recordHom_bigonMap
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
    ∃ u : GaussianIntˣ, ∀ φ : recordComplex GaussianInt gaussianI (D.flatComposite T J ν hJ) ⟶
        recordComplex GaussianInt gaussianI (D.bigonComposite T J' ν' hJ'),
      ClarkMorrisonWalker.IsStepMap
        (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ') φ →
      ∀ s t, recordHom GaussianInt gaussianI (D.flatComposite T J ν hJ)
          (D.bigonComposite T J' ν' hJ') s t (chainEntry φ s t) =
        (u : GaussianInt) • dottedMap (κ.entry κ'
          ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
            (codeEntry hY hX
              (D.actEntry (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' s t)))) := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ z : GaussianInt, 2 * z = 0 → z = 0 := fun z hz => by simpa using hz
  have hS := D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX
  let M := D.bigonTwoData T J ν hJ J' ν' hJ'
  let N := (D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
    (D.bigonLast T J ν hJ J' ν' hJ')
  let k₂ : PointColouring (D.bigonCode T J ν hJ J' ν' hJ') := fun p => k' (N.point p)
  have hk₂ : Canon.LinkHomology.IsCanonicalColour _
      (Finset.univ.filter fun i => (D.bigonCode T J ν hJ J' ν' hJ').isPositive i = false) k₂ :=
    (hk'.isLeftColouring.comp_point N).isCanonicalColour
  obtain ⟨κS, hκS'⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hS hk₂
  have hκS : ∀ B, κS.IsColouredAt k₂ B := hκS'.isColouredAt
  -- the map of the move of the codes
  obtain ⟨β, hβ, -, -, -, v, φ₀, hφ₀, rfl⟩ :=
    κ.exists_moveMap_two_of_bigonEntries M κS (h := isSquareZero GaussianInt gaussianUnitI _)
      (h' := isSquareZero GaussianInt gaussianUnitI _) h2 hω
      (fun _ _ _ _ hx => Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar hx)
      (fun B => Canon.ClarkMorrisonWalker.eulerChar_bigonSurface M B
        (Canon.ClarkMorrisonWalker.orientedCrossing_eq_or M))
      fun B x hx => FormalComparison.IsColouredAt.exists_unit_bigon hω hk hk₂ hkeep (hκ B) hx
        (hκS _) (Canon.ClarkMorrisonWalker.eulerChar_bigonSurface M B hx)
  have hentry : ∀ B B', mapEntry (κ.lift (κS.scale v)
      (h := isSquareZero GaussianInt gaussianUnitI _)
      (h' := isSquareZero GaussianInt gaussianUnitI _) φ₀) B B' =
      (v : GaussianInt) • κ.entry κS (M.formalEntry GaussianInt hY hS B B') := by
    intro B B'
    by_cases hB' : ∀ x, x = M.crossingA ∨ x = M.crossingB → B' ≠ insert x (B.image M.old)
    · rw [κ.isBigonSupported_lift M (κS.scale v) hφ₀ B B' hB',
        Canon.ClarkMorrisonWalker.formalEntry_two_eq_zero M hB', κ.entry_zero, smul_zero]
    push Not at hB'
    obtain ⟨x, hx, rfl⟩ := hB'
    rw [κ.mapEntry_lift_two M _ hφ₀ hx, κ.entry_scale κS]
  -- the two relabellings
  obtain ⟨u₁, hu₁⟩ := FormalComparison.exists_unit_relabel (κ := κ) (κ' := κ) h2
    (identityRelabelling (D.flatComposite T J ν hJ).linkCode) fun B =>
      FormalComparison.IsColouredAt.exists_unit_relabel hω _ hk hk
        (fun p => by rcases p with p | p <;> rfl) (hκ B) (hκ _)
  obtain ⟨u₃, hu₃⟩ := FormalComparison.exists_unit_relabel (κ := κS) (κ' := κ') h2 N fun B =>
    FormalComparison.IsColouredAt.exists_unit_relabel hω N hk₂ hk' (fun _ => rfl) (hκS B) (hκ' _)
  obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨γ, hγ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel N
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  refine ⟨u₁ * v * u₃, fun φ hφ s t => ?_⟩
  have hread : HasBigonReadEntries M N φ := fun s t =>
    ClarkMorrisonWalker.exists_isBigonEntry_of_isActEntry D T J ν hJ J' ν' hJ' s t
      (ClarkMorrisonWalker.isBigonMap_iff_isActEntry.1 hφ.2 s t)
  rw [ClarkMorrisonWalker.eq_readChainMap_of_isBigonEntry hκ hκS hk hk₂ hkeep hread fun s t =>
      ⟨_, hβ.2 _ _,
        ClarkMorrisonWalker.recordHom_chainEntry_bigonRead D T J ν hJ J' ν' hJ' hα hγ s t⟩]
  refine (ClarkMorrisonWalker.recordHom_chainEntry_bigonRead D T J ν hJ J' ν' hJ' hα hγ s t).trans
    ?_
  rw [ClarkMorrisonWalker.dressedBigonEntry, hentry, hu₁ _ _ Finset.image_id.symm,
    hu₃ _ _ (ClarkMorrisonWalker.stateFinset_eq_image_post D T J ν hJ J' ν' hJ' t),
    ← Canon.ClarkMorrisonWalker.dottedMap_smul]
  refine congrArg dottedMap ?_
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_mul,
    ← FormalComparison.entry_comp]
  refine congrArg₂ (· • ·) (by ring) (congrArg (κ.entry κ') ?_)
  refine Eq.trans ?_ (congrArg _ (D.codeEntry_actEntry_r2Inv T J ν hJ J' ν' hJ' hX hY t s))
  exact (Canon.LinkHomology.changeRing_entry_comp _ (changeRing_relabelEntry _ _ _ _ _ _)
    (Canon.LinkHomology.changeRing_entry_comp _
      (Canon.LinkHomology.changeRing_formalEntry_two _ M)
      (changeRing_relabelEntry _ _ _ _ _ _))).symm

end Export

end
