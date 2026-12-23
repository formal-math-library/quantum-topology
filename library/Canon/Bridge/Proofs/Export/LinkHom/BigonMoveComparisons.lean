/-
The maps that create a bigon between any two coloured comparisons.
-/
import Canon.Bridge.Proofs.Export.LinkHom.BigonKeeps
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveRing
import Canon.Bridge.Proofs.Export.LinkHom.ComparisonUnits

/-!
# The maps that create a bigon between coloured comparisons

Over a commutative ring with a square root of minus one, coloured comparisons differ from those
read from the Gaussian integers by one unit, so every map that creates a bigon is one unit times
what any coloured comparisons make of Bar-Natan's map.

## Main result

* `Export.exists_unit_chainEntry_bigonMap_of_isColouredAt`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

open CategoryTheory ClarkMorrisonWalker BarNatan
open BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (bigon parallel)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI dottedMap)
open Canon.LinkHomology (PointColouring IsCanonicalColour)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- One unit between two comparisons of a code is one unit between their isomorphisms at the
states. -/
theorem stateComparisonIso_hom_eq {X : OrientedTangleDiagram []} {hD : X.linkTangle.IsPlanar}
    {κ κ' : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD}
    {u : Rˣ} (h : ∀ B, (κ'.iso B).hom = (u : R) • (κ.iso B).hom) (s : X.State) :
    (stateComparisonIso X κ' s).hom = (u : R) • (stateComparisonIso X κ s).hom ∧
      (stateComparisonIso X κ' s).inv = ((u⁻¹ : Rˣ) : R) • (stateComparisonIso X κ s).inv := by
  have hh : (stateComparisonIso X κ' s).hom = (u : R) • (stateComparisonIso X κ s).hom := by
    show stateComparisonHom X κ' s = (u : R) • stateComparisonHom X κ s
    unfold stateComparisonHom
    rw [h, Linear.comp_smul, Canon.ClarkMorrisonWalker.dottedMap_smul, map_smul]
  refine ⟨hh, ?_⟩
  refine ((stateComparisonIso X κ' s).cancel_iso_hom_left _ _).1 ?_
  rw [Iso.hom_inv_id, hh, Linear.comp_smul, Linear.smul_comp, smul_smul, Iso.hom_inv_id,
    Units.inv_mul, one_smul]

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

/-- **Every map that creates a bigon is one unit times what coloured comparisons make of the
formal move**, if their colours agree along the joins of the move. -/
theorem exists_unit_chainEntry_bigonMap_of_isColouredAt (hω : (ω : R) ^ 2 = -1)
    {hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar}
    {hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar}
    {k : PointColouring (D.flatComposite T J ν hJ).linkCode}
    {k' : PointColouring (D.bigonComposite T J' ν' hJ').linkCode}
    (hk : IsCanonicalColour _
      (Finset.univ.filter fun i => (D.flatComposite T J ν hJ).linkCode.isPositive i = false) k)
    (hk' : IsCanonicalColour _
      (Finset.univ.filter fun i => (D.bigonComposite T J' ν' hJ').linkCode.isPositive i = false) k')
    (hjoin : ∀ P Q, bigonActJoin D T J ν hJ J' ν' hJ' (Sum.inl P) (Sum.inr Q) → k' Q = k P)
    (κ : FormalComparison (plainFunctor R ω) hY) (κ' : FormalComparison (plainFunctor R ω) hX)
    (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B) :
    ∃ u : Rˣ, ∀ φ : recordComplex R ω (D.flatComposite T J ν hJ) ⟶
        recordComplex R ω (D.bigonComposite T J' ν' hJ'),
      IsStepMap (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ') φ →
      ∀ s t, chainEntry φ s t = (u : R) •
        ((stateComparisonIso _ κ s).inv ≫
          (LinkHom.seamlessCob R ω).map
            (D.actEntry (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' s t) ≫
          (stateComparisonIso _ κ' t).hom) := by
  obtain ⟨g, hg⟩ := exists_ringHom_gaussianI ω hω
  obtain ⟨κ₀, hκ₀⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hY hk
  obtain ⟨κ₀', hκ₀'⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hX hk'
  obtain ⟨v, hv⟩ := exists_unit_chainEntry_bigonMap D T J ν hJ J' ν' hJ' hg hk hk'
    (keepsColours_of_bigonActJoin D T J ν hJ J' ν' hJ' hk hk' hjoin)
    hκ₀.isColouredAt hκ₀'.isColouredAt
  obtain ⟨κ₁, hκ₁, e₁⟩ := exists_formalComparison_baseChange _ hω hg hk κ₀ hκ₀.isColouredAt
  obtain ⟨κ₁', hκ₁', e₁'⟩ := exists_formalComparison_baseChange _ hω hg hk' κ₀' hκ₀'.isColouredAt
  obtain ⟨p, hp⟩ := exists_unit_iso_hom_eq hω hκ hκ₁
  obtain ⟨p', hp'⟩ := exists_unit_iso_hom_eq hω hκ' hκ₁'
  refine ⟨v * p⁻¹ * p', fun φ hφ s t => ?_⟩
  rw [hv φ hφ s t, ← e₁ s, ← e₁' t, (stateComparisonIso_hom_eq hp s).2,
    (stateComparisonIso_hom_eq hp' t).1]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_mul]
  congr 1
  ring

end Export

end
