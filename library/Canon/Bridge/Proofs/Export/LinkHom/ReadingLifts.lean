/-
Maps read by a step of the codes, as lifts of the map of the step with value one.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourDressed
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.Bridge.Proofs.Export.LinkHom.ColourEntries
import Canon.Bridge.Proofs.Export.LinkHom.LiftEntries
import Canon.Bridge.Proofs.Export.LinkHom.TwistedToOlder

/-!
# Read maps as lifts of value one

If a step of a movie is read on the codes by a dressed step whose formal maps give, up to sign
and homotopy, the map of the step, then at left colourings agreeing away from it every map read
by that dressed step is homotopic to the lift of the map of the step by the inverse of its value
between the colour cycles.

## Main result

* `Export.exists_unit_lift_of_isReadMap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep)
open Canon.BarNatan (toKobUpToSign)
open Canon.ClarkMorrisonWalker (plainFunctor gaussianUnitI IsComparisonAt)
open Canon.LinkHomology (DressedStep)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

attribute [local instance] DisorientedSmoothing.circleFintype
  DisorientedSmoothing.sourceFintype DisorientedSmoothing.sinkFintype

namespace Export

variable {X Y : OrientedTangleDiagram []}

/-- The map of a step, read on the codes, has the entries of the step read there. -/
theorem codeMap_map_apply (σ : MovieStep X Y) (so : LinearOrder (Fin X.numCrossings → Bool))
    (so' : LinearOrder (Fin Y.numCrossings → Bool)) (hX : X.linkTangle.IsPlanar)
    (hY : Y.linkTangle.IsPlanar) (r : ℤ) (s : X.State) (t : Y.State) (hs ht) :
    (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so')).f r
        (⟨X.stateSet s, hs⟩ : X.linkTangle.Layer r) (⟨Y.stateSet t, ht⟩ : Y.linkTangle.Layer r) =
      OrientedTangleDiagram.codeEntry hX hY (σ.entry s t) := by
  obtain ⟨a, ha⟩ := (X.columnEquiv so r).surjective ⟨X.stateSet s, hs⟩
  obtain ⟨b, hb⟩ := (Y.columnEquiv so' r).surjective ⟨Y.stateSet t, ht⟩
  obtain rfl : BarNatan.cubeVertex so X.numNegative r a = s :=
    X.toCode.1.stateFinset.injective (congrArg Subtype.val ha)
  obtain rfl : BarNatan.cubeVertex so' Y.numNegative r b = t :=
    Y.toCode.1.stateFinset.injective (congrArg Subtype.val hb)
  refine (OrientedTangleDiagram.codeMap_f hX hY (σ.map so so') r a b).trans ?_
  refine congrArg (OrientedTangleDiagram.codeEntry hX hY) ?_
  have key : ∀ {M N : Mat_ (BarNatan.Cob3l 0)} (f : M ⟶ N) (h : M = M) (h' : N = N) (i : M.ι)
      (j : N.ι), (eqToHom h ≫ f ≫ eqToHom h') i j = f i j := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrFun (congrFun (BarNatan.bracketMap_hom_f X Y so so' σ.entry
    σ.isChainMap_entry r) a) b).trans
    (key (M := BarNatan.cubeObj (fun t => BarNatan.Cob3l.of (X.smoothing t)) so X.numNegative r)
      (N := BarNatan.cubeObj (fun t => BarNatan.Cob3l.of (Y.smoothing t)) so' Y.numNegative r)
      (BarNatan.cubeMatrix σ.entry so X.numNegative r so' Y.numNegative r) rfl rfl a b)

/-- **A map read by a step of the codes is homotopic to a lift with value one.** -/
theorem exists_unit_lift_of_isReadMap {σ : MovieStep X Y}
    {so : LinearOrder (Fin X.numCrossings → Bool)} {so' : LinearOrder (Fin Y.numCrossings → Bool)}
    {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    {k : Canon.LinkHomology.PointColouring X.linkCode}
    {k' : Canon.LinkHomology.PointColouring Y.linkCode}
    (hl : X.linkCode.IsLeftColouring k) (hl' : Y.linkCode.IsLeftColouring k')
    {κ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.linkCode) (plainFunctor GaussianInt gaussianUnitI) hX}
    {κ' : Canon.ClarkMorrisonWalker.FormalComparison (D := Y.linkCode) (plainFunctor GaussianInt gaussianUnitI) hY}
    (hκ : IsComparisonAt hl.isCanonicalColour κ) (hκ' : IsComparisonAt hl'.isCanonicalColour κ')
    (μ : DressedStep X.linkCode Y.linkCode) (ho : μ.HasOuterPoints) (hc : μ.Compat k k')
    (hg : μ.IsKobMap hX hY
      ((toKobUpToSign ℤ).map (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so'))))
    {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    (hφ : IsReadMap μ φ) :
    ∃ (u : GaussianIntˣ)
      (Φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y),
      (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map Φ ∧
        (∀ s t, Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s →
          chainEntry Φ s t = (u : GaussianInt) • ((stateComparisonIso X κ s).inv ≫
            (LinkHom.seamlessCob GaussianInt gaussianUnitI).map (σ.entry s t) ≫
              (stateComparisonIso Y κ' t).hom)) ∧
        (u : GaussianInt) * Canon.BarNatan.colourPairing
          (hl.isCanonicalColour.colourCycle hX) (hl'.isCanonicalColour.colourCycle hY)
          (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so')) = 1 := by
  obtain ⟨h₁, h₂, φ₀, χ₀, ψ₀, hφ₀, hχ₀, hψ₀, hg⟩ := hg
  obtain ⟨a, b, c, ha, hb, hc', rfl⟩ := hφ
  set f := OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so') with hf
  have hn := (BarNatan.toKobUpToSign_map_eq_iff _ _).1 hg
  obtain ⟨hlift, hone⟩ := μ.isLiftUpToUnit_and_hasValueOne hl hl' hc ho hκ hκ' ha hb hc' hφ₀ hχ₀
    hψ₀
  obtain ⟨v, hv⟩ := Canon.ClarkMorrisonWalker.isLiftUpToUnit_iff_exists_liftClass.1 hlift
  obtain ⟨w, hw⟩ : ∃ w : GaussianIntˣ, (HomotopyCategory.quotient _ _).map (a ≫ b ≫ c) =
      κ.liftClass κ' ((w : GaussianInt) • Canon.VirtualTangleDiagram.gaussianClass f) := by
    rcases hn with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
    · exact ⟨v, hv.trans (congrArg (fun z => κ.liftClass κ' ((v : GaussianInt) • z))
        (Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy H).symm)⟩
    · refine ⟨-v, hv.trans (congrArg (fun z => κ.liftClass κ' z) ?_)⟩
      rw [Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy H,
        Canon.VirtualTangleDiagram.gaussianClass_neg, Units.val_neg, neg_smul, smul_neg, neg_neg]
  obtain ⟨Φ, hΦ⟩ := exists_chainEntry_eq_smul_conj κ κ' (w : GaussianInt) f σ.entry
    (codeMap_map_apply σ so so' hX hY)
  refine ⟨w, Φ, ?_, hΦ, ?_⟩
  · refine Eq.trans ?_ (quotient_map_eq_readClass_liftClass κ κ' (w : GaussianInt) f σ.entry
      (codeMap_map_apply σ so so' hX hY) hΦ).symm
    exact (Diagram.PD.readClass_quotient_map _).symm.trans
      (congrArg (fun z => Diagram.PD.readClass (R := GaussianInt) (ω := gaussianI)
        (o := X.toCode.2) (o' := Y.toCode.2) z) hw)
  · rw [Canon.VirtualTangleDiagram.gaussianClass, ← Functor.map_smul,
      Canon.ClarkMorrisonWalker.FormalComparison.liftClass_quotient_map,
      Canon.ClarkMorrisonWalker.FormalComparison.lift_smul] at hw
    have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode
      (hl.isCanonicalColour.colourCycle hX).index.1).Mark :=
      Canon.ClarkMorrisonWalker.isEmpty_mark_orientedLayer
    have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing Y.linkCode
      (hl'.isCanonicalColour.colourCycle hY).index.1).Mark :=
      Canon.ClarkMorrisonWalker.isEmpty_mark_orientedLayer
    have e := ((Canon.ClarkMorrisonWalker.FormalComparison.homColour_eq_of_homotopy (a := hl.isCanonicalColour.colourCycle hX)
      (a' := hl'.isCanonicalColour.colourCycle hY) hκ.isTwistedAt hκ'.isTwistedAt
      (HomotopyCategory.homotopyOfEq _ _ hw)).symm.trans hone)
    rw [Canon.ClarkMorrisonWalker.FormalComparison.homColour_lift_comp_scalarMap (a := hl.isCanonicalColour.colourCycle hX)
      (a' := hl'.isCanonicalColour.colourCycle hY) hκ.isTwistedAt hκ'.isTwistedAt] at e
    exact GaussianInt.toComplex_inj.1 (e.trans (map_one GaussianInt.toComplex).symm)

end Export

end
