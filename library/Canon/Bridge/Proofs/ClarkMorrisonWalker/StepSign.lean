/-
The sign of the integral value of a single step.
-/
import Canon.Bridge.Proofs.BarNatan.FrameColour
import Canon.Bridge.Proofs.ClarkMorrisonWalker.IntegralValue
import Canon.Bridge.Proofs.Export.LinkHom.ColourValuePairing
import Canon.Bridge.Proofs.Export.LinkHom.MovieEntries

/-!
# The integral value of a step

The disoriented maps of a reading of a step have value one at the first colours.  So the sign of
the integral value of a step is fixed by the value of its map at the winding colours of the frames
and by the phases of the two ends, whether or not the map on homology vanishes.

## Main results

* `ClarkMorrisonWalker.exists_isIntegralValue_stepSign`;
* `ClarkMorrisonWalker.stepPairing_eq_colourValue`: the value by the colours of the records.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open BarNatan (OrientedTangleDiagram Movie MovieStep khovanovTQFT GradedModuleCatB komToUndotted)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI scalarMap)
open Canon.LinkHomology (windingCycle)
open Canon.VirtualTangleDiagram (ofLinkDiagram changeRingHom gaussianClass)

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {X Y : OrientedTangleDiagram []}

/-- The value of the map of a step between the winding colours at the oriented resolutions. -/
def stepPairing (σ : MovieStep X Y) (F : Knot.Frame X.toCode) (G : Knot.Frame Y.toCode) :
    GaussianInt :=
  Canon.BarNatan.colourPairing (windingCycle F.drawnDiagram) (windingCycle G.drawnDiagram)
    (Export.drawnMovieMap so ((Movie.nil X).snoc σ) F G)

variable {so} {σ : MovieStep X Y} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {S : Knot.LinkCobordism F.link G.link}

/-- **The integral value of a shown step** is the map of the step with the sign that makes its
value at the winding colours the quotient of the phases of the two ends. -/
theorem exists_isIntegralValue_stepSign (hσ : σ.toKnot.IsShownBy F G S) :
    ∃ ε : ℤˣ,
      IsIntegralValue so F G S (fun r => (ε : ℤ) •
        (((Movie.nil X).snoc σ).homologyMap
          (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r).hom) ∧
      ((ε : ℤ) : GaussianInt) * stepPairing so σ F G * recordPhase X F = recordPhase Y G := by
  have hread : ∀ {A B : OrientedTangleDiagram []} (τ : MovieStep A B), HasStepReading τ :=
    hasStepReading_of_thirdMove hasMoveStepReading_r3
  have hcomp := Canon.ClarkMorrisonWalker.exists_drawnComparison.choose_spec
  set m := (Movie.nil X).snoc σ
  have hm : m.toKnot.Represents F [] G S := (Knot.Movie.represents_single _ F [] G S).2 ⟨rfl, hσ⟩
  -- the reading has value one
  obtain ⟨μ, hu, ho, hc, -, -⟩ := hread σ F.toDrawing.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram
  have h₁ : (ofLinkDiagram μ.source).IsPlanar :=
    (F.toDrawing.pullback (Canon.LinkDiagram.Relabelling.between
      (Canon.LinkHomology.identityRelabelling X.linkCode) μ.pre)).isPlanar_ofLinkDiagram
  have h₂ : (ofLinkDiagram μ.target).IsPlanar :=
    (G.toDrawing.pullback μ.post).isPlanar_ofLinkDiagram
  obtain ⟨a, b, c, ha, hb, hc'⟩ := μ.exists_disorientedMaps h₁ h₂
    X.isLeftColouring_leftColour Y.isLeftColouring_leftColour hc ho
  obtain ⟨κX, hκX⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt
    F.toDrawing.isPlanar_ofLinkDiagram X.isLeftColouring_leftColour.isCanonicalColour
  obtain ⟨κY, hκY⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt
    G.toDrawing.isPlanar_ofLinkDiagram Y.isLeftColouring_leftColour.isCanonicalColour
  obtain ⟨φ₀, hφ₀⟩ := (Canon.LinkHomology.MovieStep.relabel μ.pre).exists_isFormalStepMap ℤ
    F.toDrawing.isPlanar_ofLinkDiagram h₁
  obtain ⟨χ₀, hχ₀⟩ := μ.step.exists_isFormalStepMap ℤ h₁ h₂
  obtain ⟨ψ₀, hψ₀⟩ := (Canon.LinkHomology.MovieStep.relabel μ.post).exists_isFormalStepMap ℤ h₂
    G.toDrawing.isPlanar_ofLinkDiagram
  obtain ⟨-, hone⟩ := μ.isLiftUpToUnit_and_hasValueOne X.isLeftColouring_leftColour
    Y.isLeftColouring_leftColour hc ho hκX hκY ha hb hc' hφ₀ hχ₀ hψ₀
  have hΦ := hσ.isDisorientedValue μ hu ho X.isLeftColouring_leftColour
    Y.isLeftColouring_leftColour hc ha hb hc'
  -- it is the lift of a multiple of the map of the step
  obtain ⟨g, ⟨T, M, ψ, hT, hψ, rfl⟩, he⟩ :=
    (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).movie m F [] G S hm
  obtain ⟨φ', hφ'⟩ := Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_proved.1
    F.drawnDiagram G.drawnDiagram T M
  obtain ⟨ψ', z, hψ', hz, hzw, hlift⟩ := M.exists_gaussianClass_liftClass
    Canon.LinkHomology.windingCycle comparison
    (Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep hcomp
      (Canon.ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne hcomp))
    (fun _ _ _ ⟨_, _, _, _, _, hab, hsub, hA, hB, hswept⟩ _ h =>
      hswept.isUnit_colourPairing hab hsub hA hB h) subset_rfl hφ'
  obtain ⟨H⟩ := hψ'.nonempty_homotopy hψ
  rw [← hΦ.eq ⟨T, M, φ', hT, hφ', rfl⟩,
    Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy H] at hlift
  replace he : (Canon.BarNatan.toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (BarNatan.twistedIso so X F).hom ≫ (Canon.BarNatan.toKobUpToSign ℤ).map ψ ≫
        (BarNatan.twistedIso so Y G).inv := he
  rw [← toKobUpToSign_frameIso_hom, ← toKobUpToSign_frameIso_inv, ← Functor.map_comp,
    ← Functor.map_comp] at he
  set dm := Export.drawnMovieMap so m F G with hdm
  obtain ⟨w, hw, hww, hclass⟩ : ∃ w : GaussianInt, IsUnit w ∧
      w ∈ Canon.BarNatan.phaseSpan ((windingCycle F.drawnDiagram).weight +
        (windingCycle G.drawnDiagram).weight) ∧
      (HomotopyCategory.quotient _ _).map (a ≫ b ≫ c) =
        (comparison F.drawnDiagram).liftClass (comparison G.drawnDiagram)
          (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (w • gaussianClass dm) := by
    rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 he with ⟨⟨Hσ⟩⟩ | ⟨⟨Hσ⟩⟩
    · have Hψ : Homotopy dm ψ :=
        (Homotopy.ofEq (show _ = _ from (Category.assoc _ _ _).symm)).trans
          (((Hσ.compLeft (frameIso X F so).inv).compRight (frameIso Y G so).hom).trans
            (Homotopy.ofEq (show _ = ψ by simp)))
      exact ⟨z, hz, hzw, by
        rw [Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy Hψ]; exact hlift⟩
    · have Hψ : Homotopy dm (-ψ) :=
        (Homotopy.ofEq (show _ = _ from (Category.assoc _ _ _).symm)).trans
          (((Hσ.compLeft (frameIso X F so).inv).compRight (frameIso Y G so).hom).trans
            (Homotopy.ofEq (show _ = -ψ by simp)))
      refine ⟨-z, hz.neg, neg_mem hzw, ?_⟩
      rw [Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy Hψ,
        Canon.VirtualTangleDiagram.gaussianClass_neg, neg_smul, smul_neg, neg_neg]
      exact hlift
  -- so the multiple inverts the pairing
  have hclass' := hclass
  rw [gaussianClass, ← Functor.map_smul, FormalComparison.liftClass_quotient_map,
    FormalComparison.lift_smul] at hclass'
  have hval : w * stepPairing so σ F G = 1 := by
    have Hv := HomotopyCategory.homotopyOfEq _ _ hclass'
    have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing F.drawnDiagram.diagram
      (windingCycle F.drawnDiagram).index.1).Mark :=
      Canon.ClarkMorrisonWalker.isEmpty_mark_orientedLayer
    have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing G.drawnDiagram.diagram
      (windingCycle G.drawnDiagram).index.1).Mark :=
      Canon.ClarkMorrisonWalker.isEmpty_mark_orientedLayer
    exact (injective_iff_map_eq_zero GaussianInt.toComplex).mpr
      (fun z hz => GaussianInt.toComplex_eq_zero.1 hz)
      (((comparison F.drawnDiagram).homColour_lift_comp_scalarMap
          (a := windingCycle F.drawnDiagram) (a' := windingCycle G.drawnDiagram)
          (hcomp F.drawnDiagram).2 (hcomp G.drawnDiagram).2 dm w).symm.trans
        ((((comparison F.drawnDiagram).homColour_eq_of_homotopy
          (a := windingCycle F.drawnDiagram) (a' := windingCycle G.drawnDiagram)
          (hcomp F.drawnDiagram).2 (hcomp G.drawnDiagram).2 Hv).symm.trans hone).trans
            (map_one GaussianInt.toComplex).symm))
  obtain ⟨η, hη, hwη⟩ := Canon.BarNatan.exists_sign_of_mem_phaseSpan hww hw
  obtain ⟨η, rfl⟩ : ∃ η' : ℤˣ, (η' : ℤ) = η := by
    rcases hη with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  have hphase : w * (recordPhase Y G : GaussianInt) =
      ((η : ℤ) : GaussianInt) * (recordPhase X F : GaussianInt) := by
    simpa only [recordPhase, Units.val_pow_eq_pow_val] using hwη
  refine ⟨η, ⟨_, hΦ, fun r x => ?_⟩, ?_⟩
  · obtain ⟨t, rfl⟩ := (tensorHomologyEquiv so comparison X F r).surjective x
    have hfm : (frameIso X F so).hom ≫ dm ≫ (frameIso Y G so).inv =
        komToUndotted.map (m.map so) := by
      rw [hdm, Export.drawnMovieMap]
      simp
    have key : ((khHomologyFunctor GaussianInt gaussianI r).map
        (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2)
          ((HomotopyCategory.quotient _ _).map (a ≫ b ≫ c)))).hom
        (tensorHomologyEquiv so comparison X F r t) =
        w • tensorHomologyEquiv so comparison Y G r
          ((khovanovValueMap r (m.map so)).hom.baseChange GaussianInt t) := by
      refine (congrArg (fun Φ => ((khHomologyFunctor GaussianInt gaussianI r).map
        (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ)).hom
          (tensorHomologyEquiv so comparison X F r t)) hclass').trans ?_
      refine (congrArg (fun Ψ => ((khHomologyFunctor GaussianInt gaussianI r).map Ψ).hom
        (tensorHomologyEquiv so comparison X F r t))
        (Diagram.PD.readClass_quotient_map _)).trans ?_
      have hhom := congrArg (fun χ => HomologicalComplex.homologyMap χ r)
        (recordChainsIso_comp_readChainMap (F := F) (G := G)
          (comparison F.drawnDiagram) (comparison G.drawnDiagram) so dm w)
      simp only [HomologicalComplex.homologyMap_comp, hfm] at hhom
      refine (congr($(hhom).hom (plainHomologyEquiv (recordBracket X so) r t))).trans ?_
      refine (homologyMap_smul_apply w _ r _).trans ?_
      rw [HomologicalComplex.homologyMap_comp]
      exact congrArg (w • HomologicalComplex.homologyMap
        (recordChainsIso Y G so (comparison G.drawnDiagram)).hom r ·)
        (homologyMap_plainHomologyEquiv (m.map so) r t)
    show recordHomologyEquiv so comparison Y G r _ =
      (((η : ℤ) • (khovanovValueMap r (m.map so)).hom).baseChange GaussianInt)
        (recordHomologyEquiv so comparison X F r (tensorHomologyEquiv so comparison X F r t))
    refine (congrArg _ key).trans ?_
    simp only [recordHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      map_smul]
    rw [baseChange_zsmul_apply]
    show _ • ((recordPhase Y G : GaussianInt) • _) =
      _ • ((khovanovValueMap r (m.map so)).hom.baseChange GaussianInt)
        ((recordPhase X F : GaussianInt) • t)
    rw [map_smul, ← Int.cast_smul_eq_zsmul GaussianInt, smul_smul, smul_smul, hphase]
  · linear_combination (recordPhase Y G : GaussianInt) * hval - stepPairing so σ F G * hphase

/-- Equal colours have equal colour cycles. -/
private theorem colourCycle_congr {D : Canon.LinkDiagram} {B : (ofLinkDiagram D).Layer 0}
    {k k' : Canon.LinkHomology.PointColouring D} (e : k = k')
    (hk : Canon.LinkHomology.IsCanonicalColour D B.1 k)
    (hk' : Canon.LinkHomology.IsCanonicalColour D B.1 k') {h : (ofLinkDiagram D).IsPlanar} :
    hk.colourCycle h = hk'.colourCycle h := by
  subst e; rfl

/-- Between frames that show the records the value of the map of a step is that of its entry
between the oriented states, at the colours on the left in the records. -/
theorem stepPairing_eq_colourValue (hX : X.IsPlaneRecord F) (hY : Y.IsPlaneRecord G)
    (x : ∀ (s : X.State) (t : Y.State),
      BarNatan.Cob3l.of (X.smoothing s) ⟶ BarNatan.Cob3l.of (Y.smoothing t))
    (hx : ∀ r a b, (((Movie.nil X).snoc σ).map so).hom.f r a b =
      x (BarNatan.cubeVertex (so X) X.numNegative r a)
        (BarNatan.cubeVertex (so Y) Y.numNegative r b))
    (z : BarNatan.Cob3.freeOf (X.smoothing (X.toCode.1.orientedState X.toCode.2)) ⟶
      BarNatan.Cob3.freeOf (Y.smoothing (Y.toCode.1.orientedState Y.toCode.2)))
    (hz : (BarNatan.Cob3l.quotient 0).map z =
      x (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2)) :
    stepPairing so σ F G = Export.colourValue
      (Export.loopColour X (X.toCode.1.orientedState X.toCode.2)
        (X.leftColour ∘ (codePoint X).symm))
      (Export.loopColour Y (Y.toCode.1.orientedState Y.toCode.2)
        (Y.leftColour ∘ (codePoint Y).symm)) z := by
  have eX : (fun p => (X.leftColour ∘ (codePoint X).symm) (codePoint X p)) =
      Canon.LinkHomology.windingColour F.drawnDiagram := by
    funext p
    exact (congrArg X.leftColour ((codePoint X).symm_apply_apply p)).trans
      (congrFun hX.leftColour_eq p)
  have eY : (fun p => (Y.leftColour ∘ (codePoint Y).symm) (codePoint Y p)) =
      Canon.LinkHomology.windingColour G.drawnDiagram := by
    funext p
    exact (congrArg Y.leftColour ((codePoint Y).symm_apply_apply p)).trans
      (congrFun hY.leftColour_eq p)
  refine Eq.trans ?_ (Export.colourValue_eq_colourPairing
    (hX := F.toDrawing.isPlanar_ofLinkDiagram) (hY := G.toDrawing.isPlanar_ofLinkDiagram)
    (eX ▸ Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram)
    (eY ▸ Canon.LinkHomology.isCanonicalColour_windingColour G.drawnDiagram)
    (OrientedTangleDiagram.codeMap F.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram (so X) (so Y) (((Movie.nil X).snoc σ).map so)) z
    fun hs ht => ?_).symm
  · rw [stepPairing,
      Export.drawnMovieMap_eq_codeMap so _ hX.leftColour_eq hY.leftColour_eq]
    congr 2
    · exact colourCycle_congr eX.symm _ _
    · exact colourCycle_congr eY.symm _ _
  · obtain ⟨a, ha⟩ := (X.columnEquiv (so X) 0).surjective ⟨_, hs⟩
    obtain ⟨b, hb⟩ := (Y.columnEquiv (so Y) 0).surjective ⟨_, ht⟩
    have ea : BarNatan.cubeVertex (so X) X.numNegative 0 a =
        X.toCode.1.orientedState X.toCode.2 :=
      X.toCode.1.stateFinset.injective (congrArg Subtype.val ha)
    have eb : BarNatan.cubeVertex (so Y) Y.numNegative 0 b =
        Y.toCode.1.orientedState Y.toCode.2 :=
      Y.toCode.1.stateFinset.injective (congrArg Subtype.val hb)
    revert hs ht z
    rw [← ea, ← eb]
    intro z hz hs ht ha hb
    rw [hz, ← hx 0 a b]
    exact OrientedTangleDiagram.codeMap_f F.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram (((Movie.nil X).snoc σ).map so) 0 a b

end ClarkMorrisonWalker

end
