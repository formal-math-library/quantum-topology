/-
The disoriented maps of every reading of an elementary cobordism are its value.
-/
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourDressed
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourTwist
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RealizedWitness

/-!
# Disoriented maps see no colours

Formal maps of two readings of an elementary cobordism differ by twists at the ends.  Between
comparisons of the two pairs of colours these twists lift to units times the identity, and both
composites of disoriented maps have value one, so they are homotopic.

## Main results

* `Knot.MovieStep.IsRealizedBy.isDisorientedValue`,
  `Knot.MovieStep.IsShownBy.isDisorientedValue`.
-/

noncomputable section

open CategoryTheory Canon Canon.BarNatan Canon.LinkHomology Canon.ClarkMorrisonWalker
open Canon.VirtualTangleDiagram (ofLinkDiagram changeRingHom gaussianClass gaussianClass_comp
  gaussianClass_neg gaussianClass_eq_of_homotopy)

namespace Knot.MovieStep

attribute [local instance] Mat_.linear

/-- Lifts of unit multiples of three classes compose to the lift of a unit multiple of any class
that is, up to sign, that of the composite. -/
theorem isLiftUpToUnit_of_sandwich {D D₁ D₂ D' : Canon.LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD₁ : (ofLinkDiagram D₁).IsPlanar}
    {hD₂ : (ofLinkDiagram D₂).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {h : IsSquareZero GaussianInt gaussianUnitI D} {h₁ : IsSquareZero GaussianInt gaussianUnitI D₁}
    {h₂ : IsSquareZero GaussianInt gaussianUnitI D₂}
        {h' : IsSquareZero GaussianInt gaussianUnitI D'}
    {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
    {κ₁ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD₁}
    {κ₂ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD₂}
    {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}
    {a : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D₁).bracket ℤ hD₁}
    {b : (ofLinkDiagram D₁).bracket ℤ hD₁ ⟶ (ofLinkDiagram D₂).bracket ℤ hD₂}
    {c : (ofLinkDiagram D₂).bracket ℤ hD₂ ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    {t : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    {A : disorientedComplex D h ⟶ disorientedComplex D₁ h₁}
    {B : disorientedComplex D₁ h₁ ⟶ disorientedComplex D₂ h₂}
    {C : disorientedComplex D₂ h₂ ⟶ disorientedComplex D' h'}
    (ha : κ.IsLiftUpToUnit κ₁ (changeRingHom (Int.castRingHom GaussianInt) a) A)
    (hb : κ₁.IsLiftUpToUnit κ₂ (changeRingHom (Int.castRingHom GaussianInt) b) B)
    (hc : κ₂.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) c) C)
    (ht : Nonempty (Homotopy t (a ≫ b ≫ c)) ∨ Nonempty (Homotopy t (-(a ≫ b ≫ c)))) :
    κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) t) (A ≫ B ≫ C) := by
  obtain ⟨u, hu⟩ := isLiftUpToUnit_iff_exists_liftClass.1 ha
  obtain ⟨v, hv⟩ := isLiftUpToUnit_iff_exists_liftClass.1 hb
  obtain ⟨w, hw⟩ := isLiftUpToUnit_iff_exists_liftClass.1 hc
  have e : (HomotopyCategory.quotient _ _).map (A ≫ B ≫ C) =
      κ.liftClass κ' ((((u * v * w : GaussianIntˣ)) : GaussianInt) • gaussianClass
          (a ≫ b ≫ c)) := by
    rw [Functor.map_comp, Functor.map_comp, hu, hv, hw, FormalComparison.liftClass_comp,
      FormalComparison.liftClass_comp]
    refine congrArg (κ.liftClass κ') ?_
    rw [gaussianClass_comp, gaussianClass_comp, Units.val_mul, Units.val_mul]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [mul_comm ((w : GaussianInt) * _), mul_comm (w : GaussianInt), mul_assoc]
  refine isLiftUpToUnit_iff_exists_liftClass.2 ?_
  rcases ht with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact ⟨_, e.trans (by rw [gaussianClass_eq_of_homotopy H])⟩
  · refine ⟨-(u * v * w), e.trans ?_⟩
    rw [gaussianClass_eq_of_homotopy H, gaussianClass_neg, Units.val_neg, neg_smul, smul_neg,
      neg_neg]

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- **The disoriented maps of every reading of an elementary cobordism are its value.** -/
theorem IsRealizedBy.isDisorientedValue (h : s.IsRealizedBy F G E)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (hμ : μ.Underlies s)
    (ho : μ.HasOuterPoints) {c : _} {c' : _}
    (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c') (hcc : μ.Compat c c')
    {φ : disorientedComplex (X.1.toLinkDiagram X.2) (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex μ.source (isSquareZero _ _ _)}
    {χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex μ.target (isSquareZero _ _ _)}
    {ψ : disorientedComplex μ.target (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex (Y.1.toLinkDiagram Y.2) (isSquareZero _ _ _)}
    (hφ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsDisorientedStepMap φ)
    (hχ : μ.step.IsDisorientedStepMap χ)
    (hψ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsDisorientedStepMap ψ) :
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((HomotopyCategory.quotient _ _).map (φ ≫ χ ≫ ψ)) := by
  set hX := F.toDrawing.isPlanar_ofLinkDiagram
  set hY := G.toDrawing.isPlanar_ofLinkDiagram
  have h₁ : (ofLinkDiagram μ.source).IsPlanar :=
    (F.toDrawing.pullback (Canon.LinkDiagram.Relabelling.between
      (identityRelabelling (X.1.toLinkDiagram X.2)) μ.pre)).isPlanar_ofLinkDiagram
  have h₂ : (ofLinkDiagram μ.target).IsPlanar :=
    (G.toDrawing.pullback μ.post).isPlanar_ofLinkDiagram
  obtain ⟨φ₀, hφ₀⟩ := (Canon.LinkHomology.MovieStep.relabel μ.pre).exists_isFormalStepMap ℤ hX h₁
  obtain ⟨χ₀, hχ₀⟩ := μ.step.exists_isFormalStepMap ℤ h₁ h₂
  obtain ⟨ψ₀, hψ₀⟩ := (Canon.LinkHomology.MovieStep.relabel μ.post).exists_isFormalStepMap ℤ h₂ hY
  obtain ⟨ν, hoν, ⟨v, hcν, ⟨_, _, φ₁, χ₁, ψ₁, hφ₁, hχ₁, hψ₁, rfl⟩, hEv⟩, φ', χ', ψ', hφ', hχ',
    hψ', hval⟩ := h.exists_hasBothValues
  obtain ⟨v', hEv', hg⟩ := _root_.BarNatan.hasTwistedValue_of_isRealizedBy s F G E h μ
    ((toKobUpToSign ℤ).map (φ₀ ≫ χ₀ ≫ ψ₀)) c c' hc hc' hμ ho hcc
    ⟨h₁, h₂, φ₀, χ₀, ψ₀, hφ₀, hχ₀, hψ₀, rfl⟩
  rw [hEv'.eq hEv] at hg
  have hf := F.isLeftColouring_leftColour
  have hf' := G.isLeftColouring_leftColour
  obtain ⟨κ, hκ⟩ := exists_isComparisonAt hX hc.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := exists_isComparisonAt hY hc'.isCanonicalColour
  obtain ⟨κf, hκf⟩ := exists_isComparisonAt hX hf.isCanonicalColour
  obtain ⟨κg, hκg⟩ := exists_isComparisonAt hY hf'.isCanonicalColour
  obtain ⟨hlμ, honeμ⟩ := μ.isLiftUpToUnit_and_hasValueOne hc hc' hcc ho hκ hκ' hφ hχ hψ
    hφ₀ hχ₀ hψ₀
  obtain ⟨hlν, honeν⟩ := ν.isLiftUpToUnit_and_hasValueOne hf hf' hcν hoν hκf hκg hφ' hχ' hψ'
    hφ₁ hχ₁ hψ₁
  have hl := FormalComparison.isLiftUpToUnit_twistHom_id
    (h := isSquareZero GaussianInt gaussianUnitI (X.1.toLinkDiagram X.2))
    (hc.isPieceLabelling hf) hκ.isColouredAt hκf.isColouredAt
  have hl' : κg.IsLiftUpToUnit κ'
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hY _ (hc'.isPieceLabelling hf')))
      (𝟙 (disorientedComplex (Y.1.toLinkDiagram Y.2)
        (isSquareZero GaussianInt gaussianUnitI _))) := by
    convert FormalComparison.isLiftUpToUnit_twistHom_id
      (h := isSquareZero GaussianInt gaussianUnitI (Y.1.toLinkDiagram Y.2))
      (hf'.isPieceLabelling hc') hκg.isColouredAt hκ'.isColouredAt using 4
    exact Bool.xor_comm _ _
  have hlν' := isLiftUpToUnit_of_sandwich hl hlν hl' (t := φ₀ ≫ χ₀ ≫ ψ₀)
    (homotopic_of_toKobUpToSign_map_eq (hg.trans (by
      rw [colourTwist, colourTwist, ← Functor.map_comp, ← Functor.map_comp])))
  rw [Category.id_comp, Category.comp_id] at hlν'
  have : IsEmpty (disorientedSmoothing _ (hc.isCanonicalColour.colourCycle hX).index.1).Mark :=
    isEmpty_mark_orientedLayer
  have : IsEmpty (disorientedSmoothing _ (hc'.isCanonicalColour.colourCycle hY).index.1).Mark :=
    isEmpty_mark_orientedLayer
  rwa [FormalComparison.quotient_map_eq_liftClass_normalised_of_value
      (a := hc.isCanonicalColour.colourCycle hX) (a' := hc'.isCanonicalColour.colourCycle hY)
      hκ.isTwistedAt hκ'.isTwistedAt hlν' honeν,
    ← FormalComparison.quotient_map_eq_liftClass_normalised_of_value
      (a := hc.isCanonicalColour.colourCycle hX) (a' := hc'.isCanonicalColour.colourCycle hY)
      hκ.isTwistedAt hκ'.isTwistedAt hlμ honeμ] at hval

/-- **The disoriented maps of every reading of a step that a cobordism shows are its value.** -/
theorem IsShownBy.isDisorientedValue (h : s.IsShownBy F G E)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (hμ : μ.Underlies s)
    (ho : μ.HasOuterPoints) {c : _} {c' : _}
    (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c') (hcc : μ.Compat c c')
    {φ : disorientedComplex (X.1.toLinkDiagram X.2) (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex μ.source (isSquareZero _ _ _)}
    {χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex μ.target (isSquareZero _ _ _)}
    {ψ : disorientedComplex μ.target (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex (Y.1.toLinkDiagram Y.2) (isSquareZero _ _ _)}
    (hφ : (Canon.LinkHomology.MovieStep.relabel μ.pre).IsDisorientedStepMap φ)
    (hχ : μ.step.IsDisorientedStepMap χ)
    (hψ : (Canon.LinkHomology.MovieStep.relabel μ.post).IsDisorientedStepMap ψ) :
    E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((HomotopyCategory.quotient _ _).map (φ ≫ χ ≫ ψ)) := by
  obtain ⟨F', G', I, E', I', hI, hE, hI', hiso⟩ := h
  exact isDisorientedValue_of_planar hI hI' hiso
    (IsRealizedBy.isDisorientedValue hE μ hμ ho hc hc' hcc hφ hχ hψ)

end Knot.MovieStep

end
