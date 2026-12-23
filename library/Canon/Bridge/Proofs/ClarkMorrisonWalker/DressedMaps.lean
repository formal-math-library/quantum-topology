/-
The disoriented maps of a dressed step exist.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourDressed
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MoveExistence

/-!
# The disoriented maps of dressed steps exist

Left colourings that agree away from a dressed step are kept by its middle step.  At such colours
a Reidemeister move has disoriented maps, and relabellings, births, deaths and saddles have them
anyway.

## Main result

* `Canon.LinkHomology.DressedStep.exists_disorientedMaps`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open ClarkMorrisonWalker UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- A Reidemeister move that keeps left colourings has a disoriented map and an inverse map. -/
theorem ReidemeisterMove.exists_disorientedMaps (m : ReidemeisterMove D D')
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar) {k : PointColouring D}
    {k' : PointColouring D'} (hk : D.IsLeftColouring k) (hk' : D'.IsLeftColouring k')
    (hkeep : m.KeepsColours k k') (h : IsSquareZero GaussianInt gaussianUnitI D)
    (h' : IsSquareZero GaussianInt gaussianUnitI D') :
    (∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h', m.IsDisorientedMoveMap φ) ∧
      ∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        m.IsDisorientedInverseMoveMap ψ := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨κ, hκ⟩ := exists_isComparisonAt hD hk.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := exists_isComparisonAt hD' hk'.isCanonicalColour
  cases m with
  | one M =>
    obtain ⟨φ, hφ, -, ⟨ψ, hψ, -⟩, -⟩ := exists_moveMap_one_of_isColouredAt M (h := h)
      hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour hkeep
    exact ⟨⟨φ, hφ⟩, ψ, hψ⟩
  | two M =>
    obtain ⟨φ, hφ, -, ⟨ψ, hψ, -⟩, -⟩ := exists_moveMap_two_of_isColouredAt M (h := h)
      h2 hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour hkeep
    exact ⟨⟨φ, hφ⟩, ψ, hψ⟩
  | three M =>
    obtain ⟨φ, hφ, -, ψ, hψ, -⟩ := exists_moveMap_three_of_isColouredAt (h := h) hω
      hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour M hkeep
    exact ⟨⟨φ, hφ⟩, ψ, hψ⟩
  | mirrorThree M =>
    obtain ⟨φ, hφ, -, ψ, hψ, -⟩ := exists_moveMap_mirrorThree_of_isColouredAt (h := h)
      hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour M hkeep
    exact ⟨⟨φ, hφ⟩, ψ, hψ⟩

/-- **The three steps of a dressed step have disoriented maps**, if left colourings agree away
from it and its points are off the bigon. -/
theorem DressedStep.exists_disorientedMaps (μ : DressedStep D D')
    (h₁ : (ofLinkDiagram μ.source).IsPlanar) (h₂ : (ofLinkDiagram μ.target).IsPlanar)
    {c : PointColouring D} {c' : PointColouring D'} (hc : D.IsLeftColouring c)
    (hc' : D'.IsLeftColouring c') (hcc : μ.Compat c c') (ho : μ.HasOuterPoints) :
    ∃ (φ : disorientedComplex D (isSquareZero GaussianInt gaussianUnitI _) ⟶
        disorientedComplex μ.source (isSquareZero _ _ _))
      (χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
        disorientedComplex μ.target (isSquareZero _ _ _))
      (ψ : disorientedComplex μ.target (isSquareZero GaussianInt gaussianUnitI _) ⟶
        disorientedComplex D' (isSquareZero _ _ _)),
      (MovieStep.relabel μ.pre).IsDisorientedStepMap φ ∧ μ.step.IsDisorientedStepMap χ ∧
        (MovieStep.relabel μ.post).IsDisorientedStepMap ψ := by
  obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hcc
  have hl₁ := isLeftColouring_of_comp_point μ.pre hc e₁
  have hl₂ : μ.target.IsLeftColouring c₂ :=
    (funext e₂ : (fun p => c' (μ.post.point p)) = c₂) ▸ hc'.comp_point μ.post
  have hkeep : μ.step.KeepsColours c₁ c₂ := hstep.keepsColours hl₁ hl₂ (by
    obtain ⟨S, S', pre, step, post⟩ := μ
    cases step with
    | move m => cases m <;> exact ho
    | unmove m => cases m <;> exact ho
    | _ => trivial)
  obtain ⟨φ, hφ, -⟩ := MovieStep.exists_isDisorientedStepMap_relabel μ.pre
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  obtain ⟨ψ, hψ, -⟩ := MovieStep.exists_isDisorientedStepMap_relabel μ.post
    (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
  suffices H : ∃ χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
      disorientedComplex μ.target (isSquareZero _ _ _), μ.step.IsDisorientedStepMap χ from
    ⟨φ, H.choose, ψ, hφ, H.choose_spec, hψ⟩
  obtain ⟨S, S', pre, step, post⟩ := μ
  cases step with
  | relabel M =>
    obtain ⟨χ, hχ, -⟩ := MovieStep.exists_isDisorientedStepMap_relabel M
      (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
    exact ⟨χ, hχ⟩
  | move m => exact (m.exists_disorientedMaps h₁ h₂ hl₁ hl₂ hkeep _ _).1
  | unmove m => exact (m.exists_disorientedMaps h₂ h₁ hl₂ hl₁ hkeep _ _).2
  | birth =>
    obtain ⟨χ, hχ, -⟩ := MovieStep.exists_isDisorientedStepMap_birth _
      (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
    exact ⟨χ, hχ⟩
  | death =>
    obtain ⟨χ, hχ, -⟩ := MovieStep.exists_isDisorientedStepMap_death _
      (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
    exact ⟨χ, hχ⟩
  | saddle _ band =>
    obtain ⟨χ, hχ, -⟩ := MovieStep.exists_isDisorientedStepMap_saddle band
      (isSquareZero GaussianInt gaussianUnitI _) (isSquareZero GaussianInt gaussianUnitI _)
    exact ⟨χ, hχ⟩

end Canon.LinkHomology

end
