/-
The disoriented maps of a dressed step at any left colourings that it keeps.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.BarNatan.MoveReading
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourKeeps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts

/-!
# Dressed steps as lifts

Between left colourings that agree away from a dressed step, the composite of the disoriented
maps of its three steps is a unit times the lift of the composite of the formal ones, and its value
between the oriented resolutions is one: relabellings force the middle colours.

## Main results

* `Canon.ClarkMorrisonWalker.isLiftUpToUnit_iff_exists_liftClass`;
* `Canon.LinkHomology.DressedStep.isLiftUpToUnit_and_hasValueOne`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open BarNatan LinkHomology ClarkMorrisonWalker UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram normalised changeRingHom gaussianClass normalised_comp
  gaussianClass_comp)

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
  {ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}

/-- A lift up to a unit is, up to homotopy, the lift of a unit multiple of the class. -/
theorem isLiftUpToUnit_iff_exists_liftClass :
    κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) ψ) φ ↔
      ∃ u : GaussianIntˣ, (HomotopyCategory.quotient _ _).map φ =
        κ.liftClass κ' ((u : GaussianInt) • gaussianClass ψ) := by
  refine exists_congr fun u => ?_
  rw [VirtualTangleDiagram.gaussianClass, ← Functor.map_smul,
    FormalComparison.liftClass_quotient_map, FormalComparison.lift_smul]
  exact ⟨fun ⟨H⟩ => HomotopyCategory.eq_of_homotopy _ _ H,
    fun e => ⟨HomotopyCategory.homotopyOfEq _ _ e⟩⟩

variable {k : PointColouring D} {k' : PointColouring D'}
  {hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k}
  {hk' : IsCanonicalColour D' (ofLinkDiagram D').orientedLayer.1 k'}
  (hκ : IsComparisonAt hk κ) (hκ' : IsComparisonAt hk' κ')

include hκ hκ'

/-- Where the pairing is a unit, the lift of the normalised class is a lift up to a unit with
value one. -/
theorem isLiftUpToUnit_and_hasValueOne_of_normalised
    (hu : IsUnit (colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') ψ))
    (he : (HomotopyCategory.quotient _ _).map φ =
      κ.liftClass κ' (normalised (hk.colourCycle hD) (hk'.colourCycle hD') ψ)) :
    κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) ψ) φ ∧ HasValueOne φ := by
  obtain ⟨p, hp⟩ := hu
  have he' : (HomotopyCategory.quotient _ _).map φ =
      κ.liftClass κ' (((p⁻¹ : GaussianIntˣ) : GaussianInt) • gaussianClass ψ) := by
    rw [he, normalised, ← hp, Ring.inverse_unit]
  refine ⟨isLiftUpToUnit_iff_exists_liftClass.2 ⟨_, he'⟩, ?_⟩
  rw [VirtualTangleDiagram.gaussianClass, ← Functor.map_smul,
    FormalComparison.liftClass_quotient_map, FormalComparison.lift_smul] at he'
  have : IsEmpty (disorientedSmoothing D (hk.colourCycle hD).index.1).Mark :=
    isEmpty_mark_orientedLayer
  have : IsEmpty (disorientedSmoothing D' (hk'.colourCycle hD').index.1).Mark :=
    isEmpty_mark_orientedLayer
  refine (FormalComparison.homColour_eq_of_homotopy (a := hk.colourCycle hD)
    (a' := hk'.colourCycle hD') hκ.isTwistedAt hκ'.isTwistedAt
    (HomotopyCategory.homotopyOfEq _ _ he')).trans ?_
  refine (FormalComparison.homColour_lift_comp_scalarMap (a := hk.colourCycle hD)
    (a' := hk'.colourCycle hD') hκ.isTwistedAt hκ'.isTwistedAt ψ _).trans ?_
  rw [← hp, ← Units.val_mul, inv_mul_cancel, Units.val_one, _root_.map_one]

end ClarkMorrisonWalker

namespace LinkHomology

variable {D D' : LinkDiagram}

/-- A colour carried by a relabelling is a left colouring. -/
theorem isLeftColouring_of_comp_point (M : D.Relabelling D')
    {c : MarkedPoint D.toUnorientedDiagram → Bool} (hc : D.IsLeftColouring c)
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool} (h : ∀ p, c' (M.point p) = c p) :
    D'.IsLeftColouring c' := by
  refine (funext fun q => ?_ : (fun q => c (M.inverse.point q)) = c') ▸ hc.comp_point M.inverse
  obtain ⟨p, rfl⟩ := M.point_surjective q
  rw [M.point_inverse_point, h]

variable {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

variable (μ : DressedStep D D') {c : MarkedPoint D.toUnorientedDiagram → Bool}
  {c' : MarkedPoint D'.toUnorientedDiagram → Bool}
  {h₁ : (ofLinkDiagram μ.source).IsPlanar} {h₂ : (ofLinkDiagram μ.target).IsPlanar}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}
  {φ : disorientedComplex D (isSquareZero GaussianInt gaussianUnitI D) ⟶
    disorientedComplex μ.source (isSquareZero _ _ _)}
  {χ : disorientedComplex μ.source (isSquareZero GaussianInt gaussianUnitI _) ⟶
    disorientedComplex μ.target (isSquareZero _ _ _)}
  {ψ : disorientedComplex μ.target (isSquareZero GaussianInt gaussianUnitI _) ⟶
    disorientedComplex D' (isSquareZero _ _ _)}

/-- **A dressed step is a lift up to a unit with value one** at left colourings that agree away
from it. -/
theorem DressedStep.isLiftUpToUnit_and_hasValueOne (hc : D.IsLeftColouring c)
    (hc' : D'.IsLeftColouring c') (hcc : μ.Compat c c') (ho : μ.HasOuterPoints)
    (hκ : IsComparisonAt hc.isCanonicalColour κ) (hκ' : IsComparisonAt hc'.isCanonicalColour κ')
    (hφ : (MovieStep.relabel μ.pre).IsDisorientedStepMap φ)
    (hχ : μ.step.IsDisorientedStepMap χ)
    (hψ : (MovieStep.relabel μ.post).IsDisorientedStepMap ψ)
    {φ₀ : _} {χ₀ : _} {ψ₀ : _}
    (hφ₀ : (MovieStep.relabel μ.pre).IsFormalStepMap ℤ hD h₁ φ₀)
    (hχ₀ : μ.step.IsFormalStepMap ℤ h₁ h₂ χ₀)
    (hψ₀ : (MovieStep.relabel μ.post).IsFormalStepMap ℤ h₂ hD' ψ₀) :
    κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) (φ₀ ≫ χ₀ ≫ ψ₀))
        (φ ≫ χ ≫ ψ) ∧ HasValueOne (φ ≫ χ ≫ ψ) := by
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
  have hk := hc.isCanonicalColour
  have hk' := hc'.isCanonicalColour
  have hk₁ := hl₁.isCanonicalColour
  have hk₂ := hl₂.isCanonicalColour
  obtain ⟨κ₁, hκ₁⟩ := exists_isComparisonAt h₁ hk₁
  obtain ⟨κ₂, hκ₂⟩ := exists_isComparisonAt h₂ hk₂
  have p₁ : colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') (φ₀ ≫ χ₀ ≫ ψ₀) =
      colourPairing (hk.colourCycle hD) (hk₁.colourCycle h₁) φ₀ *
        colourPairing (hk₁.colourCycle h₁) (hk'.colourCycle hD') (χ₀ ≫ ψ₀) :=
    hk.colourPairing_comp hk₁ hk' φ₀ (χ₀ ≫ ψ₀) fun C l hl hne _ => funext fun q => by
      obtain ⟨p, rfl⟩ := μ.pre.point_surjective q
      exact (hφ₀.keepsColours hk hl hne p).trans (e₁ p).symm
  have p₂ : colourPairing (hk₁.colourCycle h₁) (hk'.colourCycle hD') (χ₀ ≫ ψ₀) =
      colourPairing (hk₁.colourCycle h₁) (hk₂.colourCycle h₂) χ₀ *
        colourPairing (hk₂.colourCycle h₂) (hk'.colourCycle hD') ψ₀ :=
    hk₁.colourPairing_comp hk₂ hk' χ₀ ψ₀ fun C l hl _ hne => funext fun p =>
      (hψ₀.keepsColours hl hk' hne p).symm.trans (e₂ p)
  have u₁ := hφ₀.isUnit_colourPairing hk hk₁ (s := .relabel μ.pre) e₁
  have u₂ := hχ₀.isUnit_colourPairing hk₁ hk₂ hkeep
  have u₃ := hψ₀.isUnit_colourPairing hk₂ hk' (s := .relabel μ.post) e₂
  refine isLiftUpToUnit_and_hasValueOne_of_normalised hκ hκ'
    (p₁ ▸ u₁.mul (p₂ ▸ u₂.mul u₃)) ?_
  rw [normalised_comp _ _ p₁, normalised_comp _ _ p₂, ← FormalComparison.liftClass_comp κ κ₁ κ',
    ← FormalComparison.liftClass_comp κ₁ κ₂ κ', Functor.map_comp, Functor.map_comp,
    quotient_map_eq_liftClass_of_keepsColours hκ hκ₁ (s := .relabel μ.pre) e₁ hφ hφ₀,
    quotient_map_eq_liftClass_of_keepsColours hκ₁ hκ₂ hkeep hχ hχ₀,
    quotient_map_eq_liftClass_of_keepsColours hκ₂ hκ' (s := .relabel μ.post) e₂ hψ hψ₀]

end LinkHomology

end Canon

end
