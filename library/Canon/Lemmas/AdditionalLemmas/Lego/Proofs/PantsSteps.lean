/-
Braiding moves and twists in one pair of pants of a surface, with the numbers of turns of the model.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsMoves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Pull
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Push

/-!
# Moves in one pair of pants

Let the pair of pants be a model of a piece of a marked surface.  A braiding move of the surface
made by a standard chart of the piece comes from the model, where it adds a turn off the outer
circle of the chart. A twist of the model about a circle acts on the carried markings as a twist of
the surface.

## Main definitions

* `AdditionalLemmas.Lego.IsBraidingBy φ M N`: the braiding move from `M` to `N` made by the chart `φ`.

## Main results

* `AdditionalLemmas.Lego.exists_isBraidingBy_push`, `AdditionalLemmas.Lego.exists_twist_push_turns`.
-/

open scoped Manifold ContDiff
open Set Metric Surface Surface.Planar Surface.PantsModel
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- The braiding move from `M` to `N` made by the standard chart `φ` of `N`. -/
def IsBraidingBy (φ : ℂ → S) (M N : Marking X) : Prop :=
  N.IsStandardChart φ ∧ M.curves = N.curves ∧ M.points = N.points ∧
    M.seams = (N.seams \ seamsIn N.seams (φ '' openHoledDisc 2 pantsHoles)) ∪
      (fun s => φ '' (halfTwist '' s)) '' standardSeams

/-- It is a braiding move. -/
theorem IsBraidingBy.isBraidingMove {φ : ℂ → S} {M N : Marking X} (h : IsBraidingBy φ M N) :
    M.IsBraidingMove N :=
  ⟨φ, h⟩

variable [FiniteDimensional ℝ E] {M : Marking X} {U : Set S} {π : Pants → S}
  {R : Marking PantsModel.eSurface} {v : Fin 3 → ℤ}

/-- **Braiding moves made by a chart** of a carried marking come from the pair of pants.  They add a
turn off the circle which the chart puts outside. -/
theorem exists_isBraidingBy_push (hπ : IsInnerModel PantsModel.eSurface M U π) (hR : R.IsStandard)
    (hv : HasTurns R.seams v) {φ : ℂ → S} (hφ : (hπ.push R).IsStandardChart φ)
    (hU : φ '' openHoledDisc 2 pantsHoles ⊆ U) {k : Fin 3}
    (hk : ∀ j, π (lift (corner j)) = φ outerPoint → j = k) :
    ∃ R' : Marking PantsModel.eSurface, R'.IsStandard ∧ HasTurns R'.seams (v + Pi.single k 1) ∧
      IsBraidingBy φ (hπ.push R') (hπ.push R) := by
  obtain ⟨ψ, hψ, he⟩ := exists_standardChart_lift hπ hφ hU
  obtain ⟨hψp, hRψ⟩ := isPantsChart_of_isStandardChart hψ
  obtain ⟨j, hj⟩ := exists_corner_eq hψp 1
  have ho : outerPoint ∈ holedDisc 2 pantsHoles := mem_carrier_iff.1 (corner_mem 1)
  obtain rfl : j = k := hk j ((congrArg π hj).symm.trans (he ho))
  have hψ' := ArbitrarySeams.isPieceChart_comp_halfTwist hψ.1
  have hs := isStandardChart_chartSeamMarking hψ'
  obtain ⟨hψp', hR'⟩ := isPantsChart_of_isStandardChart hs
  refine ⟨chartSeamMarking R hψ', isStandard_chartSeamMarking hψ' hR, ?_, hφ, rfl, rfl, ?_⟩
  · rw [hR']
    exact hasTurns_comp_halfTwistHomeo hψp hj (hRψ ▸ hv)
  · have hφ' := ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1
    have himg : (φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles =
        φ '' openHoledDisc 2 pantsHoles := by
      rw [image_comp, halfTwist_image_open]
    have hN : hπ.push (chartSeamMarking R hψ') = chartSeamMarking (hπ.push R) hφ' :=
      push_chartSeamMarking hπ hψ'
        (fun z hz => he (openHoledDisc_subset 2 pantsHoles (halfTwist_mem_iff.2 hz)))
        (fun s hs z hz => he ?_) rfl rfl rfl
    · rw [hN]
      show ((hπ.push R).seams \ seamsIn _ ((φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles)) ∪
        (fun s => (φ ∘ halfTwist) '' s) '' standardSeams = _
      rw [himg]
      simp only [image_comp]
    · have hz' : z ∈ holedDisc 2 pantsHoles :=
        PantsModel.carrier_eq ▸ (PantsModel.seams_subset isPantsSeams_standardSeams hs).1 hz
      have := (pantsConj_mem_iff
        (isModelHomeo_adjacentTwist (k := 2) (i := 0) (by norm_num)) z).1.2 hz'
      rwa [pantsConj_adjacentTwist] at this

/-- **Twists** about a parallel of a circle of the pair of pants act on the carried markings as
twists of the surface. -/
theorem exists_twist_push_turns [T2Space S] (hπ : IsInnerModel PantsModel.eSurface M U π)
    (hR : R.IsStandard) (hv : HasTurns R.seams v) {d : Set Pants} (hd : IsBoundaryCircle (𝓡∂ 2) d)
    {j : Fin 3} (hj : lift (corner j) ∈ d) :
    ∃ (R' : Marking PantsModel.eSurface) (t : homeoGroup X.orientation (∅ : Set S)) (c : Set S),
      R'.IsStandard ∧ R.IsTwistMove R' ∧ HasTurns R'.seams (v + (1 - Pi.single j 1)) ∧
      CoboundAnnulus c (π '' d) ∧ IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧
      (imageMarking t (hπ.push R)).toClass = (hπ.push R').toClass := by
  obtain ⟨t, c, hcd, ht, -⟩ := exists_twist hd hj 0
  have hc := FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
    PantsModel.eSurface.finrank_eq_two ht
  obtain ⟨τ, hτ, hτR⟩ := exists_twist_push hπ hc ht
  exact ⟨imageMarking t R, τ, π '' c, isStandard_imageMarking t hR,
    ⟨c, t, .inr ⟨d, hd, hcd⟩, ht, isImage_imageMarking t R⟩, hv.image_twist hd hj hcd ht,
    coboundAnnulus_push hπ hcd hc hd, hτ, hτR R⟩

end AdditionalLemmas.Lego
