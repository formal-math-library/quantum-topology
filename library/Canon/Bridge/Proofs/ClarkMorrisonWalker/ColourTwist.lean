/-
The change of colour between comparisons of two colours is the identity.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourFlip
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.OrientedValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepLifts

/-!
# The change of colour lifts to the identity

Disoriented maps do not see colours: between comparisons coloured by two colourings that differ
by a labelling of the pieces, the twist by that labelling lifts to the identity, up to a unit.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.isLiftUpToUnit_twistHom_id`.
-/

noncomputable section

open scoped Classical
open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open _root_.Canon.BarNatan LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram normalised changeRingHom)

attribute [local instance] Mat_.linear

set_option backward.isDefEq.respectTransparency false

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {κ κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {k k' : PointColouring D} {h : IsSquareZero GaussianInt gaussianUnitI D}

namespace FormalComparison

/-- The entries of the lift of the twist. -/
theorem f_lift_twistHom {δ : MarkedPoint D.toUnorientedDiagram → Bool} (hδ : D.IsPieceLabelling δ)
    (r : ℤ) (B B' : StateLayer D r) :
    (κ.lift κ' (h := h) (h' := h)
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD δ hδ))).f r B B' =
      κ.entry κ' ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
        (twistMatrix hD δ B.1 B'.1)) :=
  by
  have e₂ : (twistHom hD δ hδ).f r B B' = twistMatrix hD δ B.1 B'.1 :=
    chainEntry_twistHom hD hδ r B B'
  refine (κ.lift_f_apply κ' _ r B B').trans (congrArg (κ.entry κ') ?_)
  refine Eq.trans (VirtualTangleDiagram.changeRingHom_apply (D := ofLinkDiagram D)
    (D' := ofLinkDiagram D) (hD := hD) (hD' := hD) (Int.castRingHom GaussianInt)
    (twistHom hD δ hδ) r B B') ?_
  exact congrArg (fun z => (UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map z) e₂

/-- The lift of the twist joins each state to itself only. -/
theorem mapEntry_lift_twistHom_of_ne {δ : MarkedPoint D.toUnorientedDiagram → Bool}
    (hδ : D.IsPieceLabelling δ) {B B' : Finset (Fin D.numCrossings)} (hne : B' ≠ B) :
    mapEntry (κ.lift κ' (h := h) (h' := h)
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD δ hδ))) B B' = 0 := by
  by_cases hr : stateHeight D B' = stateHeight D B
  · refine (dif_pos hr).trans ((f_lift_twistHom hδ _ ⟨B, rfl⟩ ⟨B', hr⟩).trans
      ((congrArg (κ.entry κ') ?_).trans (κ.entry_zero κ')))
    exact (congrArg _ (dif_neg (Ne.symm hne))).trans (Functor.map_zero _ _ _)
  · exact mapEntry_eq_zero _ hr

/-- The entries of the identity of a bracket. -/
theorem chainEntry_id_eq (r : ℤ) (B B' : (ofLinkDiagram D).Layer r) :
    chainEntry GaussianInt hD hD (𝟙 ((ofLinkDiagram D).bracket GaussianInt hD)) r B B' =
      if h : layerState B = layerState B' then h ▸ 𝟙 _ else 0 := by
  show (𝟙 _ : ((ofLinkDiagram D).bracket GaussianInt hD).X r ⟶ _) B B' = _
  by_cases hB : B = B'
  · subst hB
    rw [Mat_.id_apply_self, dif_pos rfl]
    rfl
  · rw [Mat_.id_apply_of_ne _ _ _ hB, dif_neg fun h => hB (Subtype.ext h)]

/-- Where each entry of the lift of the twist is one unit times the identity, the identity is the
lift times the inverse unit. -/
theorem isLiftUpToUnit_id_of_entries {δ : MarkedPoint D.toUnorientedDiagram → Bool}
    (hδ : D.IsPieceLabelling δ) {u : GaussianIntˣ}
    (hu : ∀ B, mapEntry (κ.lift κ' (h := h) (h' := h)
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD δ hδ))) B B =
        (u : GaussianInt) • 𝟙 _) :
    κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD δ hδ))
      (𝟙 (disorientedComplex D h)) := by
  refine ⟨u⁻¹, ⟨Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun r =>
    Mat_.hom_ext _ _ fun B B' => ?_)⟩⟩
  refine Eq.trans ?_ (f_comp_scalarMap _ _ r B B').symm
  obtain ⟨B, rfl⟩ := B
  obtain ⟨B', hB'⟩ := B'
  refine Eq.trans ?_ (congrArg (((u⁻¹ : GaussianIntˣ) : GaussianInt) • ·) (dif_pos hB' :
    mapEntry (κ.lift κ' (h := h) (h' := h)
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD δ hδ))) B B' = _))
  by_cases hB : B = B'
  · subst hB
    refine Eq.trans (Mat_.id_apply_self _ _) (Eq.symm ((congrArg (_ • ·) (hu B)).trans
      ((smul_smul _ _ _).trans ?_)))
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl
  · exact (Mat_.id_apply_of_ne _ _ _ fun e => hB (congrArg Subtype.val e)).trans
      ((congrArg (_ • ·) (mapEntry_lift_twistHom_of_ne hδ (Ne.symm hB))).trans (smul_zero _)).symm

/-- **The twist by where two colourings differ is a unit times the identity** between comparisons
coloured by them. -/
theorem isLiftUpToUnit_twistHom_id (hδ : D.IsPieceLabelling fun p => k p ^^ k' p)
    (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B) :
    κ.IsLiftUpToUnit κ'
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD (fun p => k p ^^ k' p) hδ))
      (𝟙 (disorientedComplex D h)) := by
  obtain ⟨u, hu⟩ := FormalComparison.exists_unit_of_states (κ := κ) (κ' := κ) (Equiv.refl _)
    (c := fun B => B) (fun B => Finset.image_id.symm)
    (φ := κ.lift κ' (h := h) (h' := h)
      (changeRingHom (Int.castRingHom GaussianInt) (twistHom hD (fun p => k p ^^ k' p) hδ)))
    (x := fun B B' => if h : B = B' then h ▸ 𝟙 _ else 0) chainEntry_id_eq
    (fun B B' hne => dif_neg (Ne.symm hne)) (fun B B' => mapEntry_lift_twistHom_of_ne hδ)
    (fun B => rfl)
    (fun B => (exists_unit_entry_twistEntry hδ (hκ B) (hκ' B)).imp fun u hu =>
      (dif_pos rfl).trans ((f_lift_twistHom hδ _ ⟨B, rfl⟩ ⟨B, rfl⟩).trans
        ((congrArg (fun z => κ.entry κ' ((UndottedCob.changeRing _ 0).map z)) (dif_pos rfl)).trans
          (hu.trans (congrArg (_ • ·) (κ.entry_id.symm.trans
            (congrArg (κ.entry κ) (by rw [dif_pos (rfl : B = B)]))))))))
    (fun B a ha r hr => by
      rw [dif_pos rfl, Category.id_comp] at hr
      exact eq_zero_of_smul_edgeEntry _ (Finset.covBy_insert ha) hr)
  exact isLiftUpToUnit_id_of_entries hδ fun B =>
    (hu B).trans (congrArg (_ • ·) ((congrArg (κ.entry κ) (dif_pos rfl)).trans κ.entry_id))

end FormalComparison

end Canon.ClarkMorrisonWalker

end
