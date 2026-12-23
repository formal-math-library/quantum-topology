/-
Endomorphisms of a regular module category in a presentation read as objects of the tensor
category, linearly.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedReading
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.RegularEnd
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationLinear

/-!
# Scalars at the endomorphisms of the regular module category

Read through `regularEnd`, the endomorphisms of the regular module category `E` in a presentation
are the objects of `E`; products with an endomorphism of the unit that is the scalar `z` then
become `z`-multiples.

* `HigherFusion.map_eq_smul_of_regularEnd`: the statement.
-/

open CategoryTheory MonoidalCategory TensorCat HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open scoped MonoidalRightAction

noncomputable section

namespace HigherFusion

/-- The coordinate of an endofunctor of the regular module category is linear. -/
theorem endCoord_map_smul {E : FinTensorCat.{0, 0, 1} ℂ} {g g' : vectRegular E ⟶ vectRegular E}
    (z : ℂ) (η : g ⟶ g') :
    (endCoord (regularUnit E)).map (z • η) = z • (endCoord (regularUnit E)).map η := by
  let O := orbit (regularUnit E)
  obtain ⟨_, hl, -⟩ := (vectRegular E).rightAction_bilinear.2 (regularUnit E)
  have : O.Linear ℂ := hl
  refine O.map_injective ?_
  rw [O.map_smul]
  exact ((O.asEquivalence.fun_inv_map _ _ _).trans
    ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ z (η.1.app _) _)).trans
      (Linear.comp_smul _ _ _ _ z _))).trans
          (congrArg (z • ·) (O.asEquivalence.fun_inv_map _ _ _).symm)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {z : ℂ}

/-- **The endomorphisms of the regular module category are read linearly.** A functor to `E` that
`regularEnd` takes to the marked comparison carries products with the scalar `z` to
`z`-multiples. -/
theorem map_eq_smul_of_regularEnd (hφ : IsUnitMultiple φ (vectScalar P 1) (vectScalar P z))
    {E : FinTensorCat.{0, 0, 1} ℂ}
    (R : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E))) ⥤ E.carrier)
    (e : R ⋙ regularEnd P E ≅ markedRealize (isCompleteNFoldSegal_oneHom P _ E)
      (P.one (vectRegular E)) (twoPt P (vectRegular E)) rfl)
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E)))}
    {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) : R.map θ = z • R.map η := by
  have := isEquivalence_threeFunctor P (vectRegular E) (vectRegular E)
  let T := threeFunctor P (vectRegular E) (vectRegular E)
  let K := endCoord (regularUnit E)
  let W := arrFunctor (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) E)
    (P.one (vectRegular E)) (P.one (vectRegular E)) ⋙ mopFunctor _
  have : W.IsEquivalence :=
    inferInstanceAs (markedRealize (isCompleteNFoldSegal_oneHom P _ E)
      (P.one (vectRegular E)) (twoPt P (vectRegular E)) rfl).IsEquivalence
  let e₁ : (R ⋙ K.inv ⋙ T) ⋙ W ≅ 𝟭 _ ⋙ W := e
  let e₂ : R ⋙ K.inv ⋙ T ≅ 𝟭 _ := Functor.fullyFaithfulCancelRight W e₁
  let i : R ≅ T.inv ⋙ K :=
    (Functor.isoWhiskerLeft R K.asEquivalence.counitIso.symm ≪≫
      Functor.isoWhiskerLeft (R ⋙ K.inv) (Functor.isoWhiskerRight T.asEquivalence.unitIso K)) ≪≫
      Functor.isoWhiskerRight e₂ (T.inv ⋙ K) ≪≫ Functor.leftUnitor _
  rw [← NatIso.naturality_2 i θ, ← NatIso.naturality_2 i η]
  have key : T.inv.map θ = z • T.inv.map η := inv_map_eq_smul_vectRegular P hφ H
  simp only [Functor.comp_map, key, K, endCoord_map_smul, Linear.comp_smul, Linear.smul_comp]

end HigherFusion

end
