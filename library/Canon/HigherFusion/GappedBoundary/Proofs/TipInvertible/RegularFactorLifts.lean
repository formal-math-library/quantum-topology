/-
Monoidal families of endomorphisms of the part, factored through regular arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.LabelFactor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularImageFactor
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Monoidal families of endomorphisms factor through regular arrows

In the fully dualizable part let `W` be an arrow out of a unit and `H` a monoidal left adjoint to
its endomorphisms from those of a nonzero arrow out of the unit, keeping multiples. Then `H` is
whiskering of the endomorphisms of an arrow of regular value.

* `HigherFusion.FusEmbedding.exists_regularFactor_of_label`: from a reading at a label.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading FusionFieldTheory FusionFieldTheory.Dualizable
open CobordismProgram
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Through comparisons linear for the scalars, a functor keeping products followed by a linear
one is homogeneous. -/
theorem map_smul_realize_inv_comp {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    {a b c d : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {W : ((E.part.obj (1 : ℕ)).homSpace c d).Obj}
    (R : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤ B) [R.IsEquivalence]
    (hR : E.PreservesScalarMultiples R)
    (H : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace c d).homSpace W W))
    (hm : ∀ {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
      {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ))
    {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    (L : hoCat (((E.part.obj (1 : ℕ)).homSpace c d).homSpace W W) ⥤ D)
    (hL : E.PreservesScalarMultiples L) (z : ℂ) {x y : B} (η : x ⟶ y) :
    (R.inv ⋙ H ⋙ L).map (z • η) = z • (R.inv ⋙ H ⋙ L).map η := by
  have h : R.map (R.inv.map (z • η)) = z • R.map (R.inv.map η) := by
    simp only [Functor.fun_inv_map, Linear.smul_comp, Linear.comp_smul]
    rfl
  exact hL z _ _ (isScalarMultiple_map E (fun {_ φ _ _ η θ} => hm φ η θ)
    (isScalarMultiple_of_map E R hR h))

-- The terms unfold to the homotopy categories of the part at literal dimensions.
set_option maxHeartbeats 800000 in
/-- **Regular factor from a reading at a label.** -/
theorem exists_regularFactor_of_label {u x s : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj}
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f))))
    (W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj)
    {Ξ : FinTensorCat.{0, 0, 1} ℂ} [IsSemisimple Ξ.carrier]
    (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ) [IsSemisimple N.carrier]
    (T : hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W) ⥤
      hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))) [T.IsEquivalence]
    (hT : LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u s)
      (isCompleteNFoldSegal_oneHom E.pres (FinTensorCat.vect ℂ) Ξ) T)
    (hlin : haveI := isEquivalence_threeFunctor E.pres N N
      E.PreservesScalarMultiples (T ⋙ (threeFunctor E.pres N N).inv))
    (hback : ∀ {Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Ψ Ξ), IsFusionCat Ψ →
      IsSemisimple M.carrier →
      ∀ {S : Type} [Category.{0} S]
        (G' : S ⥤ hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))),
        HasWhiskerFactor (n := 0) E.pres.complete G' (E.pres.one (vectRegular Ψ))
          (E.pres.one M) →
        ∃ (p : (E.part.obj (1 : ℕ)).Obj) (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
          (π : ((E.part.obj (1 : ℕ)).homSpace p s).Obj),
          E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
            (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
            ∀ G₀ : S ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W),
              (∀ t, Nonempty (T.obj (G₀.obj t) ≅ G'.obj t)) →
                HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) G₀ r π)
    (H : hoCat (((E.part.obj (1 : ℕ)).homSpace u x).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W))
    (hH : LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x)
      (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u s) H)
    (hm : ∀ {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
      {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ))
    [H.IsLeftAdjoint] :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
      (π' : ((E.part.obj (1 : ℕ)).homSpace p s).Obj),
      IsFusionCat Ψ ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
      HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) H r π' := by
  obtain ⟨Φ, hΦ, hEnd⟩ := exists_isFusionCat_endCategory E f hu hf
  obtain ⟨EC, hEC⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hEnd
  have := EC.isEquivalence
  have := isEquivalence_threeFunctor E.pres N N
  obtain ⟨M, hM, hfac⟩ := exists_regularWhiskerFactor_of_liftsMonoidally E.pres N
    (E.part_complete.2 (1 : ℕ)) hΦ EC (H ⋙ T) (hH.comp hT)
    (fun z c c' η => E.map_smul_realize_inv_comp EC.realize hEC H hm
      (T ⋙ (threeFunctor E.pres N N).inv) hlin z η)
  obtain ⟨p, r, π, hr, hG⟩ := hback M hΦ hM (H ⋙ T) hfac
  exact ⟨Φ, p, r, π, hΦ, hr, hG H fun _ => ⟨Iso.refl _⟩⟩

end HigherFusion.FusEmbedding

end
