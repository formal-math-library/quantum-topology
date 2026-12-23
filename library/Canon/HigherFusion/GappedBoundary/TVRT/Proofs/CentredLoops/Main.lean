/-
The endomorphisms of the unit in the relative loops of a 4-category of braided fusion categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.VectorLoops
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.LabelTransfer
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Main
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# The endomorphisms of the unit in the relative loops

In the relative loops of a presented 4-category of braided fusion categories the endomorphisms of a
unit are the central bimodule categories over vector spaces, so semisimple linear categories.

* `FurtherNotions.hasVectorLoops_relativeLoops`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion PrTensor
open BraidedDualizability.Reading FusionFieldTheory FusionFieldTheory.Dualizable
open FurtherNotions.CentredLoops FurtherProofs.RelativeLoops FurtherProofs.WittPowers

noncomputable section

namespace FurtherNotions

variable {S : SubBrTens ℂ} (hS : S.IsBrFus) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  (P : BrTensPresentation S D)

include hS in
/-- The endomorphisms of the identity of the vector spaces are semisimple linear categories. -/
theorem hasVectorObjects_unitOne :
    HasVectorObjects (isComplete_twoHom P (unitOne S) (unitOne S))
      (((D.obj (1 : ℕ)).homSpace _ _).idHom (P.one (unitOne S))) := by
  have hT := isComplete_twoHom P (unitOne S) (unitOne S)
  intro κ w
  have key (c) : ∃ N : S.Two (unitOne S) (unitOne S), IsEquivalentObj _ (P.two N) c ∧
      (c = ((D.obj (1 : ℕ)).homSpace _ _).idHom (P.one (unitOne S)) → N = unitTwo S) := by
    by_cases hc : c = ((D.obj (1 : ℕ)).homSpace _ _).idHom (P.one (unitOne S))
    · exact ⟨unitTwo S, hc ▸ P.two_regular (unitOne S), fun _ => rfl⟩
    · obtain ⟨N, hN⟩ := P.two_essSurj c
      exact ⟨N, hN, fun h => absurd h hc⟩
  choose N hN hN' using key
  obtain ⟨M, hM, hM', t⟩ := exists_transfer_two hS P fun i => N (w i)
  have hi : ∀ a a', (hoCat.map (homSpaceMapOfEq (𝟙 (threeSpace P (unitOne S) (unitOne S))) (x := a)
      (y := a') rfl rfl)).IsEquivalence := fun a a' =>
    Core.isEquivalence_map_homSpaceMapOfEq hT hT (fun M => isWeakEquivalence_id _) rfl rfl
  exact ⟨M, hM, fun i hi => hM' i (hN' _ hi), nonempty_transfer_along hT hT hT (𝟙 _) (𝟙 _)
    (fun i => P.two (N (w i))) (fun i => IsEquivalentObj.refl _ _) (fun i => hN _) t⟩

/-- The endomorphisms of the identity of an object depend on its class only. -/
theorem hasVectorObjects_idHom_of_isEquivalentObj {X : NUpleSimplicialSpace.{0} 4}
    (hX : IsCompleteNFoldSegal X) {x x' : X.Obj} (e : IsEquivalentObj X x x')
    (h : HasVectorObjects (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x x) _ _)
      ((X.homSpace x x).idHom (X.idHom x))) :
    HasVectorObjects (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x' x') _ _)
      ((X.homSpace x' x').idHom (X.idHom x')) := by
  obtain ⟨γ, γ₀, γ₁⟩ := Core.exists_pathUple_obj hX e
  have hγ := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ γ
  have key (i) {x : X.Obj} (hi : objMap (pathUple.ev X i) γ = x) :=
    hasVectorObjects_homSpace_iff hγ (isCompleteNFoldSegal_homSpace hX x x)
      (homSpaceMapOfEq (pathUple.ev X i) hi hi) (objMap_homSpaceMapOfEq_idHom _ hi)
      (isWeakEquivalence_homSpaceMapOfEq_app _ _ _ (fun M => hγ.2.1 M.unop)
        (fun M => (isCompleteNFoldSegal_homSpace hX x x).2.1 M.unop)
          (Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i hi hi))
  exact (key 1 γ₁).1 ((key 0 γ₀).2 h)

include hS P in
/-- **The endomorphisms of a unit in the relative loops** of braided fusion categories are
semisimple linear categories. -/
theorem hasVectorLoops_relativeLoops {Q : SegalGamma ⥤ SSet.{0}}
    (kQ : ∀ m, SSet.KanComplex (Q.obj m)) (μ : Q ⟶ integerTuples ⋙ discrete)
    (hμ : ∀ m, IsWeakEquivalence (μ.app m)) (φ : Q ⟶ coreGamma D)
    (hC : IsSymmetricMonoidalComplete (relativeLoops φ)) {e : (D.obj (0 : ℕ)).Obj}
    {q : (Q.obj (0 : ℕ)) _⦋0⦌} (hq : (φ.app (0 : ℕ)).app (op ⦋0⦌) q = e) : HasVectorLoops hC := by
  intro u hu
  have hX := P.complete
  let g := gammaBase D e (1 : ℕ)
  have hg : IsEquivalentObj (D.obj (1 : ℕ)) (P.obj (unitObj S)) g :=
    isEquivalentObj_symm ((BraidedDualizability.Invertible.isEquivalentObj_unit_iff
      P.symmetricMonoidal hX P.obj_vect e g).1 (IsEquivalentObj.refl _ _))
  have h₁ := (hasVectorObjects_unitOne hS P).of_isEquivalentObj
    (isCompleteNFoldSegal_homSpace hX _ _) (P.one_regular _)
  have h₂ := hasVectorObjects_idHom_of_isEquivalentObj hX hg h₁
  have h₃ := (hasVectorObjects_homSpace_iff (isCompleteNFoldSegal_homSpace hX g g) (hC.2 (1 : ℕ))
    ((ofLoop φ hq).app (1 : ℕ)) rfl
      ((isDwyerKanEquivalence_homSpaceMap_ofLoop P.monoidal kQ μ hμ φ hq (1 : ℕ) _ _
        ).isWeakEquivalence_app_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX g g) _ _)
          (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) _ _))).1 h₂
  obtain ⟨-, c, hc⟩ := hu
  refine h₃.of_isEquivalentObj (hC.2 (1 : ℕ))
    (isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) ?_ hc)
  let b : ((loopGamma 1 D e).obj (0 : ℕ)).Obj := (D.obj (0 : ℕ)).idHom (gammaBase D e (0 : ℕ))
  have hb : gammaBase (loopGamma 1 D e) b (1 : ℕ) = (D.obj (1 : ℕ)).idHom g :=
    objMap_homSpaceMapOfEq_idHom _ (objMap_map_gammaBase D e (SegalGamma.unitHom (1 : ℕ)))
  exact ((congrArg (objMap ((ofLoop φ hq).app (1 : ℕ))) hb).symm.trans
    (objMap_app_gammaBase (ofLoop φ hq) b (1 : ℕ))) ▸ isEquivalentObj_unit_image hC _ c

end FurtherNotions
