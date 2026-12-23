/-
Sections of regular arrows with the endomorphisms of a boundary value.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ClassProducts
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.AgreementClasses
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularSection
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCentral
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.EndOfRegular
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Reduction
import Canon.Lemmas.HigherFusion.GappedBoundary.ImageMultifusion
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Sections of regular arrows

Let the endomorphisms of `r`, of regular value, be equivalent to those of an arrow `f`, keeping
identities and composites up to isomorphism. When the centre of the category of endomorphisms of
`f` has simple unit, so has that of the fusion category at the target of `r`, and `r` has a
section.

* `HigherFusion.FusEmbedding.exists_hasSection_of_classes`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat
open BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

set_option maxHeartbeats 800000 in
-- The readings of the endomorphisms unfold to the homotopy categories of the part.
/-- **A regular arrow with the endomorphisms of `f` has a section.** -/
theorem exists_hasSection_of_classes {u x p : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj}
    {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) [Simple (𝟙_ (DrinfeldCenter Φ.carrier))]
    (hf : E.IsEndCategory Φ.carrier f) (hΨ : IsFusionCat Ψ)
    (hr : E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)))
    (K : hoCat (((E.part.obj (1 : ℕ)).homSpace u x).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u p).homSpace r r)) [K.IsEquivalence]
    (hmul : ∀ t t', Nonempty (K.obj ((compFunctor
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x) f f f).obj (t, t')) ≅
      (compFunctor (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u p) r r r).obj
        (K.obj t, K.obj t')))
    (hone : Nonempty (K.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f)) ≅
      hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u p).idHom r))) :
    ∃ (r' : ((E.part.obj (1 : ℕ)).homSpace p u).Obj) (_ : Bicategory.Adjunction
        ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r))
        ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p u).obj (hoCat.mk r'))),
      HasSection (n := 0) (E.part_complete.2 (1 : ℕ)) r r' := by
  have := hΦ.1
  have := hΨ.1
  have hend := E.isEndCategory_of_isArrowValue_regular r hr
  obtain ⟨EC, -⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hf
  obtain ⟨EC', -⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hend
  have := EC.isEquivalence
  have := EC'.isEquivalence
  let G := EC.realize.inv ⋙ K ⋙ EC'.realize
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Φ.carrier
  have := Limits.hasBinaryBiproducts_of_finite_biproducts Φ.carrier
  have : Limits.HasZeroObject Φ.carrier := Limits.hasZeroObject_of_hasFiniteBiproducts _
  have : G.Additive := additive_of_full_faithful G
  let e := EC.realize.asEquivalence
  have h₁ : G.obj (𝟙_ Φ.carrier) ≅ 𝟙_ Ψ.carrier :=
    EC'.realize.mapIso (K.mapIso (EC.realize.inv.mapIso
      (realizeIdIso (X := E.part.obj (1 : ℕ)) EC).symm ≪≫ (e.unitIso.app _).symm) ≪≫ hone.some) ≪≫
      realizeIdIso (X := E.part.obj (1 : ℕ)) EC'
  have hm : ∀ X Y, Nonempty (G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y) := fun X Y => by
    obtain ⟨i⟩ := nonempty_realize_compFunctor
      (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x) EC
      (EC.realize.inv.obj Y) (EC.realize.inv.obj X)
    obtain ⟨j⟩ := hmul (EC.realize.inv.obj Y) (EC.realize.inv.obj X)
    obtain ⟨k⟩ := nonempty_realize_compFunctor
      (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u p) EC'
      (K.obj (EC.realize.inv.obj Y)) (K.obj (EC.realize.inv.obj X))
    exact ⟨EC'.realize.mapIso (K.mapIso (EC.realize.inv.mapIso
      (MonoidalCategory.tensorIso (e.counitIso.app X).symm (e.counitIso.app Y).symm ≪≫ i.symm) ≪≫
        (e.unitIso.app _).symm) ≪≫ j) ≪≫ k⟩
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Ψ.carrier)
  have := IsLocallyFinite.hasKernels ℂ (DrinfeldCenter Φ.carrier)
  have := IsLocallyFinite.hasKernels ℂ Ψ.carrier
  have : IsIdempotentComplete Ψ.carrier :=
    (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2 fun _ _ _ => inferInstance
  have := simple_unit_drinfeldCenter_of_functor G h₁ hm fun {Y} g hg => by
    obtain ⟨t, ht⟩ := exists_comp_comp_eq_self (k := ℂ) g
    exact IsSplitMono.mk' ⟨t, (cancel_mono g).1 (by rw [Category.assoc, ht, Category.id_comp])⟩
  obtain ⟨r', adj, -, -, hs⟩ := E.exists_hasSection_of_isObjValue hΨ hΨ hend
    (E.isObjValue_of_isArrowValue (regularFromVect Ψ) _ hr)
  exact ⟨r', adj, hs⟩

end HigherFusion.FusEmbedding

end
