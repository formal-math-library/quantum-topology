import Canon.HigherFusion.Condensation.Proofs.Calculus.Products
import Canon.HigherFusion.Condensation.Proofs.Interface
import Canon.HigherFusion.Condensation.Proofs.Restriction.Reduction
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# The restriction equivalence from strict extension and uniqueness

Fully faithful maps exhausted by condensates stay so when multiplied by a constant space, and
restriction along a map is a weak equivalence of spaces of maps as soon as restriction along all
its products with constant Kan complexes is bijective on classes. Hence strict extension and
strict uniqueness give the restriction equivalence.

## Main results

* `HigherFusion.Condensation.isFullyFaithful_whiskerRight`
* `HigherFusion.Condensation.condensatesExhaust_whiskerRight`
* `HigherFusion.Condensation.restrictionEquivalence_of_strict`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {W T D : NUpleSimplicialSpace.{u} (n + 1)} (j : W ⟶ T)

/-- A fully faithful map stays fully faithful when multiplied by any space. -/
theorem isFullyFaithful_whiskerRight (hj : IsFullyFaithful j)
    (L : NUpleSimplicialSpace.{u} (n + 1)) : IsFullyFaithful (j ▷ L) := fun c c' => by
  refine IsDwyerKanEquivalence.of_isIso_lift (homSpaceMap (fst W L) c c')
    (homSpaceMap (snd W L) c c')
    (homSpaceMap (fst T L) (objMap (j ▷ L) c) (objMap (j ▷ L) c'))
    (homSpaceMap (snd T L) (objMap (j ▷ L) c) (objMap (j ▷ L) c'))
    (homSpaceMap (j ▷ L) c c')
    (homSpaceMapOfEq j (x' := objMap (fst T L) (objMap (j ▷ L) c))
      (y' := objMap (fst T L) (objMap (j ▷ L) c')) rfl rfl)
    (homSpaceMapOfEq (𝟙 L) (x' := objMap (snd T L) (objMap (j ▷ L) c))
      (y' := objMap (snd T L) (objMap (j ▷ L) c')) rfl rfl)
    (isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app W L) c c')
    (isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app T L) _ _) ?_ ?_
    (hj _ _) ((isDwyerKanEquivalence_id L).2 _ _)
  · refine (homSpaceMap_comp (j ▷ L) (fst T L) c c').symm.trans ?_
    refine (homSpaceMapOfEq_congr (whiskerRight_fst j L) rfl rfl rfl rfl).trans ?_
    exact homSpaceMapOfEq_comp (fst W L) j rfl rfl rfl rfl _ _
  · refine (homSpaceMap_comp (j ▷ L) (snd T L) c c').symm.trans ?_
    refine (homSpaceMapOfEq_congr ((whiskerRight_snd j L).trans (Category.comp_id _).symm)
      rfl rfl rfl rfl).trans ?_
    exact homSpaceMapOfEq_comp (snd W L) (𝟙 L) rfl rfl rfl rfl _ _

/-- A map exhausted by condensates stays so when multiplied by any space. -/
theorem condensatesExhaust_whiskerRight (hj : CondensatesExhaust j)
    (L : NUpleSimplicialSpace.{u} (n + 1)) : CondensatesExhaust (j ▷ L) := fun ⟨t, l⟩ => by
  obtain ⟨w, hw⟩ := hj t
  refine ⟨objPair w l, ?_⟩
  have e : ∀ s : T.Obj, objMap (lift (𝟙 T) (toObj T l)) s = objPair s l := fun s =>
    Prod.ext rfl (objMap_toObj l s)
  have h := condenses_map (lift (𝟙 T) (toObj T l)) hw
  rw [e, e] at h
  exact h

/-- The product with a constant space, read pointwise. -/
noncomputable def tensorConstIso (X : NUpleSimplicialSpace.{u} n) (K : SSet.{u}) :
    X ⊗ NUpleSimplicialSpace.const n K ≅ X ⋙ tensorRight K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- **The restriction equivalence.** Strict extension and strict uniqueness give the restriction
equivalence along fully faithful maps exhausted by condensates. -/
theorem restrictionEquivalence_of_strict (hext : StrictExtension.{u} n)
    (huniq : StrictUniqueness.{u} n) : RestrictionEquivalence.{u} n := by
  intro W T D j hW hT hD cD hj hj'
  have kD : ∀ K, SSet.KanComplex (D.obj K) := fun K => hD.2.1 K.unop
  let D' : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj D
  let v : D ⟶ D' := Canon.InjectiveReplacement.unit D
  have fD' : Canon.IsInjectivelyFibrant D' := Canon.InjectiveReplacement.isInjectivelyFibrant kD
  have hv : ∀ K, IsWeakEquivalence (v.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit D K)
  have hD' : IsCompleteNFoldSegal D' :=
    (isCompleteNFoldSegal_iff_of_levelwise v kD fD'.kanComplex_obj hv).1 hD
  have cD' : IsCondensationComplete D' :=
    (isCondensationComplete_iff_of_levelwise v hD hD' hv).1 cD
  have hvW := Bridge.isWeakEquivalence_postcomp W hv kD fD'.kanComplex_obj
  have hvT := Bridge.isWeakEquivalence_postcomp T hv kD fD'.kanComplex_obj
  suffices h : IsWeakEquivalence (coherentNat.precomp j D') from
    IsWeakEquivalence.of_comp_right hvW
      (coherentNat.precomp_postcomp j v ▸ hvT.comp h)
  refine (isWeakEquivalence_coherentNat_precomp_iff j fD').2 ((Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_bijective fD' j fun K => ?_))
  let L : SSet.{u} := kanReplacement.obj K
  let w : ∀ X : NUpleSimplicialSpace.{u} (n + 1), X ⋙ tensorRight K ⟶ X ⋙ tensorRight L :=
    fun X => Functor.whiskerLeft X ((tensoringRight SSet.{u}).map (kanReplacementUnit.app K))
  have hw : ∀ X : NUpleSimplicialSpace.{u} (n + 1),
      IsWeakEquivalence (Canon.mapSpace.precomp (w X) D') := fun X =>
    (Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun J => (Bridge.isWeakEquivalence_iff _).2
        ((isWeakEquivalence_kanReplacementUnit_app K).tensor_left (X.obj J))) fD')
  let C : NUpleSimplicialSpace.{u} (n + 1) := NUpleSimplicialSpace.const (n + 1) L
  have hC : IsCompleteNFoldSegal C := isCompleteNFoldSegal_const_of_kanComplex (n + 1) L
  have hb : Function.Bijective (SSet.mapπ₀ (coherentNat.precomp (j ▷ C) D')) :=
    bijective_mapπ₀_precomp_of_condensatesExhaust (j ▷ C)
      (isCompleteNFoldSegal_tensor hW hC) (isCompleteNFoldSegal_tensor hT hC) hD'
      (isFullyFaithful_whiskerRight j hj C) (condensatesExhaust_whiskerRight j hj' C) hext huniq
      cD'
  have h₁ := injective_surjective_mapπ₀_iff (ofMapSpace_precomp (j ▷ C) D').symm
    (isWeakEquivalence_ofMapSpace _ fD') (isWeakEquivalence_ofMapSpace _ fD')
  have hs : ∀ X : NUpleSimplicialSpace.{u} (n + 1),
      IsWeakEquivalence (Canon.mapSpace.precomp (tensorConstIso X L).hom D') := fun X =>
    (Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun J => (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_of_isIso _)) fD')
  have e₁ : Canon.mapSpace.precomp (Functor.whiskerRight j (tensorRight L)) D' ≫
      Canon.mapSpace.precomp (tensorConstIso W L).hom D' =
      Canon.mapSpace.precomp (tensorConstIso T L).hom D' ≫
        Canon.mapSpace.precomp (j ▷ C) D' :=
    rfl
  have e₂ : Canon.mapSpace.precomp (Functor.whiskerRight j (tensorRight L)) D' ≫
      Canon.mapSpace.precomp (w W) D' =
      Canon.mapSpace.precomp (w T) D' ≫
        Canon.mapSpace.precomp (Functor.whiskerRight j (tensorRight K)) D' :=
    rfl
  have h₂ := injective_surjective_mapπ₀_iff e₁ (hs T) (hs W)
  have h₃ := injective_surjective_mapπ₀_iff e₂ (hw T) (hw W)
  exact ⟨h₃.1.1 (h₂.1.2 (h₁.1.2 hb.1)), h₃.2.1 (h₂.2.2 (h₁.2.2 hb.2))⟩

end HigherFusion.Condensation
