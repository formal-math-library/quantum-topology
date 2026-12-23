/-
The straightening of a ⊗-presentable symmetric monoidal infinity-category is good.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Shapes
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits

/-!
# Sifted colimits in a ⊗-presentable infinity-category

When tensoring with an object preserves small colimits, the tensor product of two variables
preserves small sifted colimits jointly: over a sifted index the diagonal is cofinal, and each
variable separately is one tensor functor.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.6; *Higher algebra*, 4.8.1.

## Main results

* `FieldTheoryResults.DefectTriple.isGood_straighten`: the straightening is good.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.Rectification

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- **Small sifted colimits are compatible with the tensor product** of an infinity-category with
small colimits whose tensor functors keep them: its straightening is good. -/
theorem isGood_straighten (hq : InfinityCat.IsSymmetricMonoidal q)
    (hcol : ∀ (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      ∀ p : K ⟶ (underlying q : SSet.{u + 1}),
        ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (hten : ∀ (y : (underlying q : SSet.{u + 1}) _⦋0⦌)
      (G : (underlying q : SSet.{u + 1}) ⟶ underlying q),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
          (fun _ => y) G →
        SSet.PreservesSmallColimits.{u} G) :
    (symmetricMonoidal hq).IsGood := by
  let S := symmetricMonoidal hq
  have := S.isQuasicategory
  have hs : ∀ (K : SSet.{u}) (m : SimplexCategoryᵒᵖ),
      Small.{u} ((SSet.uliftFunctor.{u + 1}.obj K).obj m) :=
    fun K m => inferInstanceAs (Small.{u} (ULift.{u + 1} (K.obj m)))
  refine ⟨fun K hK d => ?_, fun K hK d η hη => ?_⟩
  · have hK' : IsSmallContractibleShape (SSet.uliftFunctor.{u + 1}.obj K) :=
      ⟨⟨_, 𝟙 _, hs K, SSet.rightAnodyne.of_isIso _⟩,
        SSet.isCofinal_toPt_of_isWeakEquivalence hK.uliftFunctor_obj.isWeakEquivalence_toPt⟩
    obtain ⟨k, z, rfl, hk⟩ := exists_isColimitCylinder_underlying hq hcol hK' d
    obtain ⟨H, -, hH⟩ := hk.exists_homotopy
    exact ⟨_, hH⟩
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη ⊢
  rw [← SSet.isColimitCylinder_comp_iff H S.tensor]
  rw [← SSet.isColimitCylinder_iff H] at hη
  obtain ⟨G, hG⟩ := Canon.SymmetricMonoidalQuasicategory.exists_isPairing (C := S)
  have hT := tensorPreserves_of_small hq hten (hs K)
  let k₀ := H.h ≫ S.projMap 0
  let k₁ := H.h ≫ S.projMap 1
  let z₀ := (S.projMap 0).app _ η.apex
  let z₁ := (S.projMap 1).app _ η.apex
  have h₀ : ι₁ ≫ k₀ = SSet.const z₀ := by
    rw [← Category.assoc, H.h₁, SSet.const_comp]
  have h₁ : ι₁ ≫ k₁ = SSet.const z₁ := by
    rw [← Category.assoc, H.h₁, SSet.const_comp]
  have hc : ∀ i, IsColimitCylinder (H.h ≫ S.projMap i) ((S.projMap i).app _ η.apex) :=
    (S.isColimitCylinder_iff_proj H.h₁).1 hη
  have hfirst : IsColimitCylinder (k₀ ≫ lift (𝟙 _) (SSet.const z₁) ≫ G ≫ S.tensor)
      ((G ≫ S.tensor).app _ (z₀, z₁)) := by
    refine (congrArg (IsColimitCylinder _) ?_).mp (hT.left hG z₁ _ k₀ z₀ rfl (hc 0))
    exact congrArg ((G ≫ S.tensor).app _)
      (Prod.ext rfl (InfinityCat.app_vertex_const z₁ z₀))
  have hsecond : ∀ a, IsColimitCylinder
      (k₁ ≫ lift (SSet.const ((ι₀ ≫ k₀).app _ a)) (𝟙 _) ≫ G ≫ S.tensor)
      ((G ≫ S.tensor).app _ ((ι₀ ≫ k₀).app _ a, z₁)) := fun a => by
    refine (congrArg (IsColimitCylinder _) ?_).mp (hT G hG _ _ k₁ z₁ rfl (hc 1))
    exact congrArg ((G ≫ S.tensor).app _)
      (Prod.ext (InfinityCat.app_vertex_const ((ι₀ ≫ k₀).app _ a) z₁) rfl)
  have key := hK.uliftFunctor_obj.isColimitCylinder_lift (G ≫ S.tensor) h₀ h₁ hfirst hsecond
  -- the diagram is the pairing of its coordinates
  let L : S.diagram.obj (Canon.SegalGamma.mk 2) ⟶ S.underlying ⊗ S.underlying :=
    lift (S.projMap 0) (S.projMap 1)
  have e : AreEquivalentMaps (L ≫ G ≫ S.tensor) S.tensor := by
    have e₂ : AreEquivalentMaps (L ≫ G) (𝟙 _) := by
      refine S.areEquivalentMaps_of_proj fun i => ?_
      fin_cases i
      · exact (AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
          ((hG.1.precomp L).trans (.of_eq ((lift_fst _ _).trans (Category.id_comp _).symm)))
      · exact (AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
          ((hG.2.precomp L).trans (.of_eq ((lift_snd _ _).trans (Category.id_comp _).symm)))
    exact (AreEquivalentMaps.of_eq (Category.assoc _ _ _).symm).trans
      ((e₂.postcomp S.tensor).trans (.of_eq (Category.id_comp _)))
  refine (IsColimitCylinder.comp_iff_of_equivalent H.h₁ e).1 ?_
  rw [show H.h ≫ L ≫ G ≫ S.tensor = lift k₀ k₁ ≫ G ≫ S.tensor by
    rw [← Category.assoc, comp_lift]]
  exact key

end FieldTheoryResults.DefectTriple
