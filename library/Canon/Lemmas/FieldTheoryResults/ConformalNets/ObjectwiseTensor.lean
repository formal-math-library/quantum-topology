/-
The symmetric monoidal structures on nets, defects and sectors are given factor by factor.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Sectors
import Canon.FieldTheoryResults.ConformalNets.TensorStructure

/-!
# Nets, defects and sectors are tensored factor by factor

In the symmetric monoidal categories of finite conformal nets, of defects and of sectors the
products of morphisms, the associators, the right unitors and the braidings are characterised by
what they do to the factors: on the algebras of every interval for nets and defects, on product
vectors for sectors. The choice of the tensor products of objects does not matter: between two
choices the identity functor is symmetric monoidal, in exactly one way that keeps the factors.

## Main results

* `FieldTheoryResults.ConformalNets.netTensor_objectwise`, `FieldTheoryResults.ConformalNets.defectTensor_objectwise`,
  `FieldTheoryResults.ConformalNets.sectorTensor_factorwise`: the maps of the three structures.
* `FieldTheoryResults.ConformalNets.existsUnique_tensor_comparison`: another choice gives the same structures.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open FurtherNotions.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

open DefectObj (srcFunctor tgtFunctor)
open SectorObj (upperFunctor lowerFunctor unit unitSpace hom_ext operator_ext)
open SpatialTensor (unit₁)

variable (T T' : SpatialTensor)

/-- **Finite conformal nets are tensored objectwise.** In `FieldTheoryResults.ConformalNets.NetTensor` a
morphism is the product of `f` and `g`, the associator, the right unitor or the braiding exactly if
on every interval it is that map of spatial tensor products of von Neumann algebras. -/
theorem netTensor_objectwise {A A' B B' : FiniteNet} (f : A ⟶ A') (g : B ⟶ B') (C : FiniteNet) :
    (∀ h, h = (NetTensor T).monoidal.tensorHom f g ↔ ∀ I, IsTensorMap ((T.product₀ A B).iso I)
      ((T.product₀ A' B').iso I) (NetIso.hom f I) (NetIso.hom g I) (NetIso.hom h I)) ∧
    (∀ h, h = ((NetTensor T).monoidal.associator A B C).hom ↔ ∀ I, IsReassociationMap
      ((T.product₀ A B).iso I) ((T.product₀ (T.net A B) C).iso I) ((T.product₀ B C).iso I)
      ((T.product₀ A (T.net B C)).iso I) (NetIso.hom h I)) ∧
    (∀ h, h = ((NetTensor T).monoidal.rightUnitor A).hom ↔ ∀ I, IsRightUnitMap
      ((T.product₀ A FiniteNet.trivial).iso I) (NetIso.hom h I)) ∧
    ∀ h, h = ((NetTensor T).symmetric.braiding A B).hom ↔ ∀ I, IsExchangeMap
      ((T.product₀ A B).iso I) ((T.product₀ B A).iso I) (NetIso.hom h I) := by
  refine ⟨fun h => ⟨?_, fun hh => net_hom_ext fun I => ?_⟩,
    fun h => ⟨?_, fun hh => net_hom_ext fun I => ?_⟩,
    fun h => ⟨?_, fun hh => net_hom_ext fun I => ?_⟩,
    fun h => ⟨?_, fun hh => net_hom_ext fun I => ?_⟩⟩
  · rintro rfl
    exact T.isTensorMap_map₀ f g
  · exact (hh I).hom_eq ((T.product₀ A B).bijective I) ((T.product₀ A' B').bijective I)
      (T.isTensorMap_map₀ f g I)
  · rintro rfl
    exact T.isReassociationMap_associator₀ A B C
  · exact (hh I).hom_eq ((T.product₀ A B).bijective I) ((T.product₀ (T.net A B) C).bijective I)
      ((T.product₀ B C).bijective I) ((T.product₀ A (T.net B C)).bijective I)
      (T.isReassociationMap_associator₀ A B C I)
  · rintro rfl
    exact T.isRightUnitMap_rightUnitor₀ A
  · exact (hh I).hom_eq (T.isRightUnitMap_rightUnitor₀ A I)
  · rintro rfl
    exact T.isExchangeMap_braiding₀ A B
  · exact (hh I).hom_eq ((T.product₀ A B).bijective I) ((T.product₀ B A).bijective I)
      (T.isExchangeMap_braiding₀ A B I)

/-- **Defects are tensored objectwise, over their nets.** In `FieldTheoryResults.ConformalNets.DefectTensor` a
morphism is the product of `f` and `g`, the associator, the right unitor or the braiding exactly if
it lies over that morphism of nets on both sides and is on every bicoloured interval that map of
spatial tensor products of von Neumann algebras. -/
theorem defectTensor_objectwise {X X' Y Y' : DefectObj} (f : X ⟶ X') (g : Y ⟶ Y') (Z : DefectObj) :
    (∀ h, h = (DefectTensor T).monoidal.tensorHom f g ↔
      srcFunctor.map h = (NetTensor T).monoidal.tensorHom (srcFunctor.map f) (srcFunctor.map g) ∧
      tgtFunctor.map h = (NetTensor T).monoidal.tensorHom (tgtFunctor.map f) (tgtFunctor.map g) ∧
      ∀ I, IsTensorMap ((T.product₁ X Y).iso I) ((T.product₁ X' Y').iso I) (f.iso.hom I)
        (g.iso.hom I) (h.iso.hom I)) ∧
    (∀ h, h = ((DefectTensor T).monoidal.associator X Y Z).hom ↔
      srcFunctor.map h = ((NetTensor T).monoidal.associator X.src Y.src Z.src).hom ∧
      tgtFunctor.map h = ((NetTensor T).monoidal.associator X.tgt Y.tgt Z.tgt).hom ∧
      ∀ I, IsReassociationMap ((T.product₁ X Y).iso I) ((T.product₁ (T.obj₁ X Y) Z).iso I)
        ((T.product₁ Y Z).iso I) ((T.product₁ X (T.obj₁ Y Z)).iso I) (h.iso.hom I)) ∧
    (∀ h, h = ((DefectTensor T).monoidal.rightUnitor X).hom ↔
      srcFunctor.map h = ((NetTensor T).monoidal.rightUnitor X.src).hom ∧
      tgtFunctor.map h = ((NetTensor T).monoidal.rightUnitor X.tgt).hom ∧
      ∀ I, IsRightUnitMap ((T.product₁ X unit₁).iso I) (h.iso.hom I)) ∧
    ∀ h, h = ((DefectTensor T).symmetric.braiding X Y).hom ↔
      srcFunctor.map h = ((NetTensor T).symmetric.braiding X.src Y.src).hom ∧
      tgtFunctor.map h = ((NetTensor T).symmetric.braiding X.tgt Y.tgt).hom ∧
      ∀ I, IsExchangeMap ((T.product₁ X Y).iso I) ((T.product₁ Y X).iso I) (h.iso.hom I) := by
  refine ⟨fun h => ⟨?_, fun ⟨hs, ht, hh⟩ => defect_hom_ext hs ht fun I => ?_⟩,
    fun h => ⟨?_, fun ⟨hs, ht, hh⟩ => defect_hom_ext hs ht fun I => ?_⟩,
    fun h => ⟨?_, fun ⟨hs, ht, hh⟩ => defect_hom_ext hs ht fun I => ?_⟩,
    fun h => ⟨?_, fun ⟨hs, ht, hh⟩ => defect_hom_ext hs ht fun I => ?_⟩⟩
  · rintro rfl
    exact ⟨rfl, rfl, T.isTensorMap_map₁ f g⟩
  · exact (hh I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ X' Y').bijective I)
      (T.isTensorMap_map₁ f g I)
  · rintro rfl
    exact ⟨rfl, rfl, T.isReassociationMap_associator₁ X Y Z⟩
  · exact (hh I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ (T.obj₁ X Y) Z).bijective I)
      ((T.product₁ Y Z).bijective I) ((T.product₁ X (T.obj₁ Y Z)).bijective I)
      (T.isReassociationMap_associator₁ X Y Z I)
  · rintro rfl
    exact ⟨rfl, rfl, T.isRightUnitMap_rightUnitor₁ X⟩
  · exact (hh I).hom_eq (T.isRightUnitMap_rightUnitor₁ X I)
  · rintro rfl
    exact ⟨rfl, rfl, T.isExchangeMap_braiding₁ X Y⟩
  · exact (hh I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ Y X).bijective I)
      (T.isExchangeMap_braiding₁ X Y I)

/-- **Sectors are tensored as Hilbert spaces, over their defects.** In
`FieldTheoryResults.ConformalNets.SectorTensor` a morphism is the product of `f` and `g`, the associator, the
right unitor or the braiding exactly if it lies over that morphism of defects on both sides and has
the usual values on product vectors. -/
theorem sectorTensor_factorwise {H H' K K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K') (L : SectorObj) :
    (∀ h, h = (SectorTensor T).monoidal.tensorHom f g ↔
      upperFunctor.map h =
        (DefectTensor T).monoidal.tensorHom (upperFunctor.map f) (upperFunctor.map g) ∧
      lowerFunctor.map h =
        (DefectTensor T).monoidal.tensorHom (lowerFunctor.map f) (lowerFunctor.map g) ∧
      IsTensorOperator (T.space H K) (T.space H' K') f.toCLM g.toCLM h.toCLM) ∧
    (∀ h, h = ((SectorTensor T).monoidal.associator H K L).hom ↔
      upperFunctor.map h = ((DefectTensor T).monoidal.associator (upperFunctor.obj H)
        (upperFunctor.obj K) (upperFunctor.obj L)).hom ∧
      lowerFunctor.map h = ((DefectTensor T).monoidal.associator (lowerFunctor.obj H)
        (lowerFunctor.obj K) (lowerFunctor.obj L)).hom ∧
      IsReassociationOperator (T.space H K) (T.space (T.obj₂ H K) L) (T.space K L)
        (T.space H (T.obj₂ K L)) h.toCLM) ∧
    (∀ h, h = ((SectorTensor T).monoidal.rightUnitor H).hom ↔
      upperFunctor.map h = ((DefectTensor T).monoidal.rightUnitor (upperFunctor.obj H)).hom ∧
      lowerFunctor.map h = ((DefectTensor T).monoidal.rightUnitor (lowerFunctor.obj H)).hom ∧
      IsRightUnitOperator (T.space H unit) (unitSpace.symm 1) h.toCLM) ∧
    ∀ h, h = ((SectorTensor T).symmetric.braiding H K).hom ↔
      upperFunctor.map h =
        ((DefectTensor T).symmetric.braiding (upperFunctor.obj H) (upperFunctor.obj K)).hom ∧
      lowerFunctor.map h =
        ((DefectTensor T).symmetric.braiding (lowerFunctor.obj H) (lowerFunctor.obj K)).hom ∧
      IsExchangeOperator (T.space H K) (T.space K H) h.toCLM := by
  have hM : IsTensorOperator (T.space₂ H K) (T.space₂ H' K') f.toCLM g.toCLM
      (T.map₂ f g).toCLM := fun ξ η =>
    (congrArg _ (T.map_apply₂ f g ξ η)).trans ((T.space₂ H' K').apply_symm_apply _)
  have hA : IsReassociationOperator (T.space₂ H K) (T.space₂ (T.obj₂ H K) L) (T.space₂ K L)
      (T.space₂ H (T.obj₂ K L)) (T.associator₂ H K L).toCLM := fun ξ η ζ =>
    (congrArg _ (T.associator_apply₂ ξ η ζ)).trans
      ((T.space₂ H (T.obj₂ K L)).apply_symm_apply _)
  have hR : IsRightUnitOperator (T.space₂ H unit) (unitSpace.symm 1) (T.rightUnitor₂ H).toCLM :=
    fun ξ => (T.rightUnitor_apply₂ ξ _).trans
      ((congrArg (· • ξ) (unitSpace.apply_symm_apply 1)).trans (one_smul ℂ ξ))
  have hB : IsExchangeOperator (T.space₂ H K) (T.space₂ K H) (T.braiding₂ H K).toCLM :=
    fun ξ η => (congrArg _ (T.braiding_apply₂ ξ η)).trans ((T.space₂ K H).apply_symm_apply _)
  refine ⟨fun h => ⟨?_, fun ⟨hu, hl, hT⟩ => ?_⟩, fun h => ⟨?_, fun ⟨hu, hl, hT⟩ => ?_⟩,
    fun h => ⟨?_, fun ⟨hu, hl, hT⟩ => ?_⟩, fun h => ⟨?_, fun ⟨hu, hl, hT⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨T.upper_map₂ f g, T.lower_map₂ f g, hM⟩
  · exact hom_ext (hu.trans (T.upper_map₂ f g).symm) (hl.trans (T.lower_map₂ f g).symm)
      (operator_ext (T.space₂ H K) fun ξ η => (T.space₂ H' K').injective
        ((hT ξ η).trans (hM ξ η).symm))
  · rintro rfl
    exact ⟨T.upper_associator₂ H K L, T.lower_associator₂ H K L, hA⟩
  · exact hom_ext (hu.trans (T.upper_associator₂ H K L).symm)
      (hl.trans (T.lower_associator₂ H K L).symm)
      (ext_threefold (u := T.space₂ H K) (v := T.space₂ (T.obj₂ H K) L) fun ξ η ζ =>
        (T.space₂ H (T.obj₂ K L)).injective ((hT ξ η ζ).trans (hA ξ η ζ).symm))
  · rintro rfl
    exact ⟨T.upper_rightUnitor₂ H, T.lower_rightUnitor₂ H, hR⟩
  · refine hom_ext (hu.trans (T.upper_rightUnitor₂ H).symm)
      (hl.trans (T.lower_rightUnitor₂ H).symm)
      (operator_ext (T.space₂ H unit) fun ξ w => ?_)
    rw [SectorObj.eq_smul_unitSpace w, tensorVector_smul, map_smul, map_smul, map_smul]
    exact congrArg (unitSpace w • ·) ((hT ξ).trans (hR ξ).symm)
  · rintro rfl
    exact ⟨T.upper_braiding₂ H K, T.lower_braiding₂ H K, hB⟩
  · exact hom_ext (hu.trans (T.upper_braiding₂ H K).symm) (hl.trans (T.lower_braiding₂ H K).symm)
      (operator_ext (T.space₂ H K) fun ξ η => (T.space₂ K H).injective
        ((hT ξ η).trans (hB ξ η).symm))

/-- **The choice of the tensor products does not matter**: between the symmetric monoidal
structures `FieldTheoryResults.ConformalNets.NetTensor`, `FieldTheoryResults.ConformalNets.DefectTensor` and
`FieldTheoryResults.ConformalNets.SectorTensor` of two choices the identity functors are symmetric monoidal,
in exactly one way that keeps the factors of nets, defects and sectors. -/
theorem existsUnique_tensor_comparison :
    ∃! F : smc.MapStr (NetTensor T) (NetTensor T') (𝟭 FiniteNet) ×
        smc.MapStr (DefectTensor T) (DefectTensor T') (𝟭 DefectObj) ×
        smc.MapStr (SectorTensor T) (SectorTensor T') (𝟭 SectorObj),
      (∀ A B I, IsTensorMap ((T'.product₀ A B).iso I) ((T.product₀ A B).iso I) (.id _) (.id _)
        (NetIso.hom (F.1.toMonoidal.toLaxMonoidal.μ A B) I)) ∧
      (∀ X Y, KeepsDefects T T' X Y (F.2.1.toMonoidal.toLaxMonoidal.μ X Y)) ∧
      ∀ H K, KeepsSectors T T' H K (F.2.2.toMonoidal.toLaxMonoidal.μ H K) := by
  obtain ⟨F₀, h₀, u₀⟩ := existsUnique_netsId T T'
  obtain ⟨F₁, h₁, u₁⟩ := existsUnique_defectsId T T'
  obtain ⟨F₂, h₂, u₂⟩ := existsUnique_sectorsId T T'
  exact ⟨(F₀, F₁, F₂), ⟨h₀, h₁, h₂⟩, fun G hG =>
    Prod.ext (u₀ _ hG.1) (Prod.ext (u₁ _ hG.2.1) (u₂ _ hG.2.2))⟩

end FieldTheoryResults.ConformalNets
