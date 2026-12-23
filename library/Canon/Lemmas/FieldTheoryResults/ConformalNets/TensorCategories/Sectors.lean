/-
The symmetric monoidal category of sectors for chosen tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Defects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors

/-!
# The symmetric monoidal category of sectors

For chosen tensor products of sectors over those of defects, products of morphisms, associators,
unitors and braidings lie over those of the two defects and are given by their values on product
vectors, where the laws are checked. The unit is the line between identity defects of the trivial
net. The two functors to defects are strictly monoidal and respect the braiding.

## Main definitions

* `FieldTheoryResults.ConformalNets.SpatialTensor.monoidalCategory₂`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.symmetricCategory₂`: the structure.
* `FieldTheoryResults.ConformalNets.SpatialTensor.upperBraided`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.lowerBraided`: the two functors to defects.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.SpatialTensor

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor unit unitSpace hom_ext operator_ext operator_ext_left
  id_apply comp_apply eq_smul_unitSpace isIso_of_bijective)

variable (T : SpatialTensor)
  {H H' H'' K K' K'' L L' : SectorObj}

/-- The tensor product of two sectors, with the tensor products of their defects. -/
def obj₂ (H K : SectorObj) : SectorObj :=
  ⟨T.net H.src K.src, T.net H.tgt K.tgt, T.defect ⟨H.src, H.tgt, H.upper⟩ ⟨K.src, K.tgt, K.upper⟩,
    T.defect ⟨H.src, H.tgt, H.lower⟩ ⟨K.src, K.tgt, K.lower⟩, T.sector H K⟩

/-- The identification of its space with the tensor product of Hilbert spaces. -/
def space₂ (H K : SectorObj) : (T.obj₂ H K).sector.sector.space ≃ₗᵢ[ℂ]
    HilbertTensor H.sector.sector.space K.sector.sector.space :=
  T.space H K

/-- It is a tensor product of sectors by this identification. -/
theorem isTensor₂ (H K : SectorObj) :
    Sector.IsTensor (T.product₁ (upperFunctor.obj H) (upperFunctor.obj K))
      (T.product₁ (lowerFunctor.obj H) (lowerFunctor.obj K)) H.sector.sector K.sector.sector
      (T.obj₂ H K).sector.sector (T.space₂ H K) :=
  T.isTensor H K

/-- Two morphisms of sectors have a tensor product over those of their morphisms of defects. -/
theorem exists_map₂ (f : H ⟶ H') (g : K ⟶ K') :
    ∃ c : T.obj₂ H K ⟶ T.obj₂ H' K',
      upperFunctor.map c = T.map₁ (upperFunctor.map f) (upperFunctor.map g) ∧
      lowerFunctor.map c = T.map₁ (lowerFunctor.map f) (lowerFunctor.map g) ∧
      IsTensorOperator (T.space₂ H K) (T.space₂ H' K') f.toCLM g.toCLM c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ :=
    exists_sectorHom_tensor (X := H) (X' := K) (X₂ := H') (X₂' := K') (Z := T.obj₂ H K)
      (Z₂ := T.obj₂ H' K') (T.isTensor₂ H K)
      (T.isTensor₂ H' K') f g
  exact ⟨c,
    T.eq_map₁ (X := upperFunctor.obj H) (Y := upperFunctor.obj K)
      (X' := upperFunctor.obj H') (Y' := upperFunctor.obj K') hs ht hu,
    T.eq_map₁ (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K)
      (X' := lowerFunctor.obj H') (Y' := lowerFunctor.obj K') hs ht hl, hT⟩

/-- The tensor product of two morphisms of sectors. -/
def map₂ (f : H ⟶ H') (g : K ⟶ K') : T.obj₂ H K ⟶ T.obj₂ H' K' :=
  (show ∃ c : T.obj₂ H K ⟶ T.obj₂ H' K',
    upperFunctor.map c = T.map₁ (upperFunctor.map f) (upperFunctor.map g) ∧
    lowerFunctor.map c = T.map₁ (lowerFunctor.map f) (lowerFunctor.map g) ∧
    IsTensorOperator (T.space₂ H K) (T.space₂ H' K') f.toCLM g.toCLM c.toCLM from
    T.exists_map₂ f g).choose

/-- It lies over the tensor product of the morphisms of upper defects. -/
theorem upper_map₂ (f : H ⟶ H') (g : K ⟶ K') :
    upperFunctor.map (T.map₂ f g) =
      T.map₁ (upperFunctor.map f) (upperFunctor.map g) :=
  (T.exists_map₂ f g).choose_spec.1

/-- It lies over the tensor product of the morphisms of lower defects. -/
theorem lower_map₂ (f : H ⟶ H') (g : K ⟶ K') :
    lowerFunctor.map (T.map₂ f g) =
      T.map₁ (lowerFunctor.map f) (lowerFunctor.map g) :=
  (T.exists_map₂ f g).choose_spec.2.1

/-- It is the tensor product of the two maps. -/
theorem map_apply₂ (f : H ⟶ H') (g : K ⟶ K') (ξ : H.sector.sector.space)
    (η : K.sector.sector.space) :
    (T.map₂ f g).toCLM ((T.space₂ H K).symm (tensorVector ξ η)) =
      (T.space₂ H' K').symm (tensorVector (f.toCLM ξ) (g.toCLM η)) :=
  (T.space₂ H' K').injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (T.exists_map₂ f g).choose_spec.2.2 ξ η

/-- Two sectors have a braiding over those of their defects. -/
theorem exists_braiding₂ (H K : SectorObj) :
    ∃ c : T.obj₂ H K ⟶ T.obj₂ K H,
      upperFunctor.map c = T.braiding₁ (upperFunctor.obj H) (upperFunctor.obj K) ∧
      lowerFunctor.map c = T.braiding₁ (lowerFunctor.obj H) (lowerFunctor.obj K) ∧
      IsExchangeOperator (T.space₂ H K) (T.space₂ K H) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_exchange (X := H) (X' := K)
    (Z := T.obj₂ H K) (Z' := T.obj₂ K H) (T.isTensor₂ H K) (T.isTensor₂ K H)
  exact ⟨c,
    T.eq_braiding₁ (X := upperFunctor.obj H) (Y := upperFunctor.obj K) hs ht hu,
    T.eq_braiding₁ (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K) hs ht hl, hT⟩

/-- The braiding of two sectors. -/
def braiding₂ (H K : SectorObj) : T.obj₂ H K ⟶ T.obj₂ K H :=
  (show ∃ c : T.obj₂ H K ⟶ T.obj₂ K H,
    upperFunctor.map c = T.braiding₁ (upperFunctor.obj H) (upperFunctor.obj K) ∧
    lowerFunctor.map c = T.braiding₁ (lowerFunctor.obj H) (lowerFunctor.obj K) ∧
    IsExchangeOperator (T.space₂ H K) (T.space₂ K H) c.toCLM from
    T.exists_braiding₂ H K).choose

/-- It lies over the braiding of the upper defects. -/
theorem upper_braiding₂ (H K : SectorObj) :
    upperFunctor.map (T.braiding₂ H K) =
      T.braiding₁ (upperFunctor.obj H) (upperFunctor.obj K) :=
  (T.exists_braiding₂ H K).choose_spec.1

/-- It lies over the braiding of the lower defects. -/
theorem lower_braiding₂ (H K : SectorObj) :
    lowerFunctor.map (T.braiding₂ H K) =
      T.braiding₁ (lowerFunctor.obj H) (lowerFunctor.obj K) :=
  (T.exists_braiding₂ H K).choose_spec.2.1

/-- It exchanges the two vectors. -/
theorem braiding_apply₂ (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    (T.braiding₂ H K).toCLM ((T.space₂ H K).symm (tensorVector ξ η)) =
      (T.space₂ K H).symm (tensorVector η ξ) :=
  (T.space₂ K H).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (T.exists_braiding₂ H K).choose_spec.2.2 ξ η

/-- Three sectors have an associator over those of their defects. -/
theorem exists_associator₂ (H K L : SectorObj) :
    ∃ c : T.obj₂ (T.obj₂ H K) L ⟶ T.obj₂ H (T.obj₂ K L),
      upperFunctor.map c = T.associator₁ (upperFunctor.obj H) (upperFunctor.obj K)
        (upperFunctor.obj L) ∧
      lowerFunctor.map c = T.associator₁ (lowerFunctor.obj H) (lowerFunctor.obj K)
        (lowerFunctor.obj L) ∧
      IsReassociationOperator (T.space₂ H K) (T.space₂ (T.obj₂ H K) L)
        (T.space₂ K L) (T.space₂ H (T.obj₂ K L)) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_reassociation (X := H) (Y := K) (Z := L)
    (XY := T.obj₂ H K) (YZ := T.obj₂ K L) (W := T.obj₂ (T.obj₂ H K) L)
    (W' := T.obj₂ H (T.obj₂ K L)) (T.isTensor₂ H K)
    (T.isTensor₂ (T.obj₂ H K) L) (T.isTensor₂ K L)
    (T.isTensor₂ H (T.obj₂ K L))
  exact ⟨c,
    T.eq_associator₁ (X := upperFunctor.obj H) (Y := upperFunctor.obj K)
      (Z := upperFunctor.obj L) hs ht hu,
    T.eq_associator₁ (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K)
      (Z := lowerFunctor.obj L) hs ht hl, hT⟩

/-- The morphism that moves the brackets of three sectors. -/
def associator₂ (H K L : SectorObj) : T.obj₂ (T.obj₂ H K) L ⟶ T.obj₂ H (T.obj₂ K L) :=
  (show ∃ c : T.obj₂ (T.obj₂ H K) L ⟶ T.obj₂ H (T.obj₂ K L),
    upperFunctor.map c = T.associator₁ (upperFunctor.obj H) (upperFunctor.obj K)
      (upperFunctor.obj L) ∧
    lowerFunctor.map c = T.associator₁ (lowerFunctor.obj H) (lowerFunctor.obj K)
      (lowerFunctor.obj L) ∧
    IsReassociationOperator (T.space₂ H K) (T.space₂ (T.obj₂ H K) L) (T.space₂ K L)
      (T.space₂ H (T.obj₂ K L)) c.toCLM from
    T.exists_associator₂ H K L).choose

/-- It lies over the associator of the upper defects. -/
theorem upper_associator₂ (H K L : SectorObj) :
    upperFunctor.map (T.associator₂ H K L) = T.associator₁ (upperFunctor.obj H)
      (upperFunctor.obj K) (upperFunctor.obj L) :=
  (T.exists_associator₂ H K L).choose_spec.1

/-- It lies over the associator of the lower defects. -/
theorem lower_associator₂ (H K L : SectorObj) :
    lowerFunctor.map (T.associator₂ H K L) = T.associator₁ (lowerFunctor.obj H)
      (lowerFunctor.obj K) (lowerFunctor.obj L) :=
  (T.exists_associator₂ H K L).choose_spec.2.1

/-- It keeps the three vectors. -/
theorem associator_apply₂ (ξ : H.sector.sector.space) (η : K.sector.sector.space)
    (ζ : L.sector.sector.space) :
    (T.associator₂ H K L).toCLM ((T.space₂ (T.obj₂ H K) L).symm
        (tensorVector ((T.space₂ H K).symm (tensorVector ξ η)) ζ)) =
      (T.space₂ H (T.obj₂ K L)).symm
        (tensorVector ξ ((T.space₂ K L).symm (tensorVector η ζ))) :=
  (T.space₂ H (T.obj₂ K L)).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (T.exists_associator₂ H K L).choose_spec.2.2 ξ η ζ

/-- The line can be removed over the removals of the unit of defects. -/
theorem exists_rightUnitor₂ (H : SectorObj) :
    ∃ c : T.obj₂ H unit ⟶ H,
      upperFunctor.map c = T.rightUnitor₁ (upperFunctor.obj H) ∧
      lowerFunctor.map c = T.rightUnitor₁ (lowerFunctor.obj H) ∧
      IsRightUnitOperator (T.space₂ H unit) (unitSpace.symm 1) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_rightUnit (X := H) (Z := T.obj₂ H unit)
    (K := unit.sector)
    (o := unitSpace.symm 1) (by rw [LinearIsometryEquiv.norm_map, norm_one])
    (fun w => ⟨unitSpace w, eq_smul_unitSpace w⟩) (T.isTensor₂ H unit)
  exact ⟨c, T.eq_rightUnitor₁ (X := upperFunctor.obj H) hs ht hu,
    T.eq_rightUnitor₁ (X := lowerFunctor.obj H) hs ht hl, hT⟩

/-- The removal of the line. -/
def rightUnitor₂ (H : SectorObj) : T.obj₂ H unit ⟶ H :=
  (show ∃ c : T.obj₂ H unit ⟶ H,
    upperFunctor.map c = T.rightUnitor₁ (upperFunctor.obj H) ∧
    lowerFunctor.map c = T.rightUnitor₁ (lowerFunctor.obj H) ∧
    IsRightUnitOperator (T.space₂ H unit) (unitSpace.symm 1) c.toCLM from
    T.exists_rightUnitor₂ H).choose

/-- It lies over the removal of the unit from the upper defect. -/
theorem upper_rightUnitor₂ (H : SectorObj) :
    upperFunctor.map (T.rightUnitor₂ H) = T.rightUnitor₁ (upperFunctor.obj H) :=
  (T.exists_rightUnitor₂ H).choose_spec.1

/-- It lies over the removal of the unit from the lower defect. -/
theorem lower_rightUnitor₂ (H : SectorObj) :
    lowerFunctor.map (T.rightUnitor₂ H) = T.rightUnitor₁ (lowerFunctor.obj H) :=
  (T.exists_rightUnitor₂ H).choose_spec.2.1

/-- The removal on the left lies over that from the upper defect. -/
theorem upper_leftUnitor₂ (H : SectorObj) :
    upperFunctor.map (T.braiding₂ unit H ≫ T.rightUnitor₂ H) =
      T.braiding₁ unit₁ (upperFunctor.obj H) ≫ T.rightUnitor₁ (upperFunctor.obj H) :=
  (upperFunctor.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (T.upper_braiding₂ unit H) (T.upper_rightUnitor₂ H))

/-- The removal on the left lies over that from the lower defect. -/
theorem lower_leftUnitor₂ (H : SectorObj) :
    lowerFunctor.map (T.braiding₂ unit H ≫ T.rightUnitor₂ H) =
      T.braiding₁ unit₁ (lowerFunctor.obj H) ≫ T.rightUnitor₁ (lowerFunctor.obj H) :=
  (lowerFunctor.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (T.lower_braiding₂ unit H) (T.lower_rightUnitor₂ H))

/-- It multiplies by the scalar. -/
theorem rightUnitor_apply₂ (ξ : H.sector.sector.space) (w : unit.sector.sector.space) :
    (T.rightUnitor₂ H).toCLM ((T.space₂ H unit).symm (tensorVector ξ w)) = unitSpace w • ξ := by
  conv_lhs => rw [eq_smul_unitSpace w, tensorVector_smul, map_smul, map_smul]
  exact congrArg (unitSpace w • ·) ((T.exists_rightUnitor₂ H).choose_spec.2.2 ξ)

/-- Products of identities are identities. -/
theorem map_id₂ (H K : SectorObj) : T.map₂ (𝟙 H) (𝟙 K) = 𝟙 (T.obj₂ H K) :=
  hom_ext ((T.upper_map₂ _ _).trans (T.map_id₁ _ _))
    ((T.lower_map₂ _ _).trans (T.map_id₁ _ _))
    (operator_ext (T.space₂ H K) fun _ _ => by simp only [id_apply, T.map_apply₂])

/-- Products of composites are composites of products. -/
theorem map_comp₂ (f : H ⟶ H') (g : K ⟶ K') (f' : H' ⟶ H'') (g' : K' ⟶ K'') :
    T.map₂ f g ≫ T.map₂ f' g' = T.map₂ (f ≫ f') (g ≫ g') :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂]; exact T.map_comp₁ _ _ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂]; exact T.map_comp₁ _ _ _ _)
    (operator_ext (T.space₂ H K) fun _ _ => by simp only [comp_apply, T.map_apply₂])

/-- Moving the brackets is natural. -/
theorem associator_natural₂ (f : H ⟶ H') (g : K ⟶ K') (h : L ⟶ L') :
    T.map₂ (T.map₂ f g) h ≫ T.associator₂ H' K' L' =
      T.associator₂ H K L ≫ T.map₂ f (T.map₂ g h) :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_associator₂]
        exact T.associator_natural₁ _ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_associator₂]
        exact T.associator_natural₁ _ _ _)
    (ext_threefold (u := T.space₂ H K) (v := T.space₂ (T.obj₂ H K) L) fun _ _ _ => by
      simp only [comp_apply, T.map_apply₂, T.associator_apply₂])

/-- The braiding is natural. -/
theorem braiding_natural₂ (f : H ⟶ H') (g : K ⟶ K') :
    T.map₂ f g ≫ T.braiding₂ H' K' = T.braiding₂ H K ≫ T.map₂ g f :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_braiding₂]
        exact T.braiding_natural₁ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_braiding₂]
        exact T.braiding_natural₁ _ _)
    (operator_ext (T.space₂ H K) fun _ _ => by
      simp only [comp_apply, T.map_apply₂, T.braiding_apply₂])

/-- The removal of the line is natural. -/
theorem rightUnitor_natural₂ (f : H ⟶ H') :
    T.map₂ f (𝟙 unit) ≫ T.rightUnitor₂ H' = T.rightUnitor₂ H ≫ f :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_rightUnitor₂]
        exact T.rightUnitor_natural₁ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_rightUnitor₂]
        exact T.rightUnitor_natural₁ _)
    (operator_ext (T.space₂ H unit) fun _ _ => by
      simp only [comp_apply, T.map_apply₂, id_apply, T.rightUnitor_apply₂, map_smul])

/-- The removal of the line on the left is natural. -/
theorem leftUnitor_natural₂ (f : H ⟶ H') :
    T.map₂ (𝟙 unit) f ≫ T.braiding₂ unit H' ≫ T.rightUnitor₂ H' =
      (T.braiding₂ unit H ≫ T.rightUnitor₂ H) ≫ f := by
  rw [← Category.assoc, T.braiding_natural₂, Category.assoc, T.rightUnitor_natural₂, Category.assoc]

/-- Exchanging twice gives the identity. -/
theorem braiding_braiding₂ (H K : SectorObj) : T.braiding₂ H K ≫ T.braiding₂ K H = 𝟙 (T.obj₂ H K) :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_braiding₂]; exact T.braiding_braiding₁ _ _)
    (by simp only [Functor.map_comp, T.lower_braiding₂]; exact T.braiding_braiding₁ _ _)
    (operator_ext (T.space₂ H K) fun _ _ => by
      simp only [comp_apply, id_apply, T.braiding_apply₂])

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon₂ (W H K L : SectorObj) :
    T.map₂ (T.associator₂ W H K) (𝟙 L) ≫ T.associator₂ W (T.obj₂ H K) L ≫
        T.map₂ (𝟙 W) (T.associator₂ H K L) =
      T.associator₂ (T.obj₂ W H) K L ≫ T.associator₂ W H (T.obj₂ K L) :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_associator₂]
        exact T.pentagon₁ _ _ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_associator₂]
        exact T.pentagon₁ _ _ _ _)
    (operator_ext_left (T.space₂ (T.obj₂ (T.obj₂ W H) K) L) fun ζ =>
      ext_threefold (u := T.space₂ W H) (v := T.space₂ (T.obj₂ W H) K) fun ω ξ η => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          tensorCLM_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, comp_apply, T.map_apply₂, id_apply,
          T.associator_apply₂])

/-- Removing a line in the middle satisfies the triangle. -/
theorem triangle₂ (H K : SectorObj) :
    T.associator₂ H unit K ≫ T.map₂ (𝟙 H) (T.braiding₂ unit K ≫ T.rightUnitor₂ K) =
      T.map₂ (T.rightUnitor₂ H) (𝟙 K) :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_associator₂, T.upper_braiding₂,
          T.upper_rightUnitor₂]
        exact T.triangle₁ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_associator₂, T.lower_braiding₂,
          T.lower_rightUnitor₂]
        exact T.triangle₁ _ _)
    (ext_threefold (u := T.space₂ H unit) (v := T.space₂ (T.obj₂ H unit) K)
      fun _ _ _ => by
        simp only [comp_apply, T.map_apply₂, id_apply, T.associator_apply₂, T.braiding_apply₂,
          T.rightUnitor_apply₂, tensorVector_smul, smul_tensorVector])

/-- The braiding satisfies the hexagon. -/
theorem hexagon₂ (H K L : SectorObj) :
    T.associator₂ H K L ≫ T.braiding₂ H (T.obj₂ K L) ≫ T.associator₂ K L H =
      T.map₂ (T.braiding₂ H K) (𝟙 L) ≫ T.associator₂ K H L ≫ T.map₂ (𝟙 K) (T.braiding₂ H L) :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T.upper_associator₂, T.upper_braiding₂]
        exact T.hexagon₁ _ _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T.lower_associator₂, T.lower_braiding₂]
        exact T.hexagon₁ _ _ _)
    (ext_threefold (u := T.space₂ H K) (v := T.space₂ (T.obj₂ H K) L) fun _ _ _ => by
      simp only [comp_apply, T.map_apply₂, id_apply, T.associator_apply₂, T.braiding_apply₂])

/-- The braiding as an isomorphism, its inverse being the braiding back. -/
def braidingIso₂ (H K : SectorObj) : T.obj₂ H K ≅ T.obj₂ K H where
  hom := T.braiding₂ H K
  inv := T.braiding₂ K H
  hom_inv_id := T.braiding_braiding₂ H K
  inv_hom_id := T.braiding_braiding₂ K H

/-- The map of a braiding is bijective. -/
theorem bijective_braiding₂ (H K : SectorObj) : Function.Bijective (T.braiding₂ H K).toCLM :=
  Function.bijective_iff_has_inverse.2 ⟨(T.braiding₂ K H).toCLM,
    fun v => congrArg (fun f : T.obj₂ H K ⟶ T.obj₂ H K => f.toCLM v) (T.braiding_braiding₂ H K),
    fun v => congrArg (fun f : T.obj₂ K H ⟶ T.obj₂ K H => f.toCLM v) (T.braiding_braiding₂ K H)⟩

/-- Exchanging and moving the brackets twice around undoes an associator. -/
theorem associator_leftInverse₂ (H K L : SectorObj) :
    (T.associator₂ H K L ≫ T.braiding₂ H (T.obj₂ K L) ≫ T.associator₂ K L H ≫
      T.braiding₂ K (T.obj₂ L H) ≫ T.associator₂ L H K ≫ T.braiding₂ L (T.obj₂ H K)).toCLM =
        ContinuousLinearMap.id ℂ _ :=
  ext_threefold (u := T.space₂ H K) (v := T.space₂ (T.obj₂ H K) L) fun _ _ _ => by
    simp only [comp_apply, T.associator_apply₂, T.braiding_apply₂, ContinuousLinearMap.id_apply]

/-- The map of an associator is injective. -/
theorem injective_associator₂ (H K L : SectorObj) :
    Function.Injective (T.associator₂ H K L).toCLM :=
  Function.LeftInverse.injective
    (g := fun v => (T.braiding₂ H (T.obj₂ K L) ≫ T.associator₂ K L H ≫ T.braiding₂ K (T.obj₂ L H) ≫
      T.associator₂ L H K ≫ T.braiding₂ L (T.obj₂ H K)).toCLM v)
    fun v => DFunLike.congr_fun (T.associator_leftInverse₂ H K L) v

/-- The map of an associator is bijective. -/
theorem bijective_associator₂ (H K L : SectorObj) :
    Function.Bijective (T.associator₂ H K L).toCLM := by
  let g := T.braiding₂ H (T.obj₂ K L) ≫ T.associator₂ K L H ≫ T.braiding₂ K (T.obj₂ L H) ≫
    T.associator₂ L H K ≫ T.braiding₂ L (T.obj₂ H K)
  have hg : Function.Injective g.toCLM :=
    (T.bijective_braiding₂ L (T.obj₂ H K)).1.comp ((T.injective_associator₂ L H K).comp
      ((T.bijective_braiding₂ K (T.obj₂ L H)).1.comp ((T.injective_associator₂ K L H).comp
        (T.bijective_braiding₂ H (T.obj₂ K L)).1)))
  exact ⟨T.injective_associator₂ H K L, fun w => ⟨g.toCLM w,
    hg (DFunLike.congr_fun (T.associator_leftInverse₂ H K L) (g.toCLM w))⟩⟩

/-- The map of the removal of the line is bijective. -/
theorem bijective_rightUnitor₂ (H : SectorObj) : Function.Bijective (T.rightUnitor₂ H).toCLM := by
  have h : (T.space₂ H unit).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (tensorCLM (H := H.sector.sector.space)).flip (unitSpace.symm 1) ∘L (T.rightUnitor₂ H).toCLM =
        ContinuousLinearMap.id ℂ _ := operator_ext (T.space₂ H unit) fun ξ w => by
    show (T.space₂ H unit).symm (tensorVector ((T.rightUnitor₂ H).toCLM
      ((T.space₂ H unit).symm (tensorVector ξ w))) (unitSpace.symm 1)) = _
    rw [T.rightUnitor_apply₂, smul_tensorVector, ← tensorVector_smul, ← eq_smul_unitSpace]
    rfl
  exact ⟨Function.LeftInverse.injective
      (g := fun ξ => (T.space₂ H unit).symm (tensorVector ξ (unitSpace.symm 1)))
      fun v => DFunLike.congr_fun h v,
    fun ξ => ⟨(T.space₂ H unit).symm (tensorVector ξ (unitSpace.symm 1)), by
      rw [T.rightUnitor_apply₂, LinearIsometryEquiv.apply_symm_apply, one_smul]⟩⟩

/-- The associator as an isomorphism. -/
def associatorIso₂ (H K L : SectorObj) : T.obj₂ (T.obj₂ H K) L ≅ T.obj₂ H (T.obj₂ K L) :=
  @asIso _ _ _ _ (T.associator₂ H K L)
    (isIso_of_bijective _ (T.bijective_associator₂ H K L))

/-- The removal of the line as an isomorphism. -/
def rightUnitorIso₂ (H : SectorObj) : T.obj₂ H unit ≅ H :=
  @asIso _ _ _ _ (T.rightUnitor₂ H) (isIso_of_bijective _ (T.bijective_rightUnitor₂ H))

/-- The operations on sectors. -/
abbrev monoidalStruct₂ : MonoidalCategoryStruct SectorObj where
  tensorObj := T.obj₂
  tensorHom := T.map₂
  whiskerLeft H _ _ g := T.map₂ (𝟙 H) g
  whiskerRight f K := T.map₂ f (𝟙 K)
  tensorUnit := unit
  associator := T.associatorIso₂
  leftUnitor H := T.braidingIso₂ unit H ≪≫ T.rightUnitorIso₂ H
  rightUnitor := T.rightUnitorIso₂

/-- **Sectors form a monoidal category** under the tensor product of Hilbert spaces. -/
abbrev monoidalCategory₂ : MonoidalCategory SectorObj :=
  @MonoidalCategory.ofTensorHom SectorObj _ T.monoidalStruct₂ T.map_id₂ (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) T.map_comp₂ T.associator_natural₂ T.leftUnitor_natural₂ T.rightUnitor_natural₂
    T.pentagon₂ T.triangle₂

/-- **The braiding makes sectors a symmetric monoidal category.** -/
abbrev symmetricCategory₂ : @SymmetricCategory SectorObj _ T.monoidalCategory₂ :=
  letI := T.monoidalCategory₂
  { braiding := T.braidingIso₂
    braiding_naturality_right := fun H _ _ g => T.braiding_natural₂ (𝟙 H) g
    braiding_naturality_left := fun f L => T.braiding_natural₂ f (𝟙 L)
    hexagon_forward := T.hexagon₂
    hexagon_reverse := fun H K L => by
      have h : α_ L H K ≪≫ T.braidingIso₂ L (H ⊗ K) ≪≫ α_ H K L =
          whiskerRightIso (T.braidingIso₂ L H) K ≪≫ α_ H L K ≪≫
            whiskerLeftIso H (T.braidingIso₂ L K) := Iso.ext (T.hexagon₂ L H K)
      have h' := congrArg Iso.inv h
      simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
      exact h'
    symmetry := T.braiding_braiding₂ }

end FieldTheoryResults.ConformalNets.SpatialTensor
