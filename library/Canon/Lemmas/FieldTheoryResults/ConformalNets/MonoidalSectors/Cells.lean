/-
Tensor products of sectors and of their morphisms, and the constraints between them.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalDefects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Associator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Exchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.RightUnit
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.ConformalNet.LineSector

/-!
# Chosen tensor products of sectors

A sector between two defects of finite nets has, with a second one, a chosen tensor product on
the tensor product of the two spaces, lying over the chosen tensor products of the defects.
Products of morphisms, the exchange, the reassociation and the removal of the line lie over the
same maps of defects, and each is given by its values on product vectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.SectorObj.tensor`, `FieldTheoryResults.ConformalNets.SectorObj.space`: the
  product and the identification of its space.
* `FieldTheoryResults.ConformalNets.SectorObj.tensorMap`, `FieldTheoryResults.ConformalNets.SectorObj.exchange`,
  `FieldTheoryResults.ConformalNets.SectorObj.reassociation`, `FieldTheoryResults.ConformalNets.SectorObj.removal`:
  the morphisms.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace DefectObj

variable {X X' Y Y' Z : DefectObj}

/-- Only one morphism of defects acts on each factor as two given ones. -/
theorem eq_tensorMap {f : X ⟶ X'} {g : Y ⟶ Y'} {χ : tensor X Y ⟶ tensor X' Y'}
    (hs : ∀ I, IsTensorMap ((X.src.tensorProduct Y.src).iso I)
      ((X'.src.tensorProduct Y'.src).iso I) (f.src.hom I) (g.src.hom I) (χ.src.hom I))
    (ht : ∀ I, IsTensorMap ((X.tgt.tensorProduct Y.tgt).iso I)
      ((X'.tgt.tensorProduct Y'.tgt).iso I) (f.tgt.hom I) (g.tgt.hom I) (χ.tgt.hom I))
    (hi : ∀ I, IsTensorMap ((tensorProduct X Y).iso I) ((tensorProduct X' Y').iso I) (f.iso.hom I)
      (g.iso.hom I) (χ.iso.hom I)) : χ = tensorMap f g :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((X.src.tensorProduct Y.src).bijective I)
        ((X'.src.tensorProduct Y'.src).bijective I)
        (FiniteNet.isTensorMap_tensorMap f.src g.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((X.tgt.tensorProduct Y.tgt).bijective I)
        ((X'.tgt.tensorProduct Y'.tgt).bijective I)
        (FiniteNet.isTensorMap_tensorMap f.tgt g.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((tensorProduct X Y).bijective I) ((tensorProduct X' Y').bijective I)
        (isTensorMap_tensorMap f g I))

/-- Only one morphism of defects exchanges the factors. -/
theorem eq_exchange {χ : tensor X Y ⟶ tensor Y X}
    (hs : ∀ I, IsExchangeMap ((X.src.tensorProduct Y.src).iso I)
      ((Y.src.tensorProduct X.src).iso I) (χ.src.hom I))
    (ht : ∀ I, IsExchangeMap ((X.tgt.tensorProduct Y.tgt).iso I)
      ((Y.tgt.tensorProduct X.tgt).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsExchangeMap ((tensorProduct X Y).iso I) ((tensorProduct Y X).iso I)
      (χ.iso.hom I)) : χ = exchange X Y :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((X.src.tensorProduct Y.src).bijective I)
        ((Y.src.tensorProduct X.src).bijective I) (FiniteNet.isExchangeMap_exchange X.src Y.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((X.tgt.tensorProduct Y.tgt).bijective I)
        ((Y.tgt.tensorProduct X.tgt).bijective I) (FiniteNet.isExchangeMap_exchange X.tgt Y.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((tensorProduct X Y).bijective I) ((tensorProduct Y X).bijective I)
        (isExchangeMap_exchange X Y I))

/-- Only one morphism of defects moves the brackets. -/
theorem eq_reassociation {χ : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z)}
    (hs : ∀ I, IsReassociationMap ((X.src.tensorProduct Y.src).iso I)
      (((X.src.tensor Y.src).tensorProduct Z.src).iso I) ((Y.src.tensorProduct Z.src).iso I)
      ((X.src.tensorProduct (Y.src.tensor Z.src)).iso I) (χ.src.hom I))
    (ht : ∀ I, IsReassociationMap ((X.tgt.tensorProduct Y.tgt).iso I)
      (((X.tgt.tensor Y.tgt).tensorProduct Z.tgt).iso I) ((Y.tgt.tensorProduct Z.tgt).iso I)
      ((X.tgt.tensorProduct (Y.tgt.tensor Z.tgt)).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsReassociationMap ((tensorProduct X Y).iso I)
      ((tensorProduct (tensor X Y) Z).iso I) ((tensorProduct Y Z).iso I)
      ((tensorProduct X (tensor Y Z)).iso I) (χ.iso.hom I)) : χ = reassociation X Y Z :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((X.src.tensorProduct Y.src).bijective I)
        (((X.src.tensor Y.src).tensorProduct Z.src).bijective I)
        ((Y.src.tensorProduct Z.src).bijective I)
        ((X.src.tensorProduct (Y.src.tensor Z.src)).bijective I)
        (FiniteNet.isReassociationMap_reassociation X.src Y.src Z.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((X.tgt.tensorProduct Y.tgt).bijective I)
        (((X.tgt.tensor Y.tgt).tensorProduct Z.tgt).bijective I)
        ((Y.tgt.tensorProduct Z.tgt).bijective I)
        ((X.tgt.tensorProduct (Y.tgt.tensor Z.tgt)).bijective I)
        (FiniteNet.isReassociationMap_reassociation X.tgt Y.tgt Z.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((tensorProduct X Y).bijective I) ((tensorProduct (tensor X Y) Z).bijective I)
        ((tensorProduct Y Z).bijective I) ((tensorProduct X (tensor Y Z)).bijective I)
        (isReassociationMap_reassociation X Y Z I))

/-- Only one morphism of defects forgets the scalars. -/
theorem eq_removal {χ : tensor X unit ⟶ X}
    (hs : ∀ I, IsRightUnitMap ((X.src.tensorProduct FiniteNet.trivial).iso I) (χ.src.hom I))
    (ht : ∀ I, IsRightUnitMap ((X.tgt.tensorProduct FiniteNet.trivial).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsRightUnitMap ((tensorProduct X unit).iso I) (χ.iso.hom I)) : χ = removal X :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq (FiniteNet.isRightUnitMap_removal X.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq (FiniteNet.isRightUnitMap_removal X.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq (isRightUnitMap_removal X I))

end DefectObj

namespace SectorObj

/-- Morphisms of sectors over the same morphisms of both defects and with the same map are
equal. -/
theorem hom_ext {H K : SectorObj} {f g : H ⟶ K}
    (hu : upperFunctor.map f = upperFunctor.map g) (hl : lowerFunctor.map f = lowerFunctor.map g)
    (hT : f.toCLM = g.toCLM) : f = g :=
  SectorHom.ext (congrArg DefectHom.src hu) (congrArg DefectHom.tgt hu)
    (fun I x => congrArg
      (fun δ : DefectHom (upperFunctor.obj H) (upperFunctor.obj K) => δ.iso.hom I x) hu)
    (fun I x => congrArg
      (fun δ : DefectHom (lowerFunctor.obj H) (lowerFunctor.obj K) => δ.iso.hom I x) hl) hT

/-- Operators out of a space identified with a tensor product agree when they agree on products
of vectors. -/
theorem operator_ext {P H K E : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (u : P ≃ₗᵢ[ℂ] HilbertTensor H K) {S T : P →L[ℂ] E}
    (h : ∀ ξ η, S (u.symm (tensorVector ξ η)) = T (u.symm (tensorVector ξ η))) : S = T :=
  ContinuousLinearMap.ext fun x => by
    have hx : S ∘L u.symm.toLinearIsometry.toContinuousLinearMap =
        T ∘L u.symm.toLinearIsometry.toContinuousLinearMap := HilbertTensor.ext h
    have h' := DFunLike.congr_fun hx (u x)
    change S (u.symm (u x)) = T (u.symm (u x)) at h'
    rwa [u.symm_apply_apply] at h'

/-- Operators out of a space identified with a tensor product agree when they agree after
tensoring with each vector of the second space. -/
theorem operator_ext_left {P H K E : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (u : P ≃ₗᵢ[ℂ] HilbertTensor H K) {S T : P →L[ℂ] E}
    (h : ∀ η, S ∘L (u.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (tensorCLM (H := H) (K := K)).flip η) =
      T ∘L (u.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (tensorCLM (H := H) (K := K)).flip η)) : S = T :=
  operator_ext u fun ξ η => DFunLike.congr_fun (h η) ξ

variable {H H' K K' L : SectorObj}

/-- The chosen tensor product of two sectors. -/
def tensor (H K : SectorObj) : SectorObj :=
  ⟨H.src.tensor K.src, H.tgt.tensor K.tgt,
    (DefectObj.tensor (upperFunctor.obj H) (upperFunctor.obj K)).defect,
    (DefectObj.tensor (lowerFunctor.obj H) (lowerFunctor.obj K)).defect,
    (exists_defectSector_tensor (DefectObj.tensorProduct (upperFunctor.obj H) (upperFunctor.obj K))
      (DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj K)) H.sector
      K.sector).choose⟩

/-- The identification of its space with the tensor product of the two spaces. -/
def space (H K : SectorObj) :
    (tensor H K).sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor H.sector.sector.space K.sector.sector.space :=
  (exists_defectSector_tensor (DefectObj.tensorProduct (upperFunctor.obj H) (upperFunctor.obj K))
    (DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj K)) H.sector
    K.sector).choose_spec.choose

/-- It is a tensor product of sectors by this identification. -/
theorem isTensor (H K : SectorObj) :
    Sector.IsTensor (DefectObj.tensorProduct (upperFunctor.obj H) (upperFunctor.obj K))
      (DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj K)) H.sector.sector
      K.sector.sector (tensor H K).sector.sector (space H K) :=
  (exists_defectSector_tensor (DefectObj.tensorProduct (upperFunctor.obj H) (upperFunctor.obj K))
    (DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj K)) H.sector
    K.sector).choose_spec.choose_spec

/-- The unit: the line between identity defects of the trivial net. -/
def unit : SectorObj :=
  ⟨FiniteNet.trivial, FiniteNet.trivial, Defect.identity FiniteNet.trivial,
    Defect.identity FiniteNet.trivial,
    ⟨ZeroDefect.lineSector₀, inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩⟩

/-- Its space is the line. -/
def unitSpace : unit.sector.sector.space ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.refl ℂ ℂ

/-- The unit vector spans the unit. -/
theorem eq_smul_unitSpace (w : unit.sector.sector.space) : w = unitSpace w • unitSpace.symm 1 :=
  unitSpace.injective <| by
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Two morphisms of sectors have a tensor product over those of their morphisms of defects. -/
theorem exists_tensorMap (f : H ⟶ H') (g : K ⟶ K') :
    ∃ c : tensor H K ⟶ tensor H' K',
      upperFunctor.map c = DefectObj.tensorMap (upperFunctor.map f) (upperFunctor.map g) ∧
      lowerFunctor.map c = DefectObj.tensorMap (lowerFunctor.map f) (lowerFunctor.map g) ∧
      IsTensorOperator (space H K) (space H' K') f.toCLM g.toCLM c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ :=
    exists_sectorHom_tensor (X := H) (X' := K) (X₂ := H') (X₂' := K') (Z := tensor H K)
      (Z₂ := tensor H' K') (isTensor H K)
      (isTensor H' K') f g
  exact ⟨c,
    DefectObj.eq_tensorMap (X := upperFunctor.obj H) (Y := upperFunctor.obj K)
      (X' := upperFunctor.obj H') (Y' := upperFunctor.obj K') hs ht hu,
    DefectObj.eq_tensorMap (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K)
      (X' := lowerFunctor.obj H') (Y' := lowerFunctor.obj K') hs ht hl, hT⟩

/-- The tensor product of two morphisms of sectors. -/
def tensorMap (f : H ⟶ H') (g : K ⟶ K') : tensor H K ⟶ tensor H' K' :=
  (exists_tensorMap f g).choose

/-- It lies over the tensor product of the morphisms of upper defects. -/
theorem upper_tensorMap (f : H ⟶ H') (g : K ⟶ K') :
    upperFunctor.map (tensorMap f g) =
      DefectObj.tensorMap (upperFunctor.map f) (upperFunctor.map g) :=
  (exists_tensorMap f g).choose_spec.1

/-- It lies over the tensor product of the morphisms of lower defects. -/
theorem lower_tensorMap (f : H ⟶ H') (g : K ⟶ K') :
    lowerFunctor.map (tensorMap f g) =
      DefectObj.tensorMap (lowerFunctor.map f) (lowerFunctor.map g) :=
  (exists_tensorMap f g).choose_spec.2.1

/-- It is the tensor product of the two maps. -/
theorem tensorMap_apply (f : H ⟶ H') (g : K ⟶ K') (ξ : H.sector.sector.space)
    (η : K.sector.sector.space) :
    (tensorMap f g).toCLM ((space H K).symm (tensorVector ξ η)) =
      (space H' K').symm (tensorVector (f.toCLM ξ) (g.toCLM η)) :=
  (space H' K').injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (exists_tensorMap f g).choose_spec.2.2 ξ η

/-- Two sectors have an exchange over those of their defects. -/
theorem exists_exchange (H K : SectorObj) :
    ∃ c : tensor H K ⟶ tensor K H,
      upperFunctor.map c = DefectObj.exchange (upperFunctor.obj H) (upperFunctor.obj K) ∧
      lowerFunctor.map c = DefectObj.exchange (lowerFunctor.obj H) (lowerFunctor.obj K) ∧
      IsExchangeOperator (space H K) (space K H) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_exchange (X := H) (X' := K)
    (Z := tensor H K) (Z' := tensor K H) (isTensor H K) (isTensor K H)
  exact ⟨c,
    DefectObj.eq_exchange (X := upperFunctor.obj H) (Y := upperFunctor.obj K) hs ht hu,
    DefectObj.eq_exchange (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K) hs ht hl, hT⟩

/-- The exchange of two sectors. -/
def exchange (H K : SectorObj) : tensor H K ⟶ tensor K H :=
  (exists_exchange H K).choose

/-- It lies over the exchange of the upper defects. -/
theorem upper_exchange (H K : SectorObj) :
    upperFunctor.map (exchange H K) =
      DefectObj.exchange (upperFunctor.obj H) (upperFunctor.obj K) :=
  (exists_exchange H K).choose_spec.1

/-- It lies over the exchange of the lower defects. -/
theorem lower_exchange (H K : SectorObj) :
    lowerFunctor.map (exchange H K) =
      DefectObj.exchange (lowerFunctor.obj H) (lowerFunctor.obj K) :=
  (exists_exchange H K).choose_spec.2.1

/-- It exchanges the two vectors. -/
theorem exchange_apply (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    (exchange H K).toCLM ((space H K).symm (tensorVector ξ η)) =
      (space K H).symm (tensorVector η ξ) :=
  (space K H).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (exists_exchange H K).choose_spec.2.2 ξ η

/-- Three sectors have a reassociation over those of their defects. -/
theorem exists_reassociation (H K L : SectorObj) :
    ∃ c : tensor (tensor H K) L ⟶ tensor H (tensor K L),
      upperFunctor.map c = DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj K)
        (upperFunctor.obj L) ∧
      lowerFunctor.map c = DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj K)
        (lowerFunctor.obj L) ∧
      IsReassociationOperator (space H K) (space (tensor H K) L) (space K L)
        (space H (tensor K L)) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_reassociation (X := H) (Y := K) (Z := L)
    (XY := tensor H K) (YZ := tensor K L) (W := tensor (tensor H K) L)
    (W' := tensor H (tensor K L)) (isTensor H K) (isTensor (tensor H K) L) (isTensor K L)
    (isTensor H (tensor K L))
  exact ⟨c,
    DefectObj.eq_reassociation (X := upperFunctor.obj H) (Y := upperFunctor.obj K)
      (Z := upperFunctor.obj L) hs ht hu,
    DefectObj.eq_reassociation (X := lowerFunctor.obj H) (Y := lowerFunctor.obj K)
      (Z := lowerFunctor.obj L) hs ht hl, hT⟩

/-- The morphism that moves the brackets of three sectors. -/
def reassociation (H K L : SectorObj) : tensor (tensor H K) L ⟶ tensor H (tensor K L) :=
  (exists_reassociation H K L).choose

/-- It lies over the reassociation of the upper defects. -/
theorem upper_reassociation (H K L : SectorObj) :
    upperFunctor.map (reassociation H K L) = DefectObj.reassociation (upperFunctor.obj H)
      (upperFunctor.obj K) (upperFunctor.obj L) :=
  (exists_reassociation H K L).choose_spec.1

/-- It lies over the reassociation of the lower defects. -/
theorem lower_reassociation (H K L : SectorObj) :
    lowerFunctor.map (reassociation H K L) = DefectObj.reassociation (lowerFunctor.obj H)
      (lowerFunctor.obj K) (lowerFunctor.obj L) :=
  (exists_reassociation H K L).choose_spec.2.1

/-- It keeps the three vectors. -/
theorem reassociation_apply (ξ : H.sector.sector.space) (η : K.sector.sector.space)
    (ζ : L.sector.sector.space) :
    (reassociation H K L).toCLM ((space (tensor H K) L).symm
        (tensorVector ((space H K).symm (tensorVector ξ η)) ζ)) =
      (space H (tensor K L)).symm (tensorVector ξ ((space K L).symm (tensorVector η ζ))) :=
  (space H (tensor K L)).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (exists_reassociation H K L).choose_spec.2.2 ξ η ζ

/-- The line can be removed over the removals of the unit of defects. -/
theorem exists_removal (H : SectorObj) :
    ∃ c : tensor H unit ⟶ H,
      upperFunctor.map c = DefectObj.removal (upperFunctor.obj H) ∧
      lowerFunctor.map c = DefectObj.removal (lowerFunctor.obj H) ∧
      IsRightUnitOperator (space H unit) (unitSpace.symm 1) c.toCLM := by
  obtain ⟨c, hs, ht, hu, hl, hT⟩ := exists_sectorHom_rightUnit (X := H) (Z := tensor H unit)
    (K := unit.sector)
    (o := unitSpace.symm 1) (by rw [LinearIsometryEquiv.norm_map, norm_one])
    (fun w => ⟨unitSpace w, eq_smul_unitSpace w⟩) (isTensor H unit)
  exact ⟨c, DefectObj.eq_removal (X := upperFunctor.obj H) hs ht hu,
    DefectObj.eq_removal (X := lowerFunctor.obj H) hs ht hl, hT⟩

/-- The removal of the line. -/
def removal (H : SectorObj) : tensor H unit ⟶ H :=
  (exists_removal H).choose

/-- It lies over the removal of the unit from the upper defect. -/
theorem upper_removal (H : SectorObj) :
    upperFunctor.map (removal H) = DefectObj.removal (upperFunctor.obj H) :=
  (exists_removal H).choose_spec.1

/-- It lies over the removal of the unit from the lower defect. -/
theorem lower_removal (H : SectorObj) :
    lowerFunctor.map (removal H) = DefectObj.removal (lowerFunctor.obj H) :=
  (exists_removal H).choose_spec.2.1

/-- It multiplies by the scalar. -/
theorem removal_apply (ξ : H.sector.sector.space) (w : unit.sector.sector.space) :
    (removal H).toCLM ((space H unit).symm (tensorVector ξ w)) = unitSpace w • ξ := by
  conv_lhs => rw [eq_smul_unitSpace w, tensorVector_smul, map_smul, map_smul]
  exact congrArg (unitSpace w • ·) ((exists_removal H).choose_spec.2.2 ξ)

end SectorObj

end FieldTheoryResults.ConformalNets
