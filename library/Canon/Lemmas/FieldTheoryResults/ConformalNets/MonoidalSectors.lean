/-
The symmetric monoidal category of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors.Cells

/-!
# The symmetric monoidal category of sectors

Sectors between defects of finite nets form a symmetric monoidal category under the tensor
product of Hilbert spaces. Each law holds over the same law of defects and is checked on product
vectors. The two functors to defects are strictly monoidal and respect the braiding.

## Main definitions

* `FieldTheoryResults.ConformalNets.SectorObj.monoidalCategory`,
  `FieldTheoryResults.ConformalNets.SectorObj.symmetricCategory`: the structure.
* `FieldTheoryResults.ConformalNets.SectorObj.upperBraided`,
  `FieldTheoryResults.ConformalNets.SectorObj.lowerBraided`: the two functors to defects.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.SectorObj

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {H H' H'' K K' K'' L L' : SectorObj}

/-- The map of an identity. -/
theorem id_apply (v : H.sector.sector.space) : (𝟙 H : H ⟶ H).toCLM v = v :=
  rfl

/-- The map of a composite. -/
theorem comp_apply (f : H ⟶ K) (g : K ⟶ L) (v : H.sector.sector.space) :
    (f ≫ g).toCLM v = g.toCLM (f.toCLM v) :=
  rfl

/-- Products of identities are identities. -/
theorem tensorMap_id (H K : SectorObj) : tensorMap (𝟙 H) (𝟙 K) = 𝟙 (tensor H K) :=
  hom_ext ((upper_tensorMap _ _).trans (DefectObj.tensorMap_id _ _))
    ((lower_tensorMap _ _).trans (DefectObj.tensorMap_id _ _))
    (operator_ext (space H K) fun _ _ => by simp only [id_apply, tensorMap_apply])

/-- Products of composites are composites of products. -/
theorem tensorMap_comp (f : H ⟶ H') (g : K ⟶ K') (f' : H' ⟶ H'') (g' : K' ⟶ K'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap]; exact DefectObj.tensorMap_comp _ _ _ _)
    (by simp only [Functor.map_comp, lower_tensorMap]; exact DefectObj.tensorMap_comp _ _ _ _)
    (operator_ext (space H K) fun _ _ => by simp only [comp_apply, tensorMap_apply])

/-- Moving the brackets is natural. -/
theorem reassociation_natural (f : H ⟶ H') (g : K ⟶ K') (h : L ⟶ L') :
    tensorMap (tensorMap f g) h ≫ reassociation H' K' L' =
      reassociation H K L ≫ tensorMap f (tensorMap g h) :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_reassociation]
        exact DefectObj.reassociation_natural _ _ _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_reassociation]
        exact DefectObj.reassociation_natural _ _ _)
    (ext_threefold (u := space H K) (v := space (tensor H K) L) fun _ _ _ => by
      simp only [comp_apply, tensorMap_apply, reassociation_apply])

/-- The exchange is natural. -/
theorem exchange_natural (f : H ⟶ H') (g : K ⟶ K') :
    tensorMap f g ≫ exchange H' K' = exchange H K ≫ tensorMap g f :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_exchange]
        exact DefectObj.exchange_natural _ _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_exchange]
        exact DefectObj.exchange_natural _ _)
    (operator_ext (space H K) fun _ _ => by
      simp only [comp_apply, tensorMap_apply, exchange_apply])

/-- The removal of the line is natural. -/
theorem removal_natural (f : H ⟶ H') : tensorMap f (𝟙 unit) ≫ removal H' = removal H ≫ f :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_removal]
        exact DefectObj.removal_natural _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_removal]
        exact DefectObj.removal_natural _)
    (operator_ext (space H unit) fun _ _ => by
      simp only [comp_apply, tensorMap_apply, id_apply, removal_apply, map_smul])

/-- The removal of the line on the left is natural. -/
theorem leftRemoval_natural (f : H ⟶ H') :
    tensorMap (𝟙 unit) f ≫ exchange unit H' ≫ removal H' =
      (exchange unit H ≫ removal H) ≫ f := by
  rw [← Category.assoc, exchange_natural, Category.assoc, removal_natural, Category.assoc]

/-- Exchanging twice gives the identity. -/
theorem exchange_exchange (H K : SectorObj) : exchange H K ≫ exchange K H = 𝟙 (tensor H K) :=
  hom_ext
    (by simp only [Functor.map_comp, upper_exchange]; exact DefectObj.exchange_exchange _ _)
    (by simp only [Functor.map_comp, lower_exchange]; exact DefectObj.exchange_exchange _ _)
    (operator_ext (space H K) fun _ _ => by simp only [comp_apply, id_apply, exchange_apply])

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon_reassociation (W H K L : SectorObj) :
    tensorMap (reassociation W H K) (𝟙 L) ≫ reassociation W (tensor H K) L ≫
        tensorMap (𝟙 W) (reassociation H K L) =
      reassociation (tensor W H) K L ≫ reassociation W H (tensor K L) :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_reassociation]
        exact DefectObj.pentagon_reassociation _ _ _ _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_reassociation]
        exact DefectObj.pentagon_reassociation _ _ _ _)
    (operator_ext_left (space (tensor (tensor W H) K) L) fun ζ =>
      ext_threefold (u := space W H) (v := space (tensor W H) K) fun ω ξ η => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          tensorCLM_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, comp_apply, tensorMap_apply, id_apply,
          reassociation_apply])

/-- Removing a line in the middle satisfies the triangle. -/
theorem triangle_reassociation (H K : SectorObj) :
    reassociation H unit K ≫ tensorMap (𝟙 H) (exchange unit K ≫ removal K) =
      tensorMap (removal H) (𝟙 K) :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_reassociation, upper_exchange,
          upper_removal]
        exact DefectObj.triangle_reassociation _ _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_reassociation, lower_exchange,
          lower_removal]
        exact DefectObj.triangle_reassociation _ _)
    (ext_threefold (u := space H unit) (v := space (tensor H unit) K) fun _ _ _ => by
      simp only [comp_apply, tensorMap_apply, id_apply, reassociation_apply, exchange_apply,
        removal_apply, tensorVector_smul, smul_tensorVector])

/-- The exchange satisfies the hexagon. -/
theorem hexagon_exchange (H K L : SectorObj) :
    reassociation H K L ≫ exchange H (tensor K L) ≫ reassociation K L H =
      tensorMap (exchange H K) (𝟙 L) ≫ reassociation K H L ≫ tensorMap (𝟙 K) (exchange H L) :=
  hom_ext
    (by simp only [Functor.map_comp, upper_tensorMap, upper_reassociation, upper_exchange]
        exact DefectObj.hexagon_exchange _ _ _)
    (by simp only [Functor.map_comp, lower_tensorMap, lower_reassociation, lower_exchange]
        exact DefectObj.hexagon_exchange _ _ _)
    (ext_threefold (u := space H K) (v := space (tensor H K) L) fun _ _ _ => by
      simp only [comp_apply, tensorMap_apply, id_apply, reassociation_apply, exchange_apply])

/-- The exchange as an isomorphism, its inverse being the exchange back. -/
def exchangeIso (H K : SectorObj) : tensor H K ≅ tensor K H where
  hom := exchange H K
  inv := exchange K H
  hom_inv_id := exchange_exchange H K
  inv_hom_id := exchange_exchange K H

/-- A morphism over isomorphisms of the defects whose map is bijective is an isomorphism. -/
theorem isIso_of_bijective (f : H ⟶ K) (hf : Function.Bijective f.toCLM) : IsIso f := by
  obtain ⟨α, hα, hα'⟩ := f.src.exists_inverse
  obtain ⟨β, hβ, hβ'⟩ := f.tgt.exists_inverse
  obtain ⟨ε, h₁, h₂⟩ := f.upper.exists_inverse hα' hβ'
  obtain ⟨ζ, h₃, h₄⟩ := f.lower.exists_inverse hα' hβ'
  let T := (ContinuousLinearEquiv.ofBijective f.toCLM
    (LinearMap.ker_eq_bot.2 hf.1) (LinearMap.range_eq_top.2 hf.2))
  have hT : ∀ v, T.symm (f.toCLM v) = v := T.symm_apply_apply
  have hT' : ∀ w, f.toCLM (T.symm w) = w := T.apply_symm_apply
  have hw : ∀ J y, f.src.hom J (α.hom J y) = y := fun J y =>
    congrArg (fun γ : NetIso K.src.net K.src.net => γ.hom J y) hα'
  have hb : ∀ J y, f.tgt.hom J (β.hom J y) = y := fun J y =>
    congrArg (fun γ : NetIso K.tgt.net K.tgt.net => γ.hom J y) hβ'
  refine ⟨⟨α, β, ε, ζ, (T.symm : K.sector.sector.space →L[ℂ] H.sector.sector.space),
    fun J h y => ?_, fun J h y => ?_, fun I h y => ?_, fun I h y => ?_⟩,
    SectorHom.ext hα hβ h₁ h₃ (ContinuousLinearMap.ext hT),
    SectorHom.ext hα' hβ' h₂ h₄ (ContinuousLinearMap.ext hT')⟩ <;>
    refine ContinuousLinearMap.ext fun w => hf.1 ((hT' _).trans ?_)
  · refine (Eq.trans ?_ (DFunLike.congr_fun (f.comm_white J h (α.hom J y)) (T.symm w)).symm)
    rw [hw, ContinuousLinearMap.comp_apply, hT']
    rfl
  · refine (Eq.trans ?_ (DFunLike.congr_fun (f.comm_black J h (β.hom J y)) (T.symm w)).symm)
    rw [hb, ContinuousLinearMap.comp_apply, hT']
    rfl
  · refine (Eq.trans ?_ (DFunLike.congr_fun (f.comm_upper I h (ε.hom I y)) (T.symm w)).symm)
    rw [h₂, ContinuousLinearMap.comp_apply, hT']
    rfl
  · refine (Eq.trans ?_ (DFunLike.congr_fun (f.comm_lower I h (ζ.hom I y)) (T.symm w)).symm)
    rw [h₄, ContinuousLinearMap.comp_apply, hT']
    rfl

/-- The map of an exchange is bijective. -/
theorem bijective_exchange (H K : SectorObj) : Function.Bijective (exchange H K).toCLM :=
  Function.bijective_iff_has_inverse.2 ⟨(exchange K H).toCLM,
    fun v => congrArg (fun f : tensor H K ⟶ tensor H K => f.toCLM v) (exchange_exchange H K),
    fun v => congrArg (fun f : tensor K H ⟶ tensor K H => f.toCLM v) (exchange_exchange K H)⟩

/-- Exchanging and moving the brackets twice around undoes a reassociation. -/
theorem reassociation_leftInverse (H K L : SectorObj) :
    (reassociation H K L ≫ exchange H (tensor K L) ≫ reassociation K L H ≫
      exchange K (tensor L H) ≫ reassociation L H K ≫ exchange L (tensor H K)).toCLM =
        ContinuousLinearMap.id ℂ _ :=
  ext_threefold (u := space H K) (v := space (tensor H K) L) fun _ _ _ => by
    simp only [comp_apply, reassociation_apply, exchange_apply, ContinuousLinearMap.id_apply]

/-- The map of a reassociation is injective. -/
theorem injective_reassociation (H K L : SectorObj) :
    Function.Injective (reassociation H K L).toCLM :=
  Function.LeftInverse.injective
    (g := fun v => (exchange H (tensor K L) ≫ reassociation K L H ≫ exchange K (tensor L H) ≫
      reassociation L H K ≫ exchange L (tensor H K)).toCLM v)
    fun v => DFunLike.congr_fun (reassociation_leftInverse H K L) v

/-- The map of a reassociation is bijective. -/
theorem bijective_reassociation (H K L : SectorObj) :
    Function.Bijective (reassociation H K L).toCLM := by
  let g := exchange H (tensor K L) ≫ reassociation K L H ≫ exchange K (tensor L H) ≫
    reassociation L H K ≫ exchange L (tensor H K)
  have hg : Function.Injective g.toCLM :=
    (bijective_exchange L (tensor H K)).1.comp ((injective_reassociation L H K).comp
      ((bijective_exchange K (tensor L H)).1.comp ((injective_reassociation K L H).comp
        (bijective_exchange H (tensor K L)).1)))
  exact ⟨injective_reassociation H K L, fun w => ⟨g.toCLM w,
    hg (DFunLike.congr_fun (reassociation_leftInverse H K L) (g.toCLM w))⟩⟩

/-- The map of the removal of the line is bijective. -/
theorem bijective_removal (H : SectorObj) : Function.Bijective (removal H).toCLM := by
  have h : (space H unit).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (tensorCLM (H := H.sector.sector.space)).flip (unitSpace.symm 1) ∘L (removal H).toCLM =
        ContinuousLinearMap.id ℂ _ := operator_ext (space H unit) fun ξ w => by
    show (space H unit).symm (tensorVector
      ((removal H).toCLM ((space H unit).symm (tensorVector ξ w))) (unitSpace.symm 1)) = _
    rw [removal_apply, smul_tensorVector, ← tensorVector_smul, ← eq_smul_unitSpace]
    rfl
  exact ⟨Function.LeftInverse.injective
      (g := fun ξ => (space H unit).symm (tensorVector ξ (unitSpace.symm 1)))
      fun v => DFunLike.congr_fun h v,
    fun ξ => ⟨(space H unit).symm (tensorVector ξ (unitSpace.symm 1)), by
      rw [removal_apply, LinearIsometryEquiv.apply_symm_apply, one_smul]⟩⟩

/-- The reassociation as an isomorphism. -/
def reassociationIso (H K L : SectorObj) : tensor (tensor H K) L ≅ tensor H (tensor K L) :=
  @asIso _ _ _ _ (reassociation H K L)
    (isIso_of_bijective _ (bijective_reassociation H K L))

/-- The removal of the line as an isomorphism. -/
def removalIso (H : SectorObj) : tensor H unit ≅ H :=
  @asIso _ _ _ _ (removal H) (isIso_of_bijective _ (bijective_removal H))

/-- The operations on sectors. -/
abbrev monoidalStruct : MonoidalCategoryStruct SectorObj where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft H _ _ g := tensorMap (𝟙 H) g
  whiskerRight f K := tensorMap f (𝟙 K)
  tensorUnit := unit
  associator := reassociationIso
  leftUnitor H := exchangeIso unit H ≪≫ removalIso H
  rightUnitor := removalIso

/-- **Sectors form a monoidal category** under the tensor product of Hilbert spaces. -/
abbrev monoidalCategory : MonoidalCategory SectorObj :=
  @MonoidalCategory.ofTensorHom SectorObj _ monoidalStruct tensorMap_id (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) tensorMap_comp reassociation_natural leftRemoval_natural removal_natural
    pentagon_reassociation triangle_reassociation

attribute [local instance] monoidalCategory

/-- **The exchange makes sectors a symmetric monoidal category.** -/
abbrev symmetricCategory : SymmetricCategory SectorObj where
  braiding := exchangeIso
  braiding_naturality_right H _ _ g := exchange_natural (𝟙 H) g
  braiding_naturality_left f L := exchange_natural f (𝟙 L)
  hexagon_forward := hexagon_exchange
  hexagon_reverse H K L := by
    have h : α_ L H K ≪≫ exchangeIso L (H ⊗ K) ≪≫ α_ H K L =
        whiskerRightIso (exchangeIso L H) K ≪≫ α_ H L K ≪≫
          whiskerLeftIso H (exchangeIso L K) := Iso.ext (hexagon_exchange L H K)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
    exact h'
  symmetry := exchange_exchange

attribute [local instance] symmetricCategory FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided

/-- The upper defect respects tensor products strictly. -/
abbrev upperBraided : upperFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f H => by
        erw [Category.comp_id, Category.id_comp]
        exact ((upper_tensorMap f (𝟙 H))).symm
      μIso_hom_natural_right := fun H f => by
        erw [Category.comp_id, Category.id_comp]
        exact ((upper_tensorMap (𝟙 H) f)).symm
      associativity := fun H K L => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id,
          Category.comp_id]
        exact upper_reassociation H K L
      left_unitality := fun H => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, Functor.map_comp,
          upper_exchange, upper_removal]
        rfl
      right_unitality := fun H => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (upper_removal H).symm }
  braided H K := (Category.id_comp _).trans
    ((upper_exchange H K).trans (Category.comp_id _).symm)

/-- The lower defect respects tensor products strictly. -/
abbrev lowerBraided : lowerFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f H => by
        erw [Category.comp_id, Category.id_comp]
        exact ((lower_tensorMap f (𝟙 H))).symm
      μIso_hom_natural_right := fun H f => by
        erw [Category.comp_id, Category.id_comp]
        exact ((lower_tensorMap (𝟙 H) f)).symm
      associativity := fun H K L => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id,
          Category.comp_id]
        exact lower_reassociation H K L
      left_unitality := fun H => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, Functor.map_comp,
          lower_exchange, lower_removal]
        rfl
      right_unitality := fun H => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (lower_removal H).symm }
  braided H K := (Category.id_comp _).trans
    ((lower_exchange H K).trans (Category.comp_id _).symm)

end FieldTheoryResults.ConformalNets.SectorObj
