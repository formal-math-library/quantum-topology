import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.VectAction.Sanity


namespace VectActionTests
open CategoryTheory MonoidalCategory MonoidalLeftAction LinearFinColimCat

noncomputable def fgHomLinear (X Y : FGModuleCat.{0} ℂ) : (X ⟶ Y) ≃ₗ[ℂ] (X →ₗ[ℂ] Y) :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv

theorem fgHomLinear_comp (X Y Z : FGModuleCat.{0} ℂ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    fgHomLinear X Z (f ≫ g) = fgHomLinear Y Z g ∘ₗ fgHomLinear X Y f := rfl

theorem fgHomLinear_id (X : FGModuleCat.{0} ℂ) : fgHomLinear X X (𝟙 X) = LinearMap.id := rfl

noncomputable def pointHom (V : FGModuleCat.{0} ℂ) : V →ₗ[ℂ] (𝟙_ (FGModuleCat.{0} ℂ) ⟶ V) :=
  (fgHomLinear _ V).symm.toLinearMap ∘ₗ (LinearMap.ringLmapEquivSelf ℂ ℂ V).symm.toLinearMap

noncomputable def fgBasis (V : FGModuleCat.{0} ℂ) :
    Module.Basis (Fin (Module.finrank ℂ V)) ℂ V :=
  Module.finBasis ℂ V

noncomputable def coordHom (V : FGModuleCat.{0} ℂ) (i : Fin (Module.finrank ℂ V)) :
    V ⟶ 𝟙_ (FGModuleCat.{0} ℂ) :=
  (fgHomLinear V _).symm ((fgBasis V).coord i)

theorem pointHom_comp (V W : FGModuleCat.{0} ℂ) (v : V) (φ : V ⟶ W) :
    pointHom V v ≫ φ = pointHom W (φ.hom.hom v) := by
  apply (fgHomLinear _ _).injective
  apply LinearMap.ext_ring
  rw [fgHomLinear_comp]
  simp [pointHom]
  rfl

theorem pointHom_comp_coordHom (V : FGModuleCat.{0} ℂ) (v : V) (i : Fin (Module.finrank ℂ V)) :
    pointHom V v ≫ coordHom V i = ((fgBasis V).coord i v) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := by
  apply (fgHomLinear _ _).injective
  apply LinearMap.ext_ring
  rw [fgHomLinear_comp, map_smul, fgHomLinear_id]
  simp [pointHom, coordHom]

theorem sum_coordHom_comp_pointHom (V : FGModuleCat.{0} ℂ) :
    ∑ i, coordHom V i ≫ pointHom V (fgBasis V i) = 𝟙 V := by
  apply (fgHomLinear _ _).injective
  apply LinearMap.ext
  intro v
  simp only [map_sum, fgHomLinear_comp, fgHomLinear_id, LinearMap.sum_apply]
  simp [pointHom, coordHom]

section LinearAction

variable {C : LinearFinColimCat.{0}} [MonoidalLeftAction (FGModuleCat.{0} ℂ) C.carrier]
  (hL : IsLinearLeftAction ℂ (FGModuleCat.{0} ℂ) C.carrier)

noncomputable def actionHomLeftAddHom {V W : FGModuleCat.{0} ℂ} (c : C.carrier) :
    (V ⟶ W) →+ (V ⊙ₗ c ⟶ W ⊙ₗ c) :=
  AddMonoidHom.mk' (fun φ => φ ⊵ₗ c) (fun φ ψ => hL.add_actionHomLeft φ ψ c)

noncomputable def copowerTranspose (V : FGModuleCat.{0} ℂ) (c d : C.carrier)
    (f : V ⊙ₗ c ⟶ d) : V →ₗ[ℂ] (c ⟶ d) where
  toFun v := (λₗ[FGModuleCat.{0} ℂ] c).inv ≫ (pointHom V v ⊵ₗ c) ≫ f
  map_add' v w := by
    simp only [map_add, hL.add_actionHomLeft, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a v := by
    simp only [map_smul, hL.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

noncomputable def copowerUntranspose (V : FGModuleCat.{0} ℂ) (c d : C.carrier)
    (g : V →ₗ[ℂ] (c ⟶ d)) : V ⊙ₗ c ⟶ d :=
  ∑ i, (coordHom V i ⊵ₗ c) ≫ (λₗ[FGModuleCat.{0} ℂ] c).hom ≫ g (fgBasis V i)

noncomputable def copowerHomEquivOfIsLinear (V : FGModuleCat.{0} ℂ) (c d : C.carrier) :
    (V ⊙ₗ c ⟶ d) ≃ₗ[ℂ] (V →ₗ[ℂ] (c ⟶ d)) where
  toFun := copowerTranspose hL V c d
  invFun := copowerUntranspose V c d
  map_add' f g := by
    ext v
    simp [copowerTranspose, Preadditive.comp_add]
  map_smul' a f := by
    ext v
    simp [copowerTranspose, Linear.comp_smul]
  left_inv f := by
    simp only [copowerUntranspose, copowerTranspose, LinearMap.coe_mk, AddHom.coe_mk,
      Iso.hom_inv_id_assoc]
    simp only [← comp_actionHomLeft_assoc, ← Preadditive.sum_comp]
    have := map_sum (actionHomLeftAddHom hL c)
      (fun i => coordHom V i ≫ pointHom V (fgBasis V i)) Finset.univ
    simp only [actionHomLeftAddHom, AddMonoidHom.mk'_apply] at this
    rw [← this, sum_coordHom_comp_pointHom, id_actionHomLeft, Category.id_comp]
  right_inv g := by
    ext v
    simp only [copowerUntranspose, copowerTranspose, LinearMap.coe_mk, AddHom.coe_mk,
      Preadditive.comp_sum]
    simp only [← comp_actionHomLeft_assoc, pointHom_comp_coordHom, hL.smul_actionHomLeft,
      id_actionHomLeft, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.inv_hom_id_assoc]
    simp only [Module.Basis.coord_apply]
    conv_rhs => rw [← (fgBasis V).sum_repr v, map_sum]
    simp only [map_smul]

end LinearAction

noncomputable def vectActionOfIsLinear (C : LinearFinColimCat.{0})
    [inst : MonoidalLeftAction (FGModuleCat.{0} ℂ) C.carrier]
    (hL : IsLinearLeftAction ℂ (FGModuleCat.{0} ℂ) C.carrier) : VectAction C where
  action := inst
  isLinear := hL
  homEquiv := copowerHomEquivOfIsLinear hL
  homEquiv_naturality V c d d' f g := by
    ext v
    simp [copowerHomEquivOfIsLinear, copowerTranspose, Linear.rightComp]
  homEquiv_naturality_left {V V'} φ c d f := by
    ext v
    simp only [copowerHomEquivOfIsLinear, copowerTranspose, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      ← comp_actionHomLeft_assoc, pointHom_comp]
  homEquiv_naturality_right V c c' h d f := by
    ext v
    simp only [copowerHomEquivOfIsLinear, copowerTranspose, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      Linear.leftComp_apply]
    rw [← action_exchange_assoc, unit_actionHomRight_assoc, Iso.inv_hom_id_assoc]

theorem exists_vectAction_iff_isLinear (C : LinearFinColimCat.{0})
    (inst : MonoidalLeftAction (FGModuleCat.{0} ℂ) C.carrier) :
    (∃ A : VectAction C, A.action = inst) ↔
      @IsLinearLeftAction ℂ _ (FGModuleCat.{0} ℂ) _ _ _ _ C.carrier _ _ _ _ _ inst := by
  constructor
  · rintro ⟨A, rfl⟩
    exact A.isLinear
  · intro hL
    exact ⟨@vectActionOfIsLinear C inst hL, rfl⟩

theorem vectActionOfIsLinear_homEquiv_unit_one (C : LinearFinColimCat.{0})
    [MonoidalLeftAction (FGModuleCat.{0} ℂ) C.carrier]
    (hL : IsLinearLeftAction ℂ (FGModuleCat.{0} ℂ) C.carrier) (c d : C.carrier)
    (f : 𝟙_ (FGModuleCat.{0} ℂ) ⊙ₗ c ⟶ d) :
    (vectActionOfIsLinear C hL).homEquiv (𝟙_ _) c d f (1 : ℂ) =
      (λₗ[FGModuleCat.{0} ℂ] c).inv ≫ f := by
  have h1 : pointHom (𝟙_ (FGModuleCat.{0} ℂ)) (1 : ℂ) = 𝟙 _ := by
    apply (fgHomLinear _ _).injective
    apply LinearMap.ext_ring
    rw [fgHomLinear_id]
    simp [pointHom]
  change (λₗ[FGModuleCat.{0} ℂ] c).inv ≫ (pointHom _ (1 : ℂ) ⊵ₗ c) ≫ f = _
  rw [h1, id_actionHomLeft, Category.id_comp]

@[instance_reducible]
def constAction : MonoidalLeftAction (FGModuleCat.{0} ℂ) vect.carrier where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

theorem not_exists_vectAction_constAction :
    ¬ ∃ A : VectAction vect, A.action = constAction := by
  rw [exists_vectAction_iff_isLinear]
  intro h
  have h2 := h.add_actionHomLeft (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 _) (𝟙_ (FGModuleCat.{0} ℂ))
  change (𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _) =
    (𝟙 _ : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _) + (𝟙 _ : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _) at h2
  have h3 := congrArg (fun f => fgHomLinear _ _ f (1 : ℂ)) h2
  simp only [map_add, LinearMap.add_apply, fgHomLinear_id, LinearMap.id_apply] at h3
  norm_num at h3

end VectActionTests
