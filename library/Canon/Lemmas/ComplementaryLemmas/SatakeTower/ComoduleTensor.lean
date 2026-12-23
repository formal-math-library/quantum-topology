import Canon.RepresentationTheory.GeometricLanglands.Satake.Tannakian
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The tensor category of equivariant comodules

The comodules over a commutative Hopf algebra `H` in representations of a group `W` form a monoidal
category, and the forgetful functor to representations of `W` is strictly monoidal.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace ComplementaryLemmas.SatakeTower

section ComodMonoidal

open HopfAlgebra

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H]

/-- The tensor coaction is natural in comodule maps. -/
theorem tensorCoaction_map {X X' Y Y' : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup X']
    [Module Λ X'] [AddCommGroup Y] [Module Λ Y] [AddCommGroup Y'] [Module Λ Y']
    (πX : X →ₗ[Λ] X ⊗[Λ] H) (πX' : X' →ₗ[Λ] X' ⊗[Λ] H) (πY : Y →ₗ[Λ] Y ⊗[Λ] H)
    (πY' : Y' →ₗ[Λ] Y' ⊗[Λ] H) (f : X →ₗ[Λ] X') (g : Y →ₗ[Λ] Y')
    (hf : πX' ∘ₗ f = f.rTensor H ∘ₗ πX) (hg : πY' ∘ₗ g = g.rTensor H ∘ₗ πY) :
    Bialgebra.tensorCoaction πX' πY' ∘ₗ TensorProduct.map f g =
      (TensorProduct.map f g).rTensor H ∘ₗ Bialgebra.tensorCoaction πX πY := by
  refine TensorProduct.ext' fun x y => ?_
  have ex : πX' (f x) = f.rTensor H (πX x) := LinearMap.congr_fun hf x
  have ey : πY' (g y) = g.rTensor H (πY y) := LinearMap.congr_fun hg y
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, ex, ey]
  generalize πX x = a
  generalize πY y = b
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  | tmul x h =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, TensorProduct.tmul_add, hb, hb']
    | tmul y h' => simp

/-- The tensor coaction is associative. -/
theorem tensorCoaction_assoc {X Y Z : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup Y]
    [Module Λ Y] [AddCommGroup Z] [Module Λ Z]
    (πX : X →ₗ[Λ] X ⊗[Λ] H) (πY : Y →ₗ[Λ] Y ⊗[Λ] H) (πZ : Z →ₗ[Λ] Z ⊗[Λ] H) :
    Bialgebra.tensorCoaction πX (Bialgebra.tensorCoaction πY πZ) ∘ₗ
        (TensorProduct.assoc Λ X Y Z).toLinearMap =
      (TensorProduct.assoc Λ X Y Z).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction (Bialgebra.tensorCoaction πX πY) πZ := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  generalize πX x = a
  generalize πY y = b
  generalize πZ z = c
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  | tmul x h =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hb, hb']
    | tmul y h' =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' => simp only [map_add, TensorProduct.tmul_add, hc, hc']
      | tmul z h'' => simp [mul_assoc]

/-- The tensor coaction with the unit coaction on the left. -/
theorem tensorCoaction_lid {X : Type} [AddCommGroup X] [Module Λ X] (πX : X →ₗ[Λ] X ⊗[Λ] H) :
    πX ∘ₗ (TensorProduct.lid Λ X).toLinearMap =
      (TensorProduct.lid Λ X).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction ((TensorProduct.mk Λ Λ H).flip 1) πX := by
  refine TensorProduct.ext' fun r x => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, map_smul]
  generalize πX x = b
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, TensorProduct.tmul_add, smul_add, hb, hb']
  | tmul y h => simp [TensorProduct.smul_tmul']

/-- The tensor coaction with the unit coaction on the right. -/
theorem tensorCoaction_rid {X : Type} [AddCommGroup X] [Module Λ X] (πX : X →ₗ[Λ] X ⊗[Λ] H) :
    πX ∘ₗ (TensorProduct.rid Λ X).toLinearMap =
      (TensorProduct.rid Λ X).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction πX ((TensorProduct.mk Λ Λ H).flip 1) := by
  refine TensorProduct.ext' fun x r => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, map_smul]
  generalize πX x = b
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, TensorProduct.add_tmul, smul_add, hb, hb']
  | tmul y h => simp [TensorProduct.smul_tmul']

end ComodMonoidal

section ComodCat

open HopfAlgebra

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H] {W : Type} [Group W]
  {act : W →* (H ≃ₐ[Λ] H)}

/-- An isomorphism of representations compatible with the coactions is an isomorphism of
comodules. -/
def comodIsoMk {M N : EquivariantComodule act} (e : M.V ≅ N.V)
    (h : N.comodule.coact ∘ₗ e.hom.hom.toLinearMap =
      e.hom.hom.toLinearMap.rTensor H ∘ₗ M.comodule.coact) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have hi : ∀ x, e.inv.hom (e.hom.hom x) = x := fun x =>
      congrArg (fun f => f.hom x) e.hom_inv_id
    have hi' : ∀ y, e.hom.hom (e.inv.hom y) = y := fun y =>
      congrArg (fun f => f.hom y) e.inv_hom_id
    have h1 : e.inv.hom.toLinearMap ∘ₗ e.hom.hom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => hi x
    refine LinearMap.ext fun y => ?_
    calc M.comodule.coact (e.inv.hom y)
        = (e.inv.hom.toLinearMap.rTensor H ∘ₗ e.hom.hom.toLinearMap.rTensor H)
            (M.comodule.coact (e.inv.hom y)) := by
          rw [← LinearMap.rTensor_comp, h1, LinearMap.rTensor_id]; rfl
      _ = e.inv.hom.toLinearMap.rTensor H
            ((N.comodule.coact ∘ₗ e.hom.hom.toLinearMap) (e.inv.hom y)) := by
          rw [h]; rfl
      _ = _ := by
          change e.inv.hom.toLinearMap.rTensor H (N.comodule.coact (e.hom.hom (e.inv.hom y))) = _
          rw [hi']
          rfl⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The identity is a map of comodules. -/
theorem coact_id (M : EquivariantComodule act) :
    M.comodule.coact ∘ₗ (LinearMap.id : M.V →ₗ[Λ] M.V) =
      (LinearMap.id : M.V →ₗ[Λ] M.V).rTensor H ∘ₗ M.comodule.coact := by
  rw [LinearMap.rTensor_id]
  rfl

/-- The tensor structure of `Rep(Spec H ⋊ W)`, lifted from `Rep_W(Λ)`. -/
instance comodMonoidalStruct : MonoidalCategoryStruct (EquivariantComodule act) where
  tensorObj := EquivariantComodule.tensorObj
  whiskerLeft M N N' f := ⟨M.V ◁ f.1, tensorCoaction_map M.comodule.coact M.comodule.coact
    N.comodule.coact N'.comodule.coact LinearMap.id f.1.hom.toLinearMap (coact_id M) f.2⟩
  whiskerRight {M M'} f N := ⟨f.1 ▷ N.V, tensorCoaction_map M.comodule.coact M'.comodule.coact
    N.comodule.coact N.comodule.coact f.1.hom.toLinearMap LinearMap.id f.2 (coact_id N)⟩
  tensorHom {M M' N N'} f g := ⟨f.1 ⊗ₘ g.1, tensorCoaction_map M.comodule.coact
    M'.comodule.coact N.comodule.coact N'.comodule.coact f.1.hom.toLinearMap g.1.hom.toLinearMap
    f.2 g.2⟩
  tensorUnit := EquivariantComodule.tensorUnitObj act
  associator M N P := comodIsoMk (α_ M.V N.V P.V)
    (tensorCoaction_assoc M.comodule.coact N.comodule.coact P.comodule.coact)
  leftUnitor M := comodIsoMk (λ_ M.V) (tensorCoaction_lid M.comodule.coact)
  rightUnitor M := comodIsoMk (ρ_ M.V) (tensorCoaction_rid M.comodule.coact)

instance : (EquivariantComodule.forget act).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- `Rep(Spec H ⋊ W)` is monoidal, the forgetful functor to `Rep_W(Λ)` strictly monoidal. -/
instance comodMonoidal : MonoidalCategory (EquivariantComodule act) :=
  Monoidal.induced (EquivariantComodule.forget act)
    { μIso := fun _ _ => Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      εIso := Iso.refl _
      associator_eq := fun X Y Z => by
        change (α_ X.V Y.V Z.V).hom = 𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V : Rep.{0} Λ W) ▷ Z.V) ≫
          (α_ X.V Y.V Z.V).hom ≫
          ((𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V : Rep.{0} Λ W)) ≫ 𝟙 _)
        simp
      leftUnitor_eq := fun X => by
        change (λ_ X.V).hom = 𝟙 _ ≫ (𝟙 (𝟙_ (Rep.{0} Λ W)) ▷ X.V) ≫ (λ_ X.V).hom
        simp
      rightUnitor_eq := fun X => by
        change (ρ_ X.V).hom = 𝟙 _ ≫ (X.V ◁ 𝟙 (𝟙_ (Rep.{0} Λ W))) ≫ (ρ_ X.V).hom
        simp }

/-- Comodules internal to `Rep_W(Λ)` form a monoidal full subcategory. -/
instance comodCont_isMonoidal [TopologicalSpace Λ] [TopologicalSpace W]
    [(Rep.continuousObjects Λ W).IsMonoidal] :
    ((Rep.continuousObjects Λ W).inverseImage (EquivariantComodule.forget act)).IsMonoidal where
  prop_unit := (Rep.continuousObjects Λ W).prop_unit
  prop_tensor _ _ hX hY := (Rep.continuousObjects Λ W).prop_tensor hX hY

end ComodCat

end ComplementaryLemmas.SatakeTower
