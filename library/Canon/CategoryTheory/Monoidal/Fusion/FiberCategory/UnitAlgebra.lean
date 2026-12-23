import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ActionPair
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra

variable (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]

/-- The unit `𝟙` of `Z(D)` with its unit algebra structure: the smallest central commutative
algebra (`A = Fun(1)`). See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered. -/
def unitAlgebra : CentralCommAlgebra D where
  obj := 𝟙_ (Center D)
  monObj := (inferInstance : MonObj (𝟙_ D))
  mul_central U := by
    change (λ_ (𝟙_ D)).hom ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) = (α_ _ _ _).hom ≫
      𝟙_ D ◁ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (α_ _ _ _).inv ≫ ((λ_ U).hom ≫ (ρ_ U).inv) ▷ 𝟙_ D ≫
        (α_ _ _ _).hom ≫ U ◁ (λ_ (𝟙_ D)).hom
    monoidal
  one_central U := by
    change 𝟙 (𝟙_ D) ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ 𝟙 (𝟙_ D)
    monoidal
  mul_comm := by
    change ((ρ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).inv) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom
    monoidal

variable {D}

/-- Over `A = 𝟙` every module acts by `λ` (unit law, `η = 𝟙`). -/
theorem unitAlgebra_smul_eq (M : Mod D (unitAlgebra D).obj.1) :
    ModObj.smul (M := (unitAlgebra D).obj.1) (X := M.X) = (λ_ M.X).hom := by
  have h := ModObj.one_smul (M := (unitAlgebra D).obj.1) M.X
  change 𝟙 (𝟙_ D) ▷ M.X ≫ ModObj.smul (M := (unitAlgebra D).obj.1) (X := M.X) =
    (λ_ M.X).hom at h
  rw [MonoidalCategory.id_whiskerRight] at h
  exact (Category.id_comp _).symm.trans h

/-- Over `A = 𝟙` the right action is `ρ`. -/
theorem unitAlgebra_rightAct (M : Mod D (unitAlgebra D).obj.1) :
    (unitAlgebra D).rightAct M = (ρ_ M.X).hom := by
  unfold rightAct
  rw [unitAlgebra_smul_eq]
  change ((λ_ M.X) ≪≫ (ρ_ M.X).symm).inv ≫ (λ_ M.X).hom = (ρ_ M.X).hom
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The `𝟙`-module structure `λ` on any object. -/
@[instance_reducible]
def unitModObj (X : D) : ModObj (unitAlgebra D).obj.1 X where
  smul := (λ_ X).hom
  one_smul := by
    change 𝟙 (𝟙_ D) ▷ X ≫ (λ_ X).hom = (λ_ X).hom
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  mul_smul := by
    change (λ_ (𝟙_ D)).hom ▷ X ≫ (λ_ X).hom = (α_ _ _ _).hom ≫ 𝟙_ D ◁ (λ_ X).hom ≫ (λ_ X).hom
    monoidal

/-- The `𝟙`-module `X` (acting by `λ`). -/
def unitMod (X : D) : Mod D (unitAlgebra D).obj.1 :=
  letI := unitModObj X
  ⟨X⟩

/-- Over `A = 𝟙` every map of `D` is a map of modules. -/
def unitHom {M N : Mod D (unitAlgebra D).obj.1} (f : M.X ⟶ N.X) : M ⟶ N :=
  Mod.Hom.mk' f (by
    change ModObj.smul (M := (unitAlgebra D).obj.1) (X := M.X) ≫ f =
      𝟙_ D ◁ f ≫ ModObj.smul (M := (unitAlgebra D).obj.1) (X := N.X)
    rw [unitAlgebra_smul_eq, unitAlgebra_smul_eq]
    exact (leftUnitor_naturality f).symm)

/-- Over `A = 𝟙` every isomorphism of `D` is one of modules. -/
def unitIsoOf {M N : Mod D (unitAlgebra D).obj.1} (e : M.X ≅ N.X) : M ≅ N where
  hom := unitHom e.hom
  inv := unitHom e.inv
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

/-- The evident tensor data on `Mod D 𝟙`: that of `D`. -/
@[instance_reducible]
def evidentStruct : MonoidalCategoryStruct (Mod D (unitAlgebra D).obj.1) where
  tensorObj M N := unitMod (M.X ⊗ N.X)
  whiskerLeft M _ _ f := unitHom (M.X ◁ f.hom)
  whiskerRight f N := unitHom (f.hom ▷ N.X)
  tensorHom f g := unitHom (f.hom ⊗ₘ g.hom)
  tensorUnit := unitMod (𝟙_ D)
  associator M N P := unitIsoOf (α_ M.X N.X P.X)
  leftUnitor M := unitIsoOf (λ_ M.X)
  rightUnitor M := unitIsoOf (ρ_ M.X)

/-- The evident monoidal structure on `Mod D 𝟙`: every law is the law of `D` on the underlying
maps. -/
@[instance_reducible]
def evidentMonoidal : MonoidalCategory (Mod D (unitAlgebra D).obj.1) :=
  letI := evidentStruct (D := D)
  { toMonoidalCategoryStruct := evidentStruct
    tensorHom_def := fun f g => Mod.hom_ext _ _ (MonoidalCategory.tensorHom_def f.hom g.hom)
    id_tensorHom_id := fun X Y => Mod.hom_ext _ _ (MonoidalCategory.id_tensorHom_id X.X Y.X)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Mod.hom_ext _ _
      (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
    whiskerLeft_id := fun X Y => Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id X.X Y.X)
    id_whiskerRight := fun X Y => Mod.hom_ext _ _ (MonoidalCategory.id_whiskerRight X.X Y.X)
    associator_naturality := fun f₁ f₂ f₃ => Mod.hom_ext _ _
      (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
    leftUnitor_naturality := fun f => Mod.hom_ext _ _
      (MonoidalCategory.leftUnitor_naturality f.hom)
    rightUnitor_naturality := fun f => Mod.hom_ext _ _
      (MonoidalCategory.rightUnitor_naturality f.hom)
    pentagon := fun W X Y Z => Mod.hom_ext _ _ (MonoidalCategory.pentagon W.X X.X Y.X Z.X)
    triangle := fun X Y => Mod.hom_ext _ _ (MonoidalCategory.triangle X.X Y.X) }

/-- Over `A = 𝟙` the two maps of the pair of (68) agree (the triangle axiom). -/
theorem unitAlgebra_pair_eq (M₁ M₂ : Mod D (unitAlgebra D).obj.1) :
    (unitAlgebra D).pairL M₁ M₂ = (unitAlgebra D).pairR M₁ M₂ := by
  rw [pairL, pairR, unitAlgebra_rightAct, unitAlgebra_smul_eq]
  exact (triangle M₁.X M₂.X).symm

/-- Over `A = 𝟙` the second map of the pair is split by `m ⊗ n ↦ (m ⊗ 1) ⊗ n`. -/
theorem unitAlgebra_pairR_split (M₁ M₂ : Mod D (unitAlgebra D).obj.1) :
    (M₁.X ◁ (λ_ M₂.X).inv ≫ (α_ _ _ _).inv) ≫ (unitAlgebra D).pairR M₁ M₂ = 𝟙 _ := by
  rw [pairR, unitAlgebra_smul_eq]
  change (M₁.X ◁ (λ_ M₂.X).inv ≫ (α_ M₁.X (𝟙_ D) M₂.X).inv) ≫ (α_ M₁.X (𝟙_ D) M₂.X).hom ≫
    M₁.X ◁ (λ_ M₂.X).hom = 𝟙 _
  monoidal

end CategoryTheory.CentralCommAlgebra
