import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ActionPair
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeRelativeTensor

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra

open FreeModules

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

/-- The right action is natural in maps of modules. -/
theorem rightAct_natural {M N : Mod D 𝔸.obj.1} (f : M ⟶ N) :
    f.hom ▷ 𝔸.obj.1 ≫ 𝔸.rightAct N = 𝔸.rightAct M ≫ f.hom := by
  have C5 : f.hom ▷ 𝔸.obj.1 ≫ (𝔸.obj.2.β N.X).inv = (𝔸.obj.2.β M.X).inv ≫ 𝔸.obj.1 ◁ f.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  have hf : 𝔸.obj.1 ◁ f.hom ≫ ModObj.smul (M := 𝔸.obj.1) (X := N.X) =
      ModObj.smul (M := 𝔸.obj.1) (X := M.X) ≫ f.hom :=
    (IsModHom.smul_hom (A := 𝔸.obj.1) (f := f.hom)).symm
  unfold rightAct
  rw [reassoc_of% C5, hf, Category.assoc]

/-- The first map of the pair of (68) is natural in maps of modules. -/
theorem pairL_natural {M M' N N' : Mod D 𝔸.obj.1} (f : M ⟶ M') (g : N ⟶ N') :
    𝔸.pairL M N ≫ (f.hom ⊗ₘ g.hom) = ((f.hom ▷ 𝔸.obj.1) ⊗ₘ g.hom) ≫ 𝔸.pairL M' N' := by
  have h := 𝔸.rightAct_natural f
  calc 𝔸.rightAct M ▷ N.X ≫ (f.hom ⊗ₘ g.hom) = (𝔸.rightAct M ≫ f.hom) ⊗ₘ g.hom := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    _ = (f.hom ▷ 𝔸.obj.1 ≫ 𝔸.rightAct M') ⊗ₘ g.hom := by rw [h]
    _ = ((f.hom ▷ 𝔸.obj.1) ⊗ₘ g.hom) ≫ 𝔸.rightAct M' ▷ N'.X := by
        rw [← tensorHom_id (𝔸.rightAct M') N'.X, tensorHom_comp_tensorHom, Category.comp_id]

/-- The second map of the pair of (68) is natural in maps of modules. -/
theorem pairR_natural {M M' N N' : Mod D 𝔸.obj.1} (f : M ⟶ M') (g : N ⟶ N') :
    𝔸.pairR M N ≫ (f.hom ⊗ₘ g.hom) = ((f.hom ▷ 𝔸.obj.1) ⊗ₘ g.hom) ≫ 𝔸.pairR M' N' := by
  have hg : ModObj.smul (M := 𝔸.obj.1) (X := N.X) ≫ g.hom =
      𝔸.obj.1 ◁ g.hom ≫ ModObj.smul (M := 𝔸.obj.1) (X := N'.X) :=
    IsModHom.smul_hom (A := 𝔸.obj.1) (f := g.hom)
  rw [pairR, pairR, ← id_tensorHom, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, hg, ← tensorHom_id, associator_naturality_assoc, tensorHom_comp_tensorHom,
    Category.comp_id]
  simp only [id_tensorHom]

/-- The split coequalizer `M ⊗ (A ⊗ Y) ⟶ M ⊗ Y`, `m ⊗ (a ⊗ y) ↦ m a ⊗ y`. -/
def nuG (M : Mod D 𝔸.obj.1) (Y : D) : M.X ⊗ (𝔸.obj.1 ⊗ Y) ⟶ M.X ⊗ Y :=
  (α_ M.X 𝔸.obj.1 Y).inv ≫ 𝔸.rightAct M ▷ Y

/-- `nuG` is natural in maps of modules. -/
theorem nuG_natural {M M' : Mod D 𝔸.obj.1} (f : M ⟶ M') (Y : D) :
    f.hom ▷ (𝔸.obj.1 ⊗ Y) ≫ 𝔸.nuG M' Y = 𝔸.nuG M Y ≫ f.hom ▷ Y := by
  rw [nuG, nuG, associator_inv_naturality_left_assoc, ← comp_whiskerRight, rightAct_natural,
    comp_whiskerRight, Category.assoc]

/-- `ν X Y : (A ⊗ X) ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y)`, `(a x)(a' y) ↦ (a a') (x y)`: the relative tensor
product of two free modules. -/
def nu (X Y : FreeModules 𝔸) : ((toMod 𝔸).obj X).X ⊗ ((toMod 𝔸).obj Y).X ⟶
    ((toMod 𝔸).obj (X ⊗ Y)).X :=
  𝔸.nuG ((toMod 𝔸).obj X) Y.obj ≫ (α_ 𝔸.obj.1 X.obj Y.obj).hom

/-- `ν X Y` is a split coequalizer of the pair of (68) (no separability). -/
def nu_isSplitCoequalizer (X Y : FreeModules 𝔸) :
    IsSplitCoequalizer (𝔸.pairL ((toMod 𝔸).obj X) ((toMod 𝔸).obj Y))
      (𝔸.pairR ((toMod 𝔸).obj X) ((toMod 𝔸).obj Y)) (𝔸.nu X Y) :=
  (CategoryTheory.isSplitCoequalizer_free 𝔸.obj.1 (𝔸.rightAct ((toMod 𝔸).obj X))
    (𝔸.rightAction_assoc _) (𝔸.rightAction_one _) Y.obj).compIso (α_ 𝔸.obj.1 X.obj Y.obj)

/-- `ν` is natural in maps of free modules on the left. -/
theorem nu_natural_left {X X' : FreeModules 𝔸} (g : X ⟶ X') (Y : FreeModules 𝔸) :
    ((toMod 𝔸).map g).hom ▷ ((toMod 𝔸).obj Y).X ≫ 𝔸.nu X' Y =
      𝔸.nu X Y ≫ ((toMod 𝔸).map (g ▷ Y)).hom := by
  have h := 𝔸.nuG_natural ((toMod 𝔸).map g) Y.obj
  have h2 : ((toMod 𝔸).map g).hom ▷ Y.obj ≫ (α_ 𝔸.obj.1 X'.obj Y.obj).hom =
      (α_ 𝔸.obj.1 X.obj Y.obj).hom ≫ ((toMod 𝔸).map (g ▷ Y)).hom := by
    change (𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ X'.obj) ▷ Y.obj ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ 𝔸.obj.1 ◁ (g.hom ▷ Y.obj ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        μ[𝔸.obj.1] ▷ (X'.obj ⊗ Y.obj)
    monoidal
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

/-- The unit `𝟙 ⟶ A ⊗ 𝟙` of the free module on `𝟙`. -/
def unitMap : 𝟙_ D ⟶ ((toMod 𝔸).obj (𝟙_ (FreeModules 𝔸))).X :=
  (λ_ (𝟙_ D)).inv ≫ η[𝔸.obj.1] ▷ 𝟙_ D

/-- The five identities of `ν` used by the comparison: naturality on the right, associativity
(against `toMod` of the associator of `FreeModules`), the two unit laws, and `A`-linearity for the
action through the first factor. All are identities of `D` about `μ`, `η` and the half-braiding. -/
structure FreeFacts : Prop where
  /-- `ν` is natural in maps of free modules on the right. -/
  nu_natural_right : ∀ (X : FreeModules 𝔸) {Y Y' : FreeModules 𝔸} (h : Y ⟶ Y'),
    ((toMod 𝔸).obj X).X ◁ ((toMod 𝔸).map h).hom ≫ 𝔸.nu X Y' =
      𝔸.nu X Y ≫ ((toMod 𝔸).map (X ◁ h)).hom
  /-- `ν` is associative. -/
  nu_assoc : ∀ X₁ X₂ X₃ : FreeModules 𝔸,
    𝔸.nu X₁ X₂ ▷ ((toMod 𝔸).obj X₃).X ≫ 𝔸.nu (X₁ ⊗ X₂) X₃ ≫
      ((toMod 𝔸).map (α_ X₁ X₂ X₃).hom).hom =
    (α_ _ _ _).hom ≫ ((toMod 𝔸).obj X₁).X ◁ 𝔸.nu X₂ X₃ ≫ 𝔸.nu X₁ (X₂ ⊗ X₃)
  /-- Left unit law of `ν`. -/
  nu_leftUnit : ∀ X : FreeModules 𝔸,
    𝔸.unitMap ▷ ((toMod 𝔸).obj X).X ≫ 𝔸.nu (𝟙_ _) X ≫ ((toMod 𝔸).map (λ_ X).hom).hom =
      (λ_ _).hom
  /-- Right unit law of `ν`. -/
  nu_rightUnit : ∀ X : FreeModules 𝔸,
    ((toMod 𝔸).obj X).X ◁ 𝔸.unitMap ≫ 𝔸.nu X (𝟙_ _) ≫ ((toMod 𝔸).map (ρ_ X).hom).hom =
      (ρ_ _).hom
  /-- `ν` is `A`-linear for the action through the first factor. -/
  smul_nu : ∀ X Y : FreeModules 𝔸,
    𝔸.obj.1 ◁ 𝔸.nu X Y ≫ ModObj.smul (M := 𝔸.obj.1) (X := ((toMod 𝔸).obj (X ⊗ Y)).X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := ((toMod 𝔸).obj X).X) ▷ _ ≫ 𝔸.nu X Y

/-- `ν` is natural in maps of free modules on both sides (given `FreeFacts`). -/
theorem nu_natural (hF : 𝔸.FreeFacts) {X X' Y Y' : FreeModules 𝔸} (g : X ⟶ X') (h : Y ⟶ Y') :
    (((toMod 𝔸).map g).hom ⊗ₘ ((toMod 𝔸).map h).hom) ≫ 𝔸.nu X' Y' =
      𝔸.nu X Y ≫ ((toMod 𝔸).map (g ⊗ₘ h)).hom := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hF.nu_natural_right,
    reassoc_of% (𝔸.nu_natural_left g Y), MonoidalCategory.tensorHom_def, Functor.map_comp,
    Mod.comp_hom']

end CategoryTheory.CentralCommAlgebra
