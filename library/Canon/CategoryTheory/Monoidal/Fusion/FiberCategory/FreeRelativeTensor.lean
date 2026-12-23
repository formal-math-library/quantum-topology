import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.RelativeTensorPair

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory

section Generic

variable {C : Type u₁} [Category.{v₁} C]

/-- A split coequalizer stays split after composing the projection with an isomorphism. -/
def IsSplitCoequalizer.compIso {X Y Z Z' : C} {f g : X ⟶ Y} {π : Y ⟶ Z}
    (h : IsSplitCoequalizer f g π) (e : Z ≅ Z') : IsSplitCoequalizer f g (π ≫ e.hom) where
  rightSection := e.inv ≫ h.rightSection
  leftSection := h.leftSection
  condition := by rw [reassoc_of% h.condition]
  rightSection_π := by rw [Category.assoc, reassoc_of% h.rightSection_π, Iso.inv_hom_id]
  leftSection_bottom := h.leftSection_bottom
  leftSection_top := by rw [h.leftSection_top, Category.assoc, Iso.hom_inv_id_assoc]

variable [MonoidalCategory C]

/-- For a unital associative right action `r` of `A` on `M`, the pair of (68) with the free
module `A ⊗ Y` is split-coequalized by `α⁻¹ ≫ r ▷ Y : M ⊗ (A ⊗ Y) ⟶ M ⊗ Y`. -/
def isSplitCoequalizer_free (A : C) [MonObj A] {M : C} (r : M ⊗ A ⟶ M)
    (hr : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (hr1 : M ◁ η[A] ≫ r = (ρ_ M).hom) (Y : C) :
    IsSplitCoequalizer (r ▷ (A ⊗ Y)) ((α_ M A (A ⊗ Y)).hom ≫ M ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y))
      ((α_ M A Y).inv ≫ r ▷ Y) where
  rightSection := M ◁ ((λ_ Y).inv ≫ η[A] ▷ Y)
  leftSection := (α_ M A Y).inv ≫ (M ⊗ A) ◁ ((λ_ Y).inv ≫ η[A] ▷ Y)
  condition := by
    have h : (α_ M A (A ⊗ Y)).hom ≫ M ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫ (α_ M A Y).inv =
        (α_ (M ⊗ A) A Y).inv ≫ (α_ M A A).hom ▷ Y ≫ (M ◁ μ[A]) ▷ Y := by
      monoidal
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, Category.assoc,
      reassoc_of% h, ← comp_whiskerRight, ← comp_whiskerRight, hr, Iso.hom_inv_id_assoc]
  rightSection_π := by
    have h : M ◁ ((λ_ Y).inv ≫ η[A] ▷ Y) ≫ (α_ M A Y).inv =
        ((ρ_ M).inv ≫ M ◁ η[A]) ▷ Y := by
      monoidal
    rw [reassoc_of% h, ← comp_whiskerRight, Category.assoc, hr1, Iso.inv_hom_id, id_whiskerRight]
  leftSection_bottom := by
    have h : A ◁ ((λ_ Y).inv ≫ η[A] ▷ Y) ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y =
        ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) ▷ Y := by
      monoidal
    rw [Category.assoc, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      h, MonObj.mul_one, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, Iso.inv_hom_id]
  leftSection_top := by
    rw [Category.assoc, whisker_exchange, Category.assoc]

end Generic

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- For `A` central, the right action `m ⊗ a ↦ a m` is unital: `M ◁ η ≫ r = ρ`. -/
theorem CentralCommAlgebra.rightAction_one (𝔸 : CentralCommAlgebra D) (M : Mod D 𝔸.obj.1) :
    M.X ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β M.X).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) =
      (ρ_ M.X).hom := by
  have h1 : η[𝔸.obj.1] ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) = (λ_ M.X).hom :=
    ModObj.one_smul (M := 𝔸.obj.1) M.X
  have h : M.X ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β M.X).inv =
      (ρ_ M.X).hom ≫ (λ_ M.X).inv ≫ η[𝔸.obj.1] ▷ M.X := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, 𝔸.one_central, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc]
  rw [reassoc_of% h, h1, Iso.inv_hom_id, Category.comp_id]

namespace CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The right action of `A` on an `A`-module is unital. -/
theorem rightAction_one (M : T.DeEquivariantization) :
    M.X ◁ η[T.algebra] ≫ T.rightAction M = (ρ_ M.X).hom :=
  CentralCommAlgebra.rightAction_one (T.commAlgebra (Rep.FinDim.funAlgebra k G)) M

/-- The printed pair of (68) for `M` and the free module `A ⊗ Y` is split-coequalized onto
`M ⊗ Y` by `m ⊗ (a ⊗ y) ↦ m a ⊗ y`. -/
def isSplitCoequalizer_free (M : T.DeEquivariantization) (Y : D) :
    IsSplitCoequalizer (T.pairL M (T.freeModule Y)) (T.pairR M (T.freeModule Y))
      ((α_ M.X T.algebra Y).inv ≫ T.rightAction M ▷ Y) :=
  CategoryTheory.isSplitCoequalizer_free T.algebra (T.rightAction M) (T.rightAction_assoc' M)
    (T.rightAction_one M) Y

/-- The first half of the comparison with the transported tensor: the printed pair of (68) for
two free modules is split-coequalized onto `A ⊗ (X ⊗ Y)` by
`(a ⊗ x) ⊗ (a' ⊗ y) ↦ a' a ⊗ (x ⊗ y)`. -/
def isSplitCoequalizer_free_free (X Y : D) :
    IsSplitCoequalizer (T.pairL (T.freeModule X) (T.freeModule Y))
      (T.pairR (T.freeModule X) (T.freeModule Y))
      (((α_ (T.algebra ⊗ X) T.algebra Y).inv ≫ T.rightAction (T.freeModule X) ▷ Y) ≫
        (α_ T.algebra X Y).hom) :=
  (T.isSplitCoequalizer_free (T.freeModule X) Y).compIso (α_ T.algebra X Y)

/-- `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`, under any coequalizer instance of the printed pair. -/
def relativeTensorFreeIso (X Y : D)
    [HasCoequalizer (T.pairL (T.freeModule X) (T.freeModule Y))
      (T.pairR (T.freeModule X) (T.freeModule Y))] :
    T.relativeTensor (T.freeModule X) (T.freeModule Y) ≅ T.algebra ⊗ (X ⊗ Y) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (T.isSplitCoequalizer_free_free X Y).isCoequalizer

/-- `FreeModules.toMod` sends a free module to `T.freeModule`, on the nose. -/
theorem toMod_obj_eq (X : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G))) :
    (FreeModules.toMod (T.commAlgebra (Rep.FinDim.funAlgebra k G))).obj X = T.freeModule X.obj :=
  rfl

/-- Road B on free modules: `toMod X ⊗_A toMod Y ≅ toMod (X ⊗ Y)`, the tensor of `FreeModules`
(`(X ⊗ Y).obj = X.obj ⊗ Y.obj`), under any coequalizer instance of the printed pair. -/
def relativeTensorToModIso (X Y : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G)))
    [HasCoequalizer (T.pairL ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y))
      (T.pairR ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y))] :
    T.relativeTensor ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y) ≅
      ((FreeModules.toMod (T.commAlgebra (Rep.FinDim.funAlgebra k G))).obj (X ⊗ Y)).X :=
  haveI : HasCoequalizer (T.pairL (T.freeModule X.obj) (T.freeModule Y.obj))
      (T.pairR (T.freeModule X.obj) (T.freeModule Y.obj)) := ‹_›
  T.relativeTensorFreeIso X.obj Y.obj

end CentralFunctor

end CategoryTheory
