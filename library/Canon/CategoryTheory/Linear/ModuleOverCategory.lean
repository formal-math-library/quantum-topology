import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

namespace CategoryTheory

open MonoidalCategory Limits

universe v u u₁ u₂

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The *underlying `V`-functor* `A → V` of a left module over a `V`-category `A`, without
monoidal structure: objects `N a` and actions `N X ⊗ A(X, Y) ⟶ N Y`, unital and associative.
Costello's left module is monoidal (`DGSymmetricMonoidalCategory.LeftModule`); this is not.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(auxiliary; the printed notion is DGSymmetricMonoidalCategory.LeftModule).
Catalogue: qt-def-left-and-right-modules-over-a-dgsm-category. -/
structure EnrichedLeftModule (A : Type u₁) [EnrichedCategory V A] where
  obj : A → V
  act : ∀ X Y : A, obj X ⊗ (X ⟶[V] Y) ⟶ obj Y
  act_id : ∀ X : A, (ρ_ (obj X)).inv ≫ obj X ◁ eId V X ≫ act X X = 𝟙 (obj X)
  act_comp : ∀ X Y Z : A, (α_ (obj X) (X ⟶[V] Y) (Y ⟶[V] Z)).inv ≫ act X Y ▷ (Y ⟶[V] Z) ≫
    act Y Z = obj X ◁ eComp V X Y Z ≫ act X Z

/-- The *underlying `V`-functor* `Aᵒᵖ → V` of a right module over `A`, without monoidal
structure: objects `P a` and actions `A(X, Y) ⊗ P Y ⟶ P X`, unital and associative.
Costello's right module is monoidal (`DGSymmetricMonoidalCategory.RightModule`); this is not.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(auxiliary; the printed notion is DGSymmetricMonoidalCategory.RightModule).
Catalogue: qt-def-left-and-right-modules-over-a-dgsm-category. -/
structure EnrichedRightModule (A : Type u₁) [EnrichedCategory V A] where
  obj : A → V
  act : ∀ X Y : A, (X ⟶[V] Y) ⊗ obj Y ⟶ obj X
  act_id : ∀ X : A, (λ_ (obj X)).inv ≫ eId V X ▷ obj X ≫ act X X = 𝟙 (obj X)
  act_comp : ∀ X Y Z : A, (α_ (X ⟶[V] Y) (Y ⟶[V] Z) (obj Z)).inv ≫ eComp V X Y Z ▷ obj Z ≫
    act X Z = (X ⟶[V] Y) ◁ act Y Z ≫ act X Y

variable {V} {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]

/-- A morphism of underlying left modules: maps `M X ⟶ N X` commuting with the actions. No
compatibility with monoidal structure (Costello's condition 3) is asked.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(auxiliary; the printed notion is DGSymmetricMonoidalCategory.LeftModule.Hom).
Catalogue: qt-def-morphism-natural-transformation-between-modules-over-a-dgsm. -/
@[ext]
structure EnrichedLeftModule.Hom (M N : EnrichedLeftModule V A) where
  app : ∀ X : A, M.obj X ⟶ N.obj X
  comm : ∀ X Y : A, M.act X Y ≫ app Y = app X ▷ (X ⟶[V] Y) ≫ N.act X Y

/-- The category of underlying (non-monoidal) left modules; Costello's `A − mod` is
`DGSymmetricMonoidalCategory.instCategoryLeftModule`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(the printed notion is DGSymmetricMonoidalCategory.instCategoryLeftModule).
Catalogue: qt-def-left-and-right-modules-over-a-dgsm-category. -/
instance : Category (EnrichedLeftModule V A) where
  Hom := EnrichedLeftModule.Hom
  id M := EnrichedLeftModule.Hom.mk (fun X => 𝟙 _) (fun X Y => by
    simp only [Category.comp_id, id_whiskerRight, Category.id_comp])
  comp f g := EnrichedLeftModule.Hom.mk (fun X => f.app X ≫ g.app X)
    (fun X Y => by
      simp only [reassoc_of% f.comm, g.comm, comp_whiskerRight, Category.assoc])
  id_comp _ := EnrichedLeftModule.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := EnrichedLeftModule.Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := EnrichedLeftModule.Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- A morphism of underlying right modules: maps `P X ⟶ Q X` commuting with the actions. No
compatibility with monoidal structure (Costello's condition 3) is asked.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(auxiliary; the printed notion is DGSymmetricMonoidalCategory.RightModule.Hom).
Catalogue: qt-def-morphism-natural-transformation-between-modules-over-a-dgsm. -/
@[ext]
structure EnrichedRightModule.Hom (P Q : EnrichedRightModule V A) where
  app : ∀ X : A, P.obj X ⟶ Q.obj X
  comm : ∀ X Y : A, P.act X Y ≫ app X = (X ⟶[V] Y) ◁ app Y ≫ Q.act X Y

/-- The category of underlying (non-monoidal) right modules; Costello's `mod − A` is
`DGSymmetricMonoidalCategory.instCategoryRightModule`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(the printed notion is DGSymmetricMonoidalCategory.instCategoryRightModule).
Catalogue: qt-def-left-and-right-modules-over-a-dgsm-category. -/
instance : Category (EnrichedRightModule V A) where
  Hom := EnrichedRightModule.Hom
  id P := EnrichedRightModule.Hom.mk (fun X => 𝟙 _) (fun X Y => by
    simp only [Category.comp_id, whiskerLeft_id, Category.id_comp])
  comp f g := EnrichedRightModule.Hom.mk (fun X => f.app X ≫ g.app X)
    (fun X Y => by
      simp only [reassoc_of% f.comm, g.comm, whiskerLeft_comp, Category.assoc])
  id_comp _ := EnrichedRightModule.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := EnrichedRightModule.Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := EnrichedRightModule.Hom.ext (funext fun _ => Category.assoc _ _ _)

namespace EnrichedRightModule

/-- Components of the identity morphism of right modules.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered.
Catalogue: qt-def-morphism-natural-transformation-between-modules-over-a-dgsm. -/
@[simp] lemma id_app (P : EnrichedRightModule V A) (X : A) : (𝟙 P : P ⟶ P).app X = 𝟙 _ := rfl

/-- Components of a composite of morphisms of right modules.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered.
Catalogue: qt-def-morphism-natural-transformation-between-modules-over-a-dgsm. -/
@[simp] lemma comp_app {P Q R : EnrichedRightModule V A} (g : P ⟶ Q) (h : Q ⟶ R) (X : A) :
    (g ≫ h).app X = g.app X ≫ h.app X := rfl

/-- The multispan whose multicoequalizer is the coend `P ⊗_A N`: the two maps
`N X ⊗ A(X, Y) ⊗ P Y ⇉ N X ⊗ P X, N Y ⊗ P Y` act on `P` and on `N`. The factors are in the
reverse of the printed order `P ⊗ N`; for symmetric `V`, `coendIndexIsoPrinted` is the dictionary.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
@[simps]
abbrev coendIndex (P : EnrichedRightModule V A) (N : EnrichedLeftModule V A) :
    MultispanIndex ⟨A × A, A, fun p => p.1, fun p => p.2⟩ V where
  left p := N.obj p.1 ⊗ (p.1 ⟶[V] p.2) ⊗ P.obj p.2
  right X := N.obj X ⊗ P.obj X
  fst p := N.obj p.1 ◁ P.act p.1 p.2
  snd p := (α_ _ _ _).inv ≫ N.act p.1 p.2 ▷ P.obj p.2

/-- The tensor product `P ⊗_A N ∈ V`, the coend of `N a ⊗ P a` (universal cowedge); the printed
`P a ⊗ N a` in reverse order (for symmetric `V`: `coendTensorIsoPrinted`).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable abbrev coendTensor (P : EnrichedRightModule V A) (N : EnrichedLeftModule V A)
    [HasMulticoequalizer (P.coendIndex N)] : V :=
  multicoequalizer (P.coendIndex N)

/-- The map `P ⊗_A N ⟶ Q ⊗_A N` induced by a morphism `g : P ⟶ Q` of right modules.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable def coendTensorMap {P Q : EnrichedRightModule V A} (g : P ⟶ Q)
    (N : EnrichedLeftModule V A) [HasMulticoequalizer (P.coendIndex N)]
    [HasMulticoequalizer (Q.coendIndex N)] : P.coendTensor N ⟶ Q.coendTensor N :=
  Multicoequalizer.desc _ _ (fun X => N.obj X ◁ g.app X ≫ Multicoequalizer.π (Q.coendIndex N) X)
    (fun p => by
      have h := Multicoequalizer.condition (Q.coendIndex N) p
      dsimp at h ⊢
      simp only [Category.assoc] at h ⊢
      rw [← whiskerLeft_comp_assoc, g.comm, whiskerLeft_comp_assoc, h,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc])

/-- The map `P ⊗_A N ⟶ P ⊗_A N'` induced by a morphism `g : N ⟶ N'` of left modules. The name
follows the printed order `P ⊗ N`; the code whiskers `g` on the right of `N a ⊗ P a`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable def coendTensorWhiskerLeft (P : EnrichedRightModule V A)
    {N N' : EnrichedLeftModule V A} (g : N ⟶ N') [HasMulticoequalizer (P.coendIndex N)]
    [HasMulticoequalizer (P.coendIndex N')] : P.coendTensor N ⟶ P.coendTensor N' :=
  Multicoequalizer.desc _ _ (fun X => g.app X ▷ P.obj X ≫ Multicoequalizer.π (P.coendIndex N') X)
    (fun p => by
      have h := Multicoequalizer.condition (P.coendIndex N') p
      dsimp at h ⊢
      simp only [Category.assoc] at h ⊢
      rw [whisker_exchange_assoc, h, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, ← g.comm, comp_whiskerRight_assoc])

/-- Quasi-isomorphisms of right modules: morphisms objectwise in `W`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-def-flat-module. -/
def pointwise (W : MorphismProperty V) : MorphismProperty (EnrichedRightModule V A) :=
  fun _ _ g => ∀ X, W (g.app X)

end EnrichedRightModule

namespace EnrichedLeftModule

/-- The functor `- ⊗_A N : mod − A ⥤ V`.
Underlying (non-monoidal) modules only. Factors in the reverse of the printed order.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
@[simps]
noncomputable def coendTensorFunctor (N : EnrichedLeftModule V A)
    [∀ P : EnrichedRightModule V A, HasMulticoequalizer (P.coendIndex N)] :
    EnrichedRightModule V A ⥤ V where
  obj P := P.coendTensor N
  map g := EnrichedRightModule.coendTensorMap g N
  map_id P := Multicoequalizer.hom_ext _ _ _ fun X => by
    simp only [EnrichedRightModule.coendIndex_right, EnrichedRightModule.coendTensorMap,
      EnrichedRightModule.id_app, whiskerLeft_id, Category.id_comp, Multicoequalizer.π_desc,
      Category.comp_id]
  map_comp g h := Multicoequalizer.hom_ext _ _ _ fun X => by
    simp only [EnrichedRightModule.coendIndex_right, EnrichedRightModule.coendTensorMap,
      EnrichedRightModule.comp_app, whiskerLeft_comp, Category.assoc, Multicoequalizer.π_desc,
      Multicoequalizer.π_desc_assoc]

/-- An underlying left module `N` is *flat* (relative to `W`) if `- ⊗_A N` is exact
(homotopical): it sends objectwise-`W` morphisms of underlying (non-monoidal) right modules
into `W`. Regime: the source has `V = Comp_K`, `W` the quasi-isomorphisms and monoidal modules;
here any `V`, `W`, and the test ranges over all underlying right modules. Not claimed: a
comparison with the test over monoidal right modules.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-def-flat-module. -/
def IsFlat (W : MorphismProperty V) (N : EnrichedLeftModule V A)
    [∀ P : EnrichedRightModule V A, HasMulticoequalizer (P.coendIndex N)] : Prop :=
  N.coendTensorFunctor.IsHomotopical (EnrichedRightModule.pointwise W) W

/-- `A − flat` on underlying modules: the full subcategory of flat underlying (non-monoidal) left
modules (inclusion `ObjectProperty.ι`). Not claimed: the monoidal `A − flat` of the source.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-def-flat-module. -/
abbrev FlatModules (W : MorphismProperty V) [∀ (N : EnrichedLeftModule V A)
    (P : EnrichedRightModule V A), HasMulticoequalizer (P.coendIndex N)] :=
  ObjectProperty.FullSubcategory fun N : EnrichedLeftModule V A => N.IsFlat W

/-- Restriction of scalars on underlying (non-monoidal) modules, `(f^* N)(a) = N (f a)`, acting
through `f`. It carries no structure maps `N (f a) ⊗ N (f a') ⟶ N (f (a ⊗ a'))`. The printed `f^*`,
on lax symmetric monoidal modules and functors, is
`DGSymmetricMonoidalCategory.LeftModule.restrictScalarsMonoidal`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered
(auxiliary; the printed notion is `DGSymmetricMonoidalCategory.LeftModule.restrictScalarsMonoidal`).
Catalogue: qt-con-restriction-and-extension-of-scalars-along-a-functor. -/
@[simps]
def restrictScalars (f : EnrichedFunctor V A B) :
    EnrichedLeftModule V B ⥤ EnrichedLeftModule V A where
  obj N :=
    { obj := fun X => N.obj (f.obj X)
      act := fun X Y => N.obj (f.obj X) ◁ f.map X Y ≫ N.act (f.obj X) (f.obj Y)
      act_id := fun X => by rw [← whiskerLeft_comp_assoc, f.map_id, N.act_id]
      act_comp := fun X Y Z => by
        rw [← whiskerLeft_comp_assoc, f.map_comp, tensorHom_def, whiskerLeft_comp_assoc,
          whiskerLeft_comp_assoc, ← N.act_comp, comp_whiskerRight_assoc,
          ← whisker_exchange_assoc]
        monoidal }
  map g := EnrichedLeftModule.Hom.mk (fun X => g.app (f.obj X)) (fun X Y => by
    rw [Category.assoc, g.comm, whisker_exchange_assoc])
  map_id _ := rfl
  map_comp _ _ := rfl

end EnrichedLeftModule

variable (V) in
/-- The *underlying* (non-monoidal) `V`-functor `A ⊗ Bᵒᵖ → V` of an `A − B` bimodule: for each
`b` an underlying left `A`-module `M(−, b)`, with a right `B`-action
`B(X, Y) ⊗ M(a, Y) ⟶ M(a, X)` commuting with the `A`-action. Costello's bimodule is monoidal
(`DGSymmetricMonoidalCategory.Bimodule`); this is not.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered
(auxiliary; the printed notion is DGSymmetricMonoidalCategory.Bimodule).
Catalogue: qt-def-bimodule-over-dgsm-categories. -/
structure EnrichedBimodule (A : Type u₁) [EnrichedCategory V A] (B : Type u₂)
    [EnrichedCategory V B] where
  left : B → EnrichedLeftModule V A
  actRight : ∀ (a : A) (X Y : B), (X ⟶[V] Y) ⊗ (left Y).obj a ⟶ (left X).obj a
  actRight_id : ∀ (a : A) (X : B), (λ_ _).inv ≫ eId V X ▷ _ ≫ actRight a X X = 𝟙 _
  actRight_comp : ∀ (a : A) (X Y Z : B), (α_ _ _ _).inv ≫ eComp V X Y Z ▷ _ ≫ actRight a X Z =
    (X ⟶[V] Y) ◁ actRight a Y Z ≫ actRight a X Y
  act_comm : ∀ (X Y : B) (a a' : A), actRight a X Y ▷ (a ⟶[V] a') ≫ (left X).act a a' =
    (α_ _ _ _).hom ≫ (X ⟶[V] Y) ◁ (left Y).act a a' ≫ actRight a' X Y

namespace EnrichedBimodule

/-- The right `B`-module `M(a, −)` of a bimodule.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered.
Catalogue: qt-def-bimodule-over-dgsm-categories. -/
@[simps]
def rightAt (M : EnrichedBimodule V A B) (a : A) : EnrichedRightModule V B :=
  ⟨fun X => (M.left X).obj a, M.actRight a, M.actRight_id a, M.actRight_comp a⟩

/-- `(M ⊗_A N)(b) = M(b, −) ⊗_A N` for a `B − A` bimodule `M` and a left `A`-module `N`.
Factors in the reverse of the printed order.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable abbrev coendTensor (M : EnrichedBimodule V B A) (N : EnrichedLeftModule V A) (b : B)
    [HasMulticoequalizer ((M.rightAt b).coendIndex N)] : V :=
  (M.rightAt b).coendTensor N

section

variable (M : EnrichedBimodule V B A) (N : EnrichedLeftModule V A)
  [∀ b, HasMulticoequalizer ((M.rightAt b).coendIndex N)]

/-- The leg `N a ⊗ M(b, a) ⟶ (M ⊗_A N)(b)` of the coend (the printed `M(b, a) ⊗ N(a)` in reverse
order).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable def coendTensorπ (b : B) (a : A) : N.obj a ⊗ (M.left a).obj b ⟶ M.coendTensor N b :=
  Multicoequalizer.π ((M.rightAt b).coendIndex N) a

variable
  [∀ (Z : V) (b : B), PreservesColimit ((M.rightAt b).coendIndex N).multispan (tensorRight Z)]

/-- `(M ⊗_A N)(b) ⊗ Z` is the coend of `(N a ⊗ M(b, a)) ⊗ Z`, as `- ⊗ Z` preserves it.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable def isColimitCoendTensorWhiskerRight (b : B) (Z : V) :
    IsColimit ((Multicoequalizer.multicofork ((M.rightAt b).coendIndex N)).map (tensorRight Z)) :=
  Multicofork.isColimitMapOfPreserves _ _ (colimit.isColimit _)

/-- The left `B`-action `(M ⊗_A N)(X) ⊗ B(X, Y) ⟶ (M ⊗_A N)(Y)`, induced by that of `M`, on the
coend of `N a ⊗ M(b, a)` (the printed order reversed).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
noncomputable def coendTensorAct (X Y : B) : M.coendTensor N X ⊗ (X ⟶[V] Y) ⟶ M.coendTensor N Y :=
  Multicofork.IsColimit.desc (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] Y))
    (fun a => (α_ _ _ _).hom ≫ N.obj a ◁ (M.left a).act X Y ≫ M.coendTensorπ N Y a)
    (fun ⟨a, a'⟩ => by
      show (N.obj a ◁ M.actRight X a a') ▷ (X ⟶[V] Y) ≫ (α_ _ _ _).hom ≫
          N.obj a ◁ (M.left a).act X Y ≫ M.coendTensorπ N Y a =
        ((α_ _ _ _).inv ≫ N.act a a' ▷ _) ▷ (X ⟶[V] Y) ≫ (α_ _ _ _).hom ≫
          N.obj a' ◁ (M.left a').act X Y ≫ M.coendTensorπ N Y a'
      have hcond : N.obj a ◁ M.actRight Y a a' ≫ M.coendTensorπ N Y a =
          (α_ _ _ _).inv ≫ N.act a a' ▷ _ ≫ M.coendTensorπ N Y a' :=
        (Multicoequalizer.condition ((M.rightAt Y).coendIndex N) (a, a')).trans
          (Category.assoc _ _ _)
      calc _ = (α_ _ _ _).hom ≫ N.obj a ◁ (M.actRight X a a' ▷ (X ⟶[V] Y) ≫
            (M.left a).act X Y) ≫ M.coendTensorπ N Y a := by
            monoidal
        _ = (α_ _ _ _).hom ≫ N.obj a ◁ (α_ _ _ _).hom ≫
            N.obj a ◁ (a ⟶[V] a') ◁ (M.left a').act X Y ≫ (α_ _ _ _).inv ≫
            N.act a a' ▷ _ ≫ M.coendTensorπ N Y a' := by
            rw [M.act_comm, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hcond]
        _ = _ := by
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
            monoidal)

/-- The left `B`-module `M ⊗_A N`, `(M ⊗_A N)(b) = M(b, −) ⊗_A N`, for a `B − A` bimodule `M` and a
left `A`-module `N`, when `- ⊗ Z` preserves the coends. Underlying modules only; the remaining
structure in the source's construction is not formalised here.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
@[simps]
noncomputable def coendTensorModule : EnrichedLeftModule V B where
  obj b := M.coendTensor N b
  act := M.coendTensorAct N
  act_id X := Multicoequalizer.hom_ext _ _ _ fun a => by
    change M.coendTensorπ N X a ≫ _ = M.coendTensorπ N X a ≫ _
    have hact : M.coendTensorπ N X a ▷ (X ⟶[V] X) ≫ M.coendTensorAct N X X =
        (α_ _ _ _).hom ≫ N.obj a ◁ (M.left a).act X X ≫ M.coendTensorπ N X a :=
      Multicofork.IsColimit.fac (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] X)) _ _ a
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hact, Category.comp_id]
    calc _ = N.obj a ◁ ((ρ_ _).inv ≫ _ ◁ eId V X ≫ (M.left a).act X X) ≫
          M.coendTensorπ N X a := by
          monoidal
      _ = _ := by rw [(M.left a).act_id, whiskerLeft_id, Category.id_comp]
  act_comp X Y Z := Multicofork.IsColimit.hom_ext
      (M.isColimitCoendTensorWhiskerRight N X ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))) fun a => by
    change M.coendTensorπ N X a ▷ _ ≫ _ = M.coendTensorπ N X a ▷ _ ≫ _
    have hact : ∀ (X Y : B) (a : A), M.coendTensorπ N X a ▷ (X ⟶[V] Y) ≫
        M.coendTensorAct N X Y =
          (α_ _ _ _).hom ≫ N.obj a ◁ (M.left a).act X Y ≫ M.coendTensorπ N Y a :=
      fun X Y a =>
        Multicofork.IsColimit.fac (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] Y)) _ _ a
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hact,
      ← whisker_exchange_assoc, hact]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hact]
    calc _ = (α_ _ _ _).hom ≫ N.obj a ◁ ((α_ _ _ _).inv ≫ (M.left a).act X Y ▷ (Y ⟶[V] Z) ≫
          (M.left a).act Y Z) ≫ M.coendTensorπ N Z a := by
          monoidal
      _ = (α_ _ _ _).hom ≫ N.obj a ◁ (_ ◁ eComp V X Y Z ≫ (M.left a).act X Z) ≫
          M.coendTensorπ N Z a := by
          rw [(M.left a).act_comp]
      _ = _ := by monoidal

end

/-- The functor `M ⊗_A − : A − mod ⥤ B − mod` of a `B − A` bimodule `M`, when `- ⊗ Z` preserves the
coends. Underlying modules only. Not claimed: the printed functor between monoidal modules.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
@[simps]
noncomputable def tensorLeft (M : EnrichedBimodule V B A)
    [∀ (N : EnrichedLeftModule V A) (b : B), HasMulticoequalizer ((M.rightAt b).coendIndex N)]
    [∀ (N : EnrichedLeftModule V A) (Z : V) (b : B),
      PreservesColimit ((M.rightAt b).coendIndex N).multispan (tensorRight Z)] :
    EnrichedLeftModule V A ⥤ EnrichedLeftModule V B where
  obj N := M.coendTensorModule N
  map {N N'} g := EnrichedLeftModule.Hom.mk (fun b => (M.rightAt b).coendTensorWhiskerLeft g)
    (fun X Y => Multicofork.IsColimit.hom_ext
        (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] Y)) fun a => by
      show M.coendTensorπ N X a ▷ (X ⟶[V] Y) ≫ M.coendTensorAct N X Y ≫
          (M.rightAt Y).coendTensorWhiskerLeft g =
        M.coendTensorπ N X a ▷ (X ⟶[V] Y) ≫ (M.rightAt X).coendTensorWhiskerLeft g ▷ _ ≫
          M.coendTensorAct N' X Y
      have hact : ∀ N : EnrichedLeftModule V A,
          M.coendTensorπ N X a ▷ (X ⟶[V] Y) ≫ M.coendTensorAct N X Y =
            (α_ _ _ _).hom ≫ N.obj a ◁ (M.left a).act X Y ≫ M.coendTensorπ N Y a :=
        fun N =>
          Multicofork.IsColimit.fac (M.isColimitCoendTensorWhiskerRight N X (X ⟶[V] Y)) _ _ a
      have hg : ∀ b : B, M.coendTensorπ N b a ≫ (M.rightAt b).coendTensorWhiskerLeft g =
          g.app a ▷ _ ≫ M.coendTensorπ N' b a := fun b => Multicoequalizer.π_desc _ _ _ _ _
      rw [reassoc_of% hact N, hg, whisker_exchange_assoc, ← comp_whiskerRight_assoc, hg,
        comp_whiskerRight_assoc, hact N', associator_naturality_left_assoc])
  map_id N := EnrichedLeftModule.Hom.ext (funext fun b =>
    Multicoequalizer.hom_ext _ _ _ fun a => by
      show M.coendTensorπ N b a ≫ (M.rightAt b).coendTensorWhiskerLeft (𝟙 N) =
        M.coendTensorπ N b a ≫ 𝟙 _
      rw [Category.comp_id]
      refine (Multicoequalizer.π_desc _ _ _ _ _).trans ?_
      exact (congrArg (· ≫ M.coendTensorπ N b a) (id_whiskerRight _ _)).trans
        (Category.id_comp _))
  map_comp {N N' N''} g h := EnrichedLeftModule.Hom.ext (funext fun b =>
    Multicoequalizer.hom_ext _ _ _ fun a => by
      show M.coendTensorπ N b a ≫ (M.rightAt b).coendTensorWhiskerLeft (g ≫ h) =
        M.coendTensorπ N b a ≫ (M.rightAt b).coendTensorWhiskerLeft g ≫
          (M.rightAt b).coendTensorWhiskerLeft h
      have hw : ∀ {N₁ N₂ : EnrichedLeftModule V A} (k : N₁ ⟶ N₂),
          M.coendTensorπ N₁ b a ≫ (M.rightAt b).coendTensorWhiskerLeft k =
            k.app a ▷ _ ≫ M.coendTensorπ N₂ b a := fun _ => Multicoequalizer.π_desc _ _ _ _ _
      rw [hw, reassoc_of% hw g, hw]
      exact (congrArg (· ≫ M.coendTensorπ N'' b a) (comp_whiskerRight _ _ _)).trans
        (Category.assoc _ _ _))

/-- An `A − B` bimodule `M` is *`A`-flat* if `- ⊗_A M : mod − A ⥤ mod − B` is exact, i.e.
(quasi-isomorphisms of right `B`-modules being objectwise) every `M(−, b)` is flat.
Underlying (non-monoidal) modules only.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3,
unnumbered (p. 24).
Catalogue: qt-def-a-flat-bimodule. -/
def IsLeftFlat (W : MorphismProperty V) (M : EnrichedBimodule V A B)
    [∀ (b : B) (P : EnrichedRightModule V A), HasMulticoequalizer (P.coendIndex (M.left b))] :
    Prop :=
  ∀ b : B, (M.left b).IsFlat W

end EnrichedBimodule

/-- `B` as a `B − A` bimodule through `f`: `(b, a) ↦ B(f a, b)`. Underlying bimodule only. Not
claimed: structure maps `B(f a, b) ⊗ B(f a', b') ⟶ B(f (a ⊗ a'), b ⊗ b')`; for a lax monoidal `f`
they would need `f (a ⊗ a') ⟶ f a ⊗ f a'`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-restriction-and-extension-of-scalars-along-a-functor. -/
@[simps]
def EnrichedFunctor.homBimodule (f : EnrichedFunctor V A B) : EnrichedBimodule V B A where
  left a :=
    { obj := fun b => f.obj a ⟶[V] b
      act := fun X Y => eComp V (f.obj a) X Y
      act_id := fun X => e_comp_id V (f.obj a) X
      act_comp := fun X Y Z => e_assoc V (f.obj a) X Y Z }
  actRight b X Y := f.map X Y ▷ _ ≫ eComp V (f.obj X) (f.obj Y) b
  actRight_id b X := by rw [← comp_whiskerRight_assoc, f.map_id, e_id_comp]
  actRight_comp b X Y Z := by
    rw [← comp_whiskerRight_assoc, f.map_comp, comp_whiskerRight_assoc, ← e_assoc',
      whiskerLeft_comp_assoc, whisker_exchange_assoc, tensorHom_def']
    monoidal
  act_comm X Y b b' := by
    rw [comp_whiskerRight_assoc, ← e_assoc', whisker_exchange_assoc]
    monoidal

/-- Extension of scalars `(f_* M)(b) = (B ⊗_A M)(b)`, `B` the `B − A` bimodule of `f`.
Factors in the reverse of the printed order.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-restriction-and-extension-of-scalars-along-a-functor. -/
noncomputable abbrev EnrichedLeftModule.extendScalarsObj (f : EnrichedFunctor V A B)
    (M : EnrichedLeftModule V A) (b : B)
    [HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex M)] : V :=
  f.homBimodule.coendTensor M b

/-- Extension of scalars `f_* = B ⊗_A − : A − mod ⥤ B − mod` along `f`, the functor
`EnrichedBimodule.tensorLeft` at the `B − A` bimodule of `f`, when `- ⊗ Z` preserves the coends;
`(f_* M)(b) = extendScalarsObj f M b`. Underlying modules only. Not claimed: `f_*` on the printed
monoidal modules, or `f_* ⊣ f^*`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-restriction-and-extension-of-scalars-along-a-functor. -/
noncomputable def EnrichedLeftModule.extendScalars (f : EnrichedFunctor V A B)
    [∀ (M : EnrichedLeftModule V A) (b : B),
      HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex M)]
    [∀ (M : EnrichedLeftModule V A) (Z : V) (b : B),
      PreservesColimit ((f.homBimodule.rightAt b).coendIndex M).multispan (tensorRight Z)] :
    EnrichedLeftModule V A ⥤ EnrichedLeftModule V B :=
  f.homBimodule.tensorLeft

end CategoryTheory
