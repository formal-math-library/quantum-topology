import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.RepresentationTheory.Tannaka

universe w v u v₂ u₂ u₃ v₄ u₄

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MonoidalCategory

section Action

variable (k : Type w) [Field k] (G : Type u₃) [Group G] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- An *action of `G` on `C` by `k`-linear tensor autoequivalences*: a monoidal functor
`T : Discrete G ⥤ LaxMonoidalFunctor C C`, so `μ_{g,h} : T_g ∘ T_h ≅ T_{gh}` and `T_1 ≅ 𝟭 C`
coherently, with every `T_g` strong monoidal and `k`-linear (hence invertible,
`T_g⁻¹ = T_{g⁻¹}`).  This is the notion of a group acting on a monoidal category; no braiding is
asked and `G` is any group.

Convention: on a `k`-linear category the functors `T_g` are required to be linear, as tensor functors are.

See more: egno-tensor-categories p.52 -/
structure TensorAction where
  /-- The action `g ↦ T_g`. -/
  action : Discrete G ⥤ LaxMonoidalFunctor C C
  [actionMonoidal : action.Monoidal]
  isStrong (g : G) : LaxMonoidalFunctor.isStrong C (action.obj ⟨g⟩)
  isLinear (g : G) : LaxMonoidalFunctor.isLinear k C (action.obj ⟨g⟩)

attribute [instance] TensorAction.actionMonoidal

/-- A *topological symmetry* of a braided category `C` for a given action
`cls : G →* π₀ Aut^br_⊗(C)` of `G` by isomorphism classes of braided tensor autoequivalences: a
monoidal functor `ρ` from `G`, as a discrete monoidal category, to the braided tensor
autoequivalences of `C` which lifts `cls`. Thus it is an action by `k`-linear tensor
autoequivalences (`TensorAction`), each `ρ_g` satisfies
`ρ_g(c_{X,Y}) ∘ μ_{X,Y} = μ_{Y,X} ∘ c_{ρ_g X, ρ_g Y}` with `μ` its tensorator, and the class of
each `ρ_g`, up to monoidal natural isomorphism, is `cls g`. The group with the action `cls` is
a topological symmetry of `C` when this type is not empty.

See more: rowell-wang-math-tqc p.44
See more: rowell-wang-math-tqc p.44
Convention: `π₀ Aut^br_⊗(C)` is `LinearBraidedTensorAut k C`, the invertible isomorphism classes of strong `k`-linear braided endofunctors; the source's `G` is finite and `C` unitary modular, here `G` is any group and `C` any braided `k`-linear monoidal category; `ρ_g ρ_h ≅ ρ_{gh}`. -/
structure TopologicalSymmetry [BraidedCategory C] (cls : G →* LinearBraidedTensorAut k C)
    extends TensorAction k G C where
  braided (g : G) (X Y : C) :
    μ (action.obj ⟨g⟩).toFunctor X Y ≫ (action.obj ⟨g⟩).map (β_ X Y).hom =
      (β_ ((action.obj ⟨g⟩).obj X) ((action.obj ⟨g⟩).obj Y)).hom ≫
        μ (action.obj ⟨g⟩).toFunctor Y X
  /-- The functor `ρ` lifts the given action: the class of `ρ_g` is `cls g`. -/
  toSkeleton_action (g : G) :
    toSkeleton (⟨action.obj ⟨g⟩, ⟨isStrong g, isLinear g⟩, braided g⟩ :
      (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
        LaxMonoidalFunctor.isBraidedEndo C).FullSubcategory) = (cls g : _)

/-- A *`G`-crossed braiding* on `C`: a faithful `G`-grading, an action with
`T_g(C_h) ⊆ C_{ghg⁻¹}`, and isomorphisms `c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X` for `X ∈ C_g`, natural
in `X`, `Y`, compatible with the action (`T_a(c_{X,Y})` is `c_{T_a X, T_a Y}` up to
`T_{aga⁻¹} T_a ≅ T_{ag} ≅ T_a T_g`), with `c_{X,Y⊗Z} = (c_{X,Y} ⊗ 1)(1 ⊗ c_{X,Z})` and
`c_{X⊗Y,Z} = (c_{X,T_h Z} ⊗ 1)(1 ⊗ c_{Y,Z})` up to associators and the tensorators of `T_g`
and of the action.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.24.1.
Catalogue: qt-con-g-crossed-extension-of-a-braided-fusion-category. -/
structure GCrossedBraiding [HasFiniteBiproducts C] [Finite G] extends Grading C G,
    TensorAction k G C where
  component_act {g h : G} {X : C} :
    component h X → component (g * h * g⁻¹) ((action.obj ⟨g⟩).obj X)
  /-- The crossed braiding `c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X` for `X ∈ C_g`. -/
  braiding {g : G} {X : C} (hX : component g X) (Y : C) :
    X ⊗ Y ≅ (action.obj ⟨g⟩).obj Y ⊗ X
  braiding_naturality_left {g : G} {X X' : C} (hX : component g X) (hX' : component g X')
    (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (braiding hX' Y).hom = (braiding hX Y).hom ≫ (action.obj ⟨g⟩).obj Y ◁ f
  braiding_naturality_right {g : G} {X : C} (hX : component g X) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (braiding hX Y').hom = (braiding hX Y).hom ≫ (action.obj ⟨g⟩).map f ▷ X
  hexagon_right {g : G} {X : C} (hX : component g X) (Y Z : C) :
    (braiding hX (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (braiding hX Y).hom ▷ Z ≫ (α_ _ X Z).hom ≫
        (action.obj ⟨g⟩).obj Y ◁ (braiding hX Z).hom ≫ (α_ _ _ X).inv ≫
          μ (action.obj ⟨g⟩).toFunctor Y Z ▷ X
  hexagon_left {g h : G} {X Y : C} (hX : component g X) (hY : component h Y) (Z : C) :
    (braiding (tensor_mem hX hY) Z).hom = (α_ X Y Z).hom ≫ X ◁ (braiding hY Z).hom ≫
      (α_ X _ Y).inv ≫ (braiding hX ((action.obj ⟨h⟩).obj Z)).hom ▷ Y ≫
        (α_ _ X Y).hom ≫ (μ action ⟨g⟩ ⟨h⟩).hom.app Z ▷ (X ⊗ Y)
  braiding_act (a : G) {g : G} {X : C} (hX : component g X) (Y : C) :
    μ (action.obj ⟨a⟩).toFunctor X Y ≫ (action.obj ⟨a⟩).map (braiding hX Y).hom =
      (braiding (component_act (g := a) hX) ((action.obj ⟨a⟩).obj Y)).hom ≫
        (μ action ⟨a * g * a⁻¹⟩ ⟨a⟩ ≫
          action.map (Discrete.eqToHom (inv_mul_cancel_right (a * g) a)) ≫
            δ action ⟨a⟩ ⟨g⟩).hom.app Y ▷ (action.obj ⟨a⟩).obj X ≫
        μ (action.obj ⟨a⟩).toFunctor ((action.obj ⟨g⟩).obj Y) X

/-- A *`G`-crossed extension* of a braided `D` with topological symmetry `ρ`: a `G`-crossed
braided `C` whose grading is a `G`-extension of `D` (`Extension`, `ι : D ≃ C_1`), with `ι`
carrying the braiding of `D` to the crossed braiding on `C_1` (with `T_1 ≅ 𝟭`), and a monoidal
natural isomorphism `T_g ∘ ι ≅ ι ∘ ρ_g` for each `g`, compatible with the tensorators
`μ_{g,h}` of the action `T` and of `ρ` (so the restriction of `T` to `C_1` is `ρ` as a monoidal
functor `G ⥤ Aut^br(D)`, not only on objects).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-con-g-crossed-extension-of-a-braided-fusion-category. -/
structure GCrossedExtension [HasFiniteBiproducts C] [Finite G] (D : Type u₂) [Category.{v₂} D]
    [MonoidalCategory D] [Preadditive D] [Linear k D] [BraidedCategory D]
    {cls : G →* LinearBraidedTensorAut k D} (ρ : TopologicalSymmetry k G D cls)
    extends GCrossedBraiding k G C, Extension k C G D where
  braiding_functor (X Y : D) : μ functor X Y ≫ functor.map (β_ X Y).hom =
    (braiding (g := 1) (essImage_eq ▸ functor.obj_mem_essImage X) (functor.obj Y)).hom ≫
      (η action).hom.app (functor.obj Y) ▷ functor.obj X ≫ μ functor Y X
  /-- The restricted action is `ρ`: `T_g ∘ ι ≅ ι ∘ ρ_g`. -/
  actionIso (g : G) :
    functor ⋙ (action.obj ⟨g⟩).toFunctor ≅ (ρ.action.obj ⟨g⟩).toFunctor ⋙ functor
  actionIso_isMonoidal (g : G) : NatTrans.IsMonoidal (actionIso g).hom
  actionIso_mul (g h : G) (X : D) :
    (action.obj ⟨g⟩).map ((actionIso h).hom.app X) ≫
        (actionIso g).hom.app ((ρ.action.obj ⟨h⟩).obj X) ≫
          functor.map ((μ ρ.action ⟨g⟩ ⟨h⟩).hom.app X) =
      (μ action ⟨g⟩ ⟨h⟩).hom.app (functor.obj X) ≫ (actionIso (g * h)).hom.app X

variable {k G C}

namespace TensorAction

variable (T : TensorAction k G C)

/-- The unit constraint `ε` of each `T_g` is invertible (`T_g` is strong).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.7.2.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance isIso_ε (g : G) : IsIso (ε (T.action.obj ⟨g⟩).toFunctor) :=
  (T.isStrong g).1

/-- The tensorator `μ` of each `T_g` is invertible (`T_g` is strong).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.7.2.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance isIso_μ (g : G) (X Y : C) : IsIso (μ (T.action.obj ⟨g⟩).toFunctor X Y) :=
  (T.isStrong g).2 X Y

/-- Each `T_g` is an autoequivalence of `C`, with inverse `T_{g⁻¹}` through the isomorphisms
`T_{g⁻¹} T_g ≅ T_1 ≅ 𝟭 C` and `T_g T_{g⁻¹} ≅ T_1 ≅ 𝟭 C` of the action.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def equivalence (g : G) : C ≌ C :=
  let e (a b : G) (h : a * b = 1) : T.action.obj ⟨a⟩ ⊗ T.action.obj ⟨b⟩ ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso T.action ⟨a⟩ ⟨b⟩ ≪≫ T.action.mapIso (Discrete.eqToIso h) ≪≫
      (Functor.Monoidal.εIso T.action).symm
  let f {F F' : LaxMonoidalFunctor C C} (i : F ≅ F') : F.toFunctor ≅ F'.toFunctor :=
    { hom := i.hom.hom
      inv := i.inv.hom
      hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, i.hom_inv_id]; rfl
      inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, i.inv_hom_id]; rfl }
  Equivalence.mk (T.action.obj ⟨g⟩).toFunctor (T.action.obj ⟨g⁻¹⟩).toFunctor
    (f (e g⁻¹ g (inv_mul_cancel g))).symm (f (e g g⁻¹ (mul_inv_cancel g)))

/-- Each `T_g` is an equivalence of categories (`TensorAction.equivalence`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance isEquivalence_action (g : G) : (T.action.obj ⟨g⟩).toFunctor.IsEquivalence :=
  (T.equivalence g).isEquivalence_functor

/-- The *equivariantization* `C^G` of an action `T`: objects are `G`-equivariant objects
`(X, u_g : T_g X ≅ X)` with `u_{gh} ∘ μ_{g,h}(X) = u_g ∘ T_g(u_h)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.7.2.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
structure Equivariantization where
  /-- The underlying object `X`. -/
  obj : C
  /-- The equivariant structure `u_g : T_g X ≅ X`. -/
  iso (g : G) : (T.action.obj ⟨g⟩).obj obj ≅ obj
  iso_mul (g h : G) : (μ T.action ⟨g⟩ ⟨h⟩).hom.app obj ≫ (iso (g * h)).hom =
    (T.action.obj ⟨g⟩).map (iso h).hom ≫ (iso g).hom

namespace Equivariantization

/-- Morphisms of `C^G`: morphisms `f` of `C` with `u_g ∘ T_g(f) = f ∘ u_g` for all `g`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.7.2.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance instCategory : Category T.Equivariantization where
  Hom X Y := { f : X.obj ⟶ Y.obj //
    ∀ g, (T.action.obj ⟨g⟩).map f ≫ (Y.iso g).hom = (X.iso g).hom ≫ f }
  id X := ⟨𝟙 _, fun g => by
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f₁ f₂ := ⟨f₁.1 ≫ f₂.1, fun g => by
    rw [Functor.map_comp, Category.assoc, f₂.2 g, reassoc_of% (f₁.2 g)]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f₁ f₂ f₃ := Subtype.ext (Category.assoc _ _ _)

/-- The forgetful functor `C^G ⥤ C`, `(X, u) ↦ X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
abbrev forget : T.Equivariantization ⥤ C where
  obj X := X.obj
  map f := f.1

/-- The forgetful functor `C^G ⥤ C` is faithful.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance faithful_forget : (forget T).Faithful where
  map_injective h := Subtype.ext h

variable {T} in
/-- An isomorphism of `C^G` from an isomorphism `e` of `C` with `T_g(e) ≫ v_g = u_g ≫ e`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.7.2.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
def isoMk {X Y : T.Equivariantization} (e : X.obj ≅ Y.obj)
    (he : ∀ g, (T.action.obj ⟨g⟩).map e.hom ≫ (Y.iso g).hom = (X.iso g).hom ≫ e.hom) :
    X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun g => by
    rw [← cancel_epi ((T.action.obj ⟨g⟩).map e.hom), ← Functor.map_comp_assoc, e.hom_inv_id,
      Functor.map_id, Category.id_comp, reassoc_of% (he g), e.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

section Monoidal

/-- The tensor product of equivariant objects,
`(X, u) ⊗ (Y, v) = (X ⊗ Y, (u_g ⊗ v_g) ∘ μ_{T_g}(X, Y)⁻¹)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def tensorObj (X Y : T.Equivariantization) : T.Equivariantization where
  obj := X.obj ⊗ Y.obj
  iso g := (asIso (μ (T.action.obj ⟨g⟩).toFunctor X.obj Y.obj)).symm ≪≫ (X.iso g ⊗ᵢ Y.iso g)
  iso_mul g h := by
    have hm := NatTrans.IsMonoidal.tensor (τ := (μ T.action ⟨g⟩ ⟨h⟩).hom) X.obj Y.obj
    erw [Functor.LaxMonoidal.comp_μ] at hm
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, tensorIso_hom, Functor.map_comp,
      Functor.map_inv]
    rw [← cancel_epi (μ (T.action.obj ⟨g⟩).toFunctor _ _ ≫
      (T.action.obj ⟨g⟩).map (μ (T.action.obj ⟨h⟩).toFunctor X.obj Y.obj))]
    simp only [Category.assoc]
    rw [reassoc_of% hm]
    erw [IsIso.hom_inv_id_assoc]
    rw [IsIso.hom_inv_id_assoc, ← Functor.LaxMonoidal.μ_natural_assoc, IsIso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.iso_mul, Y.iso_mul]

/-- The unit of `C^G`, `(𝟙, ε_{T_g}⁻¹)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def tensorUnit : T.Equivariantization where
  obj := 𝟙_ C
  iso g := (asIso (ε (T.action.obj ⟨g⟩).toFunctor)).symm
  iso_mul g h := by
    have hm := NatTrans.IsMonoidal.unit (τ := (μ T.action ⟨g⟩ ⟨h⟩).hom)
    erw [Functor.LaxMonoidal.comp_ε] at hm
    simp only [Iso.symm_hom, asIso_inv, Functor.map_inv]
    rw [← cancel_epi (ε (T.action.obj ⟨g⟩).toFunctor ≫
      (T.action.obj ⟨g⟩).map (ε (T.action.obj ⟨h⟩).toFunctor))]
    simp only [Category.assoc]
    rw [reassoc_of% hm]
    erw [IsIso.hom_inv_id]
    rw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]

/-- The monoidal data of `C^G`, lifted from `C`: each structure morphism of `C` is equivariant
for the equivariant structures `tensorObj` and `tensorUnit`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct T.Equivariantization where
  tensorObj := tensorObj T
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.1, fun g => by
    change _ ≫ inv (μ _ _ _) ≫ _ = (inv (μ _ _ _) ≫ _) ≫ _
    dsimp only [tensorObj]
    rw [← cancel_epi (μ (T.action.obj ⟨g⟩).toFunctor _ _)]
    erw [← Functor.LaxMonoidal.μ_natural_right_assoc, IsIso.hom_inv_id_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorIso_hom]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, f.2 g,
      Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]⟩
  whiskerRight f Y := ⟨f.1 ▷ Y.obj, fun g => by
    change _ ≫ inv (μ _ _ _) ≫ _ = (inv (μ _ _ _) ≫ _) ≫ _
    dsimp only [tensorObj]
    rw [← cancel_epi (μ (T.action.obj ⟨g⟩).toFunctor _ _),
      ← Functor.LaxMonoidal.μ_natural_left_assoc, IsIso.hom_inv_id_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorIso_hom]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, f.2 g,
      Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id]⟩
  tensorHom f₁ f₂ := ⟨f₁.1 ⊗ₘ f₂.1, fun g => by
    change _ ≫ inv (μ _ _ _) ≫ _ = (inv (μ _ _ _) ≫ _) ≫ _
    dsimp only [tensorObj]
    rw [← cancel_epi (μ (T.action.obj ⟨g⟩).toFunctor _ _),
      ← Functor.LaxMonoidal.μ_natural_assoc, IsIso.hom_inv_id_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorIso_hom]
    rw [tensorHom_comp_tensorHom, f₁.2 g, f₂.2 g, tensorHom_comp_tensorHom]⟩
  tensorUnit := tensorUnit T
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) fun g => by
    change _ ≫ inv (μ _ _ _) ≫ (_ ⊗ₘ (inv (μ _ _ _) ≫ _)) =
      (inv (μ _ _ _) ≫ ((inv (μ _ _ _) ≫ _) ⊗ₘ _)) ≫ _
    dsimp only [tensorObj]
    rw [← cancel_epi (μ (T.action.obj ⟨g⟩).toFunctor X.obj Y.obj ▷ _ ≫
      μ (T.action.obj ⟨g⟩).toFunctor _ Z.obj),
      Category.assoc, Functor.LaxMonoidal.associativity_assoc, IsIso.hom_inv_id_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorIso_hom]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, IsIso.hom_inv_id_assoc]
    exact (associator_naturality _ _ _).symm
  leftUnitor X := isoMk (λ_ X.obj) fun g => by
    change _ ≫ _ = (inv (μ _ _ _) ≫ (inv (ε _) ⊗ₘ _)) ≫ _
    dsimp only [tensorObj, tensorUnit]
    rw [← cancel_epi (ε (T.action.obj ⟨g⟩).toFunctor ▷ _ ≫
      μ (T.action.obj ⟨g⟩).toFunctor _ X.obj), Category.assoc,
      ← Functor.LaxMonoidal.left_unitality_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id, Category.id_comp,
      id_tensorHom, leftUnitor_naturality]
  rightUnitor X := isoMk (ρ_ X.obj) fun g => by
    change _ ≫ _ = (inv (μ _ _ _) ≫ (_ ⊗ₘ inv (ε _))) ≫ _
    dsimp only [tensorObj, tensorUnit]
    rw [← cancel_epi (_ ◁ ε (T.action.obj ⟨g⟩).toFunctor ≫
      μ (T.action.obj ⟨g⟩).toFunctor X.obj _), Category.assoc,
      ← Functor.LaxMonoidal.right_unitality_assoc]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id, Category.id_comp,
      tensorHom_id, rightUnitor_naturality]

/-- The forgetful functor `C^G ⥤ C` preserves the monoidal data strictly.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (forget T) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    change X.obj ◁ f.1 = 𝟙 _ ≫ X.obj ◁ f.1 ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  whiskerRight_eq f Y := by
    change f.1 ▷ Y.obj = 𝟙 _ ≫ f.1 ▷ Y.obj ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  tensorHom_eq f g := by
    change f.1 ⊗ₘ g.1 = 𝟙 _ ≫ (f.1 ⊗ₘ g.1) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  εIso := Iso.refl _
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom =
      (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ X.obj Y.obj Z.obj).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ X.obj).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ X.obj).hom
    simp only [id_tensorHom_id, Category.id_comp]

/-- The monoidal category `C^G`; the laws are induced along the faithful `forget`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable instance instMonoidalCategory : MonoidalCategory T.Equivariantization :=
  Monoidal.induced (forget T) (inducingFunctorData T)

/-- The forgetful functor `C^G ⥤ C` is (strict) monoidal.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable instance monoidal_forget : (forget T).Monoidal :=
  Monoidal.fromInducedMonoidal (forget T) (inducingFunctorData T)

end Monoidal

section Linear

/-- The `k`-submodule of morphisms `X ⟶ Y` of `C` that are equivariant.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
def homSubmodule (X Y : T.Equivariantization) : Submodule k (X.obj ⟶ Y.obj) where
  carrier := {f | ∀ g, (T.action.obj ⟨g⟩).map f ≫ (Y.iso g).hom = (X.iso g).hom ≫ f}
  add_mem' {f f'} hf hf' g := by
    obtain ⟨_, _⟩ := T.isLinear g
    rw [Functor.map_add, Preadditive.add_comp, hf g, hf' g, Preadditive.comp_add]
  zero_mem' g := by
    obtain ⟨_, _⟩ := T.isLinear g
    rw [Functor.map_zero, zero_comp, comp_zero]
  smul_mem' c f hf g := by
    obtain ⟨_, _⟩ := T.isLinear g
    rw [Functor.map_smul, Linear.smul_comp, hf g, Linear.comp_smul]

/-- `C^G` is preadditive, with the addition of `C` on equivariant morphisms.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance instPreadditive : Preadditive T.Equivariantization where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule T X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- `C^G` is `k`-linear, with the scalar multiplication of `C` on equivariant morphisms.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance instLinear : Linear k T.Equivariantization where
  homModule X Y := inferInstanceAs (Module k (homSubmodule T X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

/-- The tensor product of `C^G` is additive in each variable when that of `C` is.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance instMonoidalPreadditive [MonoidalPreadditive C] :
    MonoidalPreadditive T.Equivariantization where
  whiskerLeft_zero := Subtype.ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Subtype.ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := Subtype.ext (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := Subtype.ext (MonoidalPreadditive.add_whiskerRight _ _)

/-- The tensor product of `C^G` is `k`-linear in each variable when that of `C` is.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.15, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance instMonoidalLinear [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalLinear k T.Equivariantization where
  whiskerLeft_smul X _ _ r f := Subtype.ext (MonoidalLinear.whiskerLeft_smul X.obj r f.1)
  smul_whiskerRight r _ _ f X := Subtype.ext (MonoidalLinear.smul_whiskerRight r f.1 X.obj)

end Linear

section Limits

/-- The forgetful functor `C^G ⥤ C` is additive.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance additive_forget : (forget T).Additive where
  map_add := rfl

/-- The forgetful functor `C^G ⥤ C` reflects isomorphisms (`isoMk`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance reflectsIsomorphisms_forget : (forget T).ReflectsIsomorphisms where
  reflects f hf := (isoMk (@asIso _ _ _ _ ((forget T).map f) hf) f.2).isIso_hom

variable {J : Type u₄} [Category.{v₄} J] {K : J ⥤ T.Equivariantization}

variable (K) in
/-- The equivariant structures of a diagram `K` in `C^G` as a natural isomorphism
`T_g ∘ (forget ∘ K) ≅ forget ∘ K`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def diagramIso (g : G) :
    (K ⋙ forget T) ⋙ (T.action.obj ⟨g⟩).toFunctor ≅ K ⋙ forget T :=
  NatIso.ofComponents (fun j => (K.obj j).iso g) fun f => (K.map f).2 g

/-- The limit in `C^G`, computed in `C`: the limit `L` of the underlying diagram with
`u_g : T_g L ≅ L` induced by the `u_g` of the diagram (`T_g` preserves `L`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def limitObj {c : Cone (K ⋙ forget T)} (hc : IsLimit c) : T.Equivariantization where
  obj := c.pt
  iso g := IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g)
  iso_mul g h := hc.hom_ext fun j => by
    have hπ (a : G) : (IsLimit.conePointsIsoOfNatIso
        (isLimitOfPreserves (T.action.obj ⟨a⟩).toFunctor hc) hc (diagramIso T K a)).hom ≫
          c.π.app j = (T.action.obj ⟨a⟩).map (c.π.app j) ≫ ((K.obj j).iso a).hom :=
      IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ j
    have hn := (μ T.action ⟨g⟩ ⟨h⟩).hom.naturality (c.π.app j)
    simp only [Category.assoc, hπ]
    simp only [← Functor.map_comp_assoc, hπ]
    simp only [Functor.map_comp, Category.assoc, ← (K.obj j).iso_mul g h]
    exact ((reassoc_of% hn) _).symm

/-- The limit cone in `C^G` over `K`, with the legs of the limit cone in `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def limitCone {c : Cone (K ⋙ forget T)} (hc : IsLimit c) : Cone K where
  pt := limitObj T hc
  π :=
    { app j := ⟨c.π.app j, fun g => (IsLimit.conePointsIsoOfNatIso_hom_comp
        (isLimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g) j).symm⟩
      naturality _ _ f := Subtype.ext (c.π.naturality f) }

/-- `limitCone` is a limit cone.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def isLimitLimitCone {c : Cone (K ⋙ forget T)} (hc : IsLimit c) :
    IsLimit (limitCone T hc) where
  lift s := ⟨hc.lift ((forget T).mapCone s), fun g => hc.hom_ext fun j => by
    have hπ : (IsLimit.conePointsIsoOfNatIso
        (isLimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g)).hom ≫
          c.π.app j = (T.action.obj ⟨g⟩).map (c.π.app j) ≫ ((K.obj j).iso g).hom :=
      IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ j
    have hf : hc.lift ((forget T).mapCone s) ≫ c.π.app j = (s.π.app j).1 := hc.fac _ j
    erw [Category.assoc, Category.assoc, hπ, ← Functor.map_comp_assoc, hf]
    exact (s.π.app j).2 g⟩
  fac s j := Subtype.ext (hc.fac ((forget T).mapCone s) j)
  uniq s m hm := Subtype.ext (hc.uniq ((forget T).mapCone s) m.1 fun j =>
    congrArg Subtype.val (hm j))

/-- The colimit in `C^G`, computed in `C`: the colimit `L` of the underlying diagram with
`u_g : T_g L ≅ L` induced by the `u_g` of the diagram (`T_g` preserves `L`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def colimitObj {c : Cocone (K ⋙ forget T)} (hc : IsColimit c) :
    T.Equivariantization where
  obj := c.pt
  iso g := IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g)
  iso_mul g h := (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor
      (isColimitOfPreserves (T.action.obj ⟨h⟩).toFunctor hc)).hom_ext fun j => by
    have hι (a : G) : (T.action.obj ⟨a⟩).map (c.ι.app j) ≫ (IsColimit.coconePointsIsoOfNatIso
        (isColimitOfPreserves (T.action.obj ⟨a⟩).toFunctor hc) hc (diagramIso T K a)).hom =
          ((K.obj j).iso a).hom ≫ c.ι.app j :=
      IsColimit.comp_coconePointsIsoOfNatIso_hom
        (isColimitOfPreserves (T.action.obj ⟨a⟩).toFunctor hc) hc (diagramIso T K a) j
    have hn := (μ T.action ⟨g⟩ ⟨h⟩).hom.naturality (c.ι.app j)
    simp only [Functor.mapCocone_ι_app]
    rw [← Functor.map_comp_assoc, hι h, Functor.map_comp_assoc, hι g,
      ← reassoc_of% ((K.obj j).iso_mul g h), ← hι (g * h)]
    exact (reassoc_of% hn) _

/-- The colimit cocone in `C^G` under `K`, with the legs of the colimit cocone in `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def colimitCocone {c : Cocone (K ⋙ forget T)} (hc : IsColimit c) : Cocone K where
  pt := colimitObj T hc
  ι :=
    { app j := ⟨c.ι.app j, fun g => IsColimit.comp_coconePointsIsoOfNatIso_hom
        (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g) j⟩
      naturality _ _ f := Subtype.ext (c.ι.naturality f) }

/-- `colimitCocone` is a colimit cocone.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def isColimitColimitCocone {c : Cocone (K ⋙ forget T)} (hc : IsColimit c) :
    IsColimit (colimitCocone T hc) where
  desc s := ⟨hc.desc ((forget T).mapCocone s), fun g =>
    (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc).hom_ext fun j => by
      have hι : (T.action.obj ⟨g⟩).map (c.ι.app j) ≫ (IsColimit.coconePointsIsoOfNatIso
          (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g)).hom =
            ((K.obj j).iso g).hom ≫ c.ι.app j :=
        IsColimit.comp_coconePointsIsoOfNatIso_hom
          (isColimitOfPreserves (T.action.obj ⟨g⟩).toFunctor hc) hc (diagramIso T K g) j
      have hf : c.ι.app j ≫ hc.desc ((forget T).mapCocone s) = (s.ι.app j).1 := hc.fac _ j
      simp only [Functor.mapCocone_ι_app]
      erw [← Functor.map_comp_assoc, hf, reassoc_of% hι, hf]
      exact (s.ι.app j).2 g⟩
  fac s j := Subtype.ext (hc.fac ((forget T).mapCocone s) j)
  uniq s m hm := Subtype.ext (hc.uniq ((forget T).mapCocone s) m.1 fun j =>
    congrArg Subtype.val (hm j))

/-- `C^G` has the limits of shape `J` that `C` has, computed in `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance hasLimitsOfShape [HasLimitsOfShape J C] : HasLimitsOfShape J T.Equivariantization where
  has_limit K := ⟨⟨⟨limitCone T (limit.isLimit (K ⋙ forget T)), isLimitLimitCone T _⟩⟩⟩

/-- `C^G` has the colimits of shape `J` that `C` has, computed in `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J T.Equivariantization where
  has_colimit K :=
    ⟨⟨⟨colimitCocone T (colimit.isColimit (K ⋙ forget T)), isColimitColimitCocone T _⟩⟩⟩

/-- The forgetful functor `C^G ⥤ C` preserves the limits of shape `J` (they are computed in `C`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance preservesLimitsOfShape_forget [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (forget T) where
  preservesLimit {K} := preservesLimit_of_preserves_limit_cone
    (isLimitLimitCone T (limit.isLimit (K ⋙ forget T)))
    ((limit.isLimit (K ⋙ forget T)).ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm))

/-- The forgetful functor `C^G ⥤ C` preserves the colimits of shape `J` (they are computed
in `C`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
instance preservesColimitsOfShape_forget [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (forget T) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone T (colimit.isColimit (K ⋙ forget T)))
    ((colimit.isColimit (K ⋙ forget T)).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))

end Limits

end Equivariantization

end TensorAction

/-- *Gauging* `C` by a topological symmetry `ρ`: the equivariantization `(C_G^×)^G` of a chosen
`G`-crossed extension `C_G^×` of `(C, ρ)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [31], [49].
Catalogue: qt-con-gauging-of-a-modular-tensor-category. -/
abbrev GCrossedExtension.Gauging [HasFiniteBiproducts C] [Finite G] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D] [BraidedCategory D]
    {cls : G →* LinearBraidedTensorAut k D} {ρ : TopologicalSymmetry k G D cls}
    (E : GCrossedExtension k G C D ρ) : Type _ :=
  E.toTensorAction.Equivariantization

end Action

section Abelian

variable {k : Type w} [Field k] {G : Type u₃} [Group G] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [Linear k C]

/-- `C^G` is abelian when `C` is: kernels, cokernels and finite products are computed in `C`
(each `T_g` is an additive autoequivalence, so it preserves them), and the coimage-image
comparison of `f` is that of the underlying morphism, an isomorphism reflected by `forget`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.7, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable instance TensorAction.Equivariantization.instAbelian (T : TensorAction k G C) :
    Abelian T.Equivariantization :=
  haveI : HasFiniteProducts T.Equivariantization := ⟨fun _ => inferInstance⟩
  haveI : HasKernels T.Equivariantization := ⟨fun _ => inferInstance⟩
  haveI : HasCokernels T.Equivariantization := ⟨fun _ => inferInstance⟩
  haveI : ∀ {X Y : T.Equivariantization} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun f => by
    have : IsIso ((TensorAction.Equivariantization.forget T).map
        (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso
        (TensorAction.Equivariantization.forget T) f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ (TensorAction.Equivariantization.forget T)
  Abelian.ofCoimageImageComparisonIsIso

end Abelian

section Braiding

attribute [local instance] Fintype.ofFinite

namespace Grading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [HasFiniteBiproducts C] {G : Type u₃} [Group G] [Finite G] (γ : Grading C G) (X : C)

/-- The homogeneous component `X_g` of `X`, from the chosen decomposition `X ≅ ⊕_g X_g`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def part (g : G) : C := (γ.exists_iso_biproduct X).choose g

/-- The chosen decomposition `X ≅ ⊕_g X_g` into homogeneous components.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def isoBiproduct : X ≅ ⨁ γ.part X :=
  (γ.exists_iso_biproduct X).choose_spec.2.some

/-- The projection `X ⟶ X_g` onto the homogeneous component of degree `g`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def proj (g : G) : X ⟶ γ.part X g := (γ.isoBiproduct X).hom ≫ biproduct.π _ g

/-- The inclusion `X_g ⟶ X` of the homogeneous component of degree `g`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def incl (g : G) : γ.part X g ⟶ X := biproduct.ι _ g ≫ (γ.isoBiproduct X).inv

/-- The chosen `X_g` lies in `C_g`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem part_mem (g : G) : γ.component g (γ.part X g) :=
  (γ.exists_iso_biproduct X).choose_spec.1 g

/-- `X_g ⟶ X ⟶ X_g` is the identity.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem incl_proj (g : G) : γ.incl X g ≫ γ.proj X g = 𝟙 _ := by
  simp only [incl, proj, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]

/-- `X_g ⟶ X ⟶ X_h` vanishes for `g ≠ h`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem incl_proj_of_ne {g h : G} (hgh : g ≠ h) : γ.incl X g ≫ γ.proj X h = 0 := by
  simp only [incl, proj, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_ne _ hgh]

/-- `Σ_g p_g = 𝟙 X` for the homogeneous idempotents `p_g = X ⟶ X_g ⟶ X`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem sum_proj_incl : ∑ g, γ.proj X g ≫ γ.incl X g = 𝟙 X := by
  calc ∑ g, γ.proj X g ≫ γ.incl X g = (γ.isoBiproduct X).hom ≫
        (∑ g, biproduct.π (γ.part X) g ≫ biproduct.ι _ g) ≫ (γ.isoBiproduct X).inv := by
        simp only [proj, incl, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by
      have h := Limits.IsBilimit.total (biproduct.isBilimit (γ.part X))
      convert congrArg (fun t => (γ.isoBiproduct X).hom ≫ t ≫ (γ.isoBiproduct X).inv) h using 1
      simp only [Category.id_comp, Iso.hom_inv_id]

/-- Morphisms out of `X ⊗ W` agreeing on every `X_g ⊗ W` are equal.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem hom_ext_whiskerRight [MonoidalPreadditive C] {W V : C} {f f' : X ⊗ W ⟶ V}
    (h : ∀ g, γ.incl X g ▷ W ≫ f = γ.incl X g ▷ W ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← id_whiskerRight, ← γ.sum_proj_incl X,
    sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, h]

/-- Morphisms out of `A ⊗ (X ⊗ Z)` agreeing on every `A ⊗ (X_g ⊗ Z)` are equal.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.3, unnumbered.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
private theorem hom_ext_whiskerLeft_whiskerRight [MonoidalPreadditive C] (A : C) {Z V : C}
    {f f' : A ⊗ (X ⊗ Z) ⟶ V}
    (h : ∀ g, A ◁ (γ.incl X g ▷ Z) ≫ f = A ◁ (γ.incl X g ▷ Z) ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← whiskerLeft_id, ← id_whiskerRight,
    ← γ.sum_proj_incl X, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc, h]

end Grading

namespace GCrossedBraiding

variable {k : Type w} [Field k] {G : Type u₃} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  (E : GCrossedBraiding k G C)

/-- The braiding of `C^G` on a homogeneous `Z ∈ C_g` against an equivariant
`(Y, v)`: `(v_g ▷ Z) ∘ c_{Z,Y} : Z ⊗ Y ⟶ Y ⊗ Z`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, unnumbered.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.4.3.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def equivariantBraidingOfMem {g : G} {Z : C} (hZ : E.component g Z)
    (Y : E.toTensorAction.Equivariantization) : Z ⊗ Y.obj ⟶ Y.obj ⊗ Z :=
  (E.braiding hZ Y.obj).hom ≫ (Y.iso g).hom ▷ Z

/-- The inverse `c_{Z,Y}⁻¹ ∘ (v_g⁻¹ ▷ Z)` of `equivariantBraidingOfMem`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, unnumbered.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.4.3.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def equivariantBraidingOfMemInv {g : G} {Z : C} (hZ : E.component g Z)
    (Y : E.toTensorAction.Equivariantization) : Y.obj ⊗ Z ⟶ Z ⊗ Y.obj :=
  (Y.iso g).inv ▷ Z ≫ (E.braiding hZ Y.obj).inv

/-- The braiding of `C^G` on the underlying objects,
`c̃_{X,(Y,v)} = Σ_g (v_g ▷ X_g) ∘ c_{X_g,Y}` through the homogeneous components of `X`.
Convention: `⊗` is additive in each variable, as in a fusion category; without this the sum over a decomposition of `X` need be neither invertible nor independent of the decomposition.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, unnumbered.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.4.3.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def equivariantBraiding [MonoidalPreadditive C] (X : C)
    (Y : E.toTensorAction.Equivariantization) :
    X ⊗ Y.obj ⟶ Y.obj ⊗ X :=
  ∑ g, E.proj X g ▷ Y.obj ≫ E.equivariantBraidingOfMem (E.part_mem X g) Y ≫ Y.obj ◁ E.incl X g

/-- The inverse of `equivariantBraiding`, `Σ_g c_{X_g,Y}⁻¹ ∘ (v_g⁻¹ ▷ X_g)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, unnumbered.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.4.3.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable def equivariantBraidingInv (X : C) (Y : E.toTensorAction.Equivariantization) :
    Y.obj ⊗ X ⟶ X ⊗ Y.obj :=
  ∑ g, Y.obj ◁ E.proj X g ≫ E.equivariantBraidingOfMemInv (E.part_mem X g) Y ≫
    E.incl X g ▷ Y.obj

variable [MonoidalPreadditive C]

/-- The braided category `C^G` of a `G`-crossed braided `C`, with braiding
`c̃_{(X,u),(Y,v)} = Σ_g (v_g ▷ X_g) ∘ c_{X_g,Y}`. Needs `C` additive monoidal. The local facts
are its proof obligations: naturality across degrees (zero) and within one, independence of the
decomposition, the inverse laws, equivariance (from `braiding_act` and the cocycle law) and the
two hexagons (from `hexagon_right`, `hexagon_left`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, unnumbered.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.4.3.
Catalogue: qt-con-equivariantization-of-a-g-crossed-braided-category. -/
noncomputable instance instBraidedCategory :
    BraidedCategory E.toTensorAction.Equivariantization :=
  have ofMem_hom_inv {g : G} {Z : C} (hZ : E.component g Z)
      (Y : E.toTensorAction.Equivariantization) :
      E.equivariantBraidingOfMem hZ Y ≫ E.equivariantBraidingOfMemInv hZ Y = 𝟙 _ := by
    simp only [equivariantBraidingOfMem, equivariantBraidingOfMemInv, Category.assoc,
      hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
  have ofMem_inv_hom {g : G} {Z : C} (hZ : E.component g Z)
      (Y : E.toTensorAction.Equivariantization) :
      E.equivariantBraidingOfMemInv hZ Y ≫ E.equivariantBraidingOfMem hZ Y = 𝟙 _ := by
    simp only [equivariantBraidingOfMem, equivariantBraidingOfMemInv, Category.assoc,
      Iso.inv_hom_id_assoc, inv_hom_whiskerRight]
  have ofMem_naturality {g g' : G} {Z Z' : C} (hZ : E.component g Z)
      (hZ' : E.component g' Z') (Y : E.toTensorAction.Equivariantization) (f : Z ⟶ Z') :
      E.equivariantBraidingOfMem hZ Y ≫ Y.obj ◁ f =
        f ▷ Y.obj ≫ E.equivariantBraidingOfMem hZ' Y := by
    by_cases h : g = g'
    · subst h
      rw [equivariantBraidingOfMem, equivariantBraidingOfMem, Category.assoc,
        ← whisker_exchange, ← reassoc_of% (E.braiding_naturality_left hZ hZ' f Y.obj)]
    · rw [E.hom_eq_zero h hZ hZ' f, MonoidalPreadditive.whiskerLeft_zero,
        MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp]
  have sum_comp {I J : Type u₃} [Fintype I] [Fintype J] {X X' : C}
      (Y : E.toTensorAction.Equivariantization) {d : I → G} {Z : I → C}
      (hZ : ∀ i, E.component (d i) (Z i)) (a : ∀ i, X ⟶ Z i) (b : ∀ i, Z i ⟶ X)
      (hab : ∑ i, a i ≫ b i = 𝟙 X) {d' : J → G} {Z' : J → C}
      (hZ' : ∀ j, E.component (d' j) (Z' j)) (a' : ∀ j, X' ⟶ Z' j) (b' : ∀ j, Z' j ⟶ X')
      (hab' : ∑ j, a' j ≫ b' j = 𝟙 X') (f : X ⟶ X') :
      ∑ i, a i ▷ Y.obj ≫ E.equivariantBraidingOfMem (hZ i) Y ≫ Y.obj ◁ (b i ≫ f) =
        ∑ j, (f ≫ a' j) ▷ Y.obj ≫ E.equivariantBraidingOfMem (hZ' j) Y ≫ Y.obj ◁ b' j := by
    have h1 : ∀ i, a i ▷ Y.obj ≫ E.equivariantBraidingOfMem (hZ i) Y ≫ Y.obj ◁ (b i ≫ f) =
        ∑ j, (a i ≫ b i ≫ f ≫ a' j) ▷ Y.obj ≫ E.equivariantBraidingOfMem (hZ' j) Y ≫
          Y.obj ◁ b' j := by
      intro i
      rw [← Category.comp_id (b i ≫ f), ← hab', Preadditive.comp_sum, whiskerLeft_sum,
        Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (b i ≫ f) ≫ a' j ≫ b' j = (b i ≫ f ≫ a' j) ≫ b' j by
          simp only [Category.assoc], whiskerLeft_comp,
        reassoc_of% (ofMem_naturality (hZ i) (hZ' j) Y (b i ≫ f ≫ a' j))]
      simp only [comp_whiskerRight, Category.assoc]
    have h2 : ∀ j, ∑ i, a i ≫ b i ≫ f ≫ a' j = f ≫ a' j := fun j => by
      have h := congrArg (· ≫ f ≫ a' j) hab
      simpa only [Preadditive.sum_comp, Category.assoc, Category.id_comp] using h
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Preadditive.sum_comp, ← sum_whiskerRight, h2]
  have of_mem {g : G} {X : C} (hX : E.component g X) (Y : E.toTensorAction.Equivariantization) :
      E.equivariantBraiding X Y = E.equivariantBraidingOfMem hX Y := by
    have h := sum_comp Y (I := PUnit) (fun _ => hX) (fun _ => 𝟙 X) (fun _ => 𝟙 X)
      (by rw [Fintype.sum_unique, Category.id_comp]) (E.part_mem X) (E.proj X) (E.incl X)
      (E.sum_proj_incl X) (𝟙 X)
    rw [Fintype.sum_unique, id_whiskerRight, Category.comp_id, whiskerLeft_id, Category.id_comp,
      Category.comp_id] at h
    simp only [Category.id_comp] at h
    exact h.symm
  have naturality_left {X X' : C} (f : X ⟶ X') (Y : E.toTensorAction.Equivariantization) :
      f ▷ Y.obj ≫ E.equivariantBraiding X' Y = E.equivariantBraiding X Y ≫ Y.obj ◁ f := by
    have h := sum_comp Y (E.part_mem X) (E.proj X) (E.incl X)
      (E.sum_proj_incl X) (E.part_mem X') (E.proj X') (E.incl X') (E.sum_proj_incl X') f
    simp only [equivariantBraiding, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp] at h ⊢
    exact h.symm
  have naturality_right (X : C) {Y Y' : E.toTensorAction.Equivariantization} (f : Y ⟶ Y') :
      X ◁ f.1 ≫ E.equivariantBraiding X Y' = E.equivariantBraiding X Y ≫ f.1 ▷ X := by
    simp only [equivariantBraiding, equivariantBraidingOfMem, Preadditive.comp_sum,
      Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [whisker_exchange_assoc, reassoc_of% (E.braiding_naturality_right _ f.1),
      ← comp_whiskerRight_assoc, f.2 g, comp_whiskerRight_assoc, whisker_exchange]
  have hom_inv (X : C) (Y : E.toTensorAction.Equivariantization) :
      E.equivariantBraiding X Y ≫ E.equivariantBraidingInv X Y = 𝟙 _ := by
    simp only [equivariantBraiding, equivariantBraidingInv, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc]
    have h : ∀ g, ∑ h, E.proj X g ▷ Y.obj ≫ E.equivariantBraidingOfMem (E.part_mem X g) Y ≫
        Y.obj ◁ E.incl X g ≫ Y.obj ◁ E.proj X h ≫
          E.equivariantBraidingOfMemInv (E.part_mem X h) Y ≫ E.incl X h ▷ Y.obj =
        (E.proj X g ≫ E.incl X g) ▷ Y.obj := fun g => by
      rw [Finset.sum_eq_single g (fun h _ hgh => by
        rw [← whiskerLeft_comp_assoc, E.incl_proj_of_ne X (Ne.symm hgh),
          MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, comp_zero])
        (fun h => absurd (Finset.mem_univ g) h), ← whiskerLeft_comp_assoc, E.incl_proj,
        whiskerLeft_id, Category.id_comp, reassoc_of% (ofMem_hom_inv (E.part_mem X g) Y),
        comp_whiskerRight]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => h g, ← sum_whiskerRight,
      E.sum_proj_incl, id_whiskerRight]
  have inv_hom (X : C) (Y : E.toTensorAction.Equivariantization) :
      E.equivariantBraidingInv X Y ≫ E.equivariantBraiding X Y = 𝟙 _ := by
    simp only [equivariantBraiding, equivariantBraidingInv, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc]
    have h : ∀ g, ∑ h, Y.obj ◁ E.proj X g ≫ E.equivariantBraidingOfMemInv (E.part_mem X g) Y ≫
        E.incl X g ▷ Y.obj ≫ E.proj X h ▷ Y.obj ≫
          E.equivariantBraidingOfMem (E.part_mem X h) Y ≫ Y.obj ◁ E.incl X h =
        Y.obj ◁ (E.proj X g ≫ E.incl X g) := fun g => by
      rw [Finset.sum_eq_single g (fun h _ hgh => by
        rw [← comp_whiskerRight_assoc, E.incl_proj_of_ne X (Ne.symm hgh),
          MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero])
        (fun h => absurd (Finset.mem_univ g) h), ← comp_whiskerRight_assoc, E.incl_proj,
        id_whiskerRight, Category.id_comp, reassoc_of% (ofMem_inv_hom (E.part_mem X g) Y),
        whiskerLeft_comp]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => h g, ← whiskerLeft_sum,
      E.sum_proj_incl, whiskerLeft_id]
  have iso_conj_hom (Y : E.toTensorAction.Equivariantization) (a g : G) :
      (μ E.action ⟨a * g * a⁻¹⟩ ⟨a⟩ ≫
          E.action.map (Discrete.eqToHom (inv_mul_cancel_right (a * g) a)) ≫
            δ E.action ⟨a⟩ ⟨g⟩).hom.app Y.obj ≫
        (E.action.obj ⟨a⟩).map (Y.iso g).hom ≫ (Y.iso a).hom =
      (E.action.obj ⟨a * g * a⁻¹⟩).map (Y.iso a).hom ≫ (Y.iso (a * g * a⁻¹)).hom := by
    have he : ∀ {x y : G} (h : x = y), (E.action.map (Discrete.eqToHom h)).hom.app Y.obj ≫
        (Y.iso y).hom = (Y.iso x).hom := by
      rintro x _ rfl
      simp only [eqToHom_refl, Discrete.functor_map_id, LaxMonoidalFunctor.id_hom,
        NatTrans.id_app, Category.id_comp]
    have hδ : (δ E.action ⟨a⟩ ⟨g⟩).hom.app Y.obj ≫ (μ E.action ⟨a⟩ ⟨g⟩).hom.app Y.obj =
        𝟙 _ := by
      rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, Functor.Monoidal.δ_μ]
      rfl
    rw [← Y.iso_mul a g, LaxMonoidalFunctor.comp_hom, LaxMonoidalFunctor.comp_hom,
      NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, reassoc_of% hδ, he,
      Y.iso_mul]
  have equivariant (a : G) (X Y : E.toTensorAction.Equivariantization) :
      ((X.iso a).hom ⊗ₘ (Y.iso a).hom) ≫ E.equivariantBraiding X.obj Y =
        μ (E.action.obj ⟨a⟩).toFunctor X.obj Y.obj ≫
          (E.action.obj ⟨a⟩).map (E.equivariantBraiding X.obj Y) ≫
            inv (μ (E.action.obj ⟨a⟩).toFunctor Y.obj X.obj) ≫
              ((Y.iso a).hom ⊗ₘ (X.iso a).hom) := by
    obtain ⟨_, _⟩ := E.isLinear a
    have hdec : ∑ g, (E.action.obj ⟨a⟩).map (E.proj X.obj g) ≫
        (E.action.obj ⟨a⟩).map (E.incl X.obj g) = 𝟙 _ := by
      simp only [← Functor.map_comp, ← Functor.map_sum, E.sum_proj_incl, Functor.map_id]
    have h := sum_comp Y
      (fun g => E.component_act (g := a) (E.part_mem X.obj g))
      (fun g => (E.action.obj ⟨a⟩).map (E.proj X.obj g))
      (fun g => (E.action.obj ⟨a⟩).map (E.incl X.obj g)) hdec
      (E.part_mem X.obj) (E.proj X.obj) (E.incl X.obj) (E.sum_proj_incl X.obj) (X.iso a).hom
    have h' : (X.iso a).hom ▷ Y.obj ≫ E.equivariantBraiding X.obj Y =
        ∑ g, (E.action.obj ⟨a⟩).map (E.proj X.obj g) ▷ Y.obj ≫
          E.equivariantBraidingOfMem (E.component_act (g := a) (E.part_mem X.obj g)) Y ≫
            Y.obj ◁ ((E.action.obj ⟨a⟩).map (E.incl X.obj g) ≫ (X.iso a).hom) := by
      rw [h, equivariantBraiding, Preadditive.comp_sum]
      simp only [comp_whiskerRight, Category.assoc]
    rw [tensorHom_def', Category.assoc, h', Preadditive.comp_sum, equivariantBraiding,
      Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [equivariantBraidingOfMem, Functor.map_comp, Category.assoc]
    rw [whisker_exchange_assoc, reassoc_of% (E.braiding_naturality_right _ (Y.iso a).hom),
      ← μ_natural_left_assoc, reassoc_of% (E.braiding_act a (E.part_mem X.obj g) Y.obj),
      ← μ_natural_left_assoc, ← μ_natural_right_assoc, IsIso.hom_inv_id_assoc, tensorHom_def,
      ← whisker_exchange_assoc, whiskerLeft_comp, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      iso_conj_hom]
  have incl_whiskerRight (X : C) (g : G) (Y : E.toTensorAction.Equivariantization) :
      E.incl X g ▷ Y.obj ≫ E.equivariantBraiding X Y =
        E.equivariantBraidingOfMem (E.part_mem X g) Y ≫ Y.obj ◁ E.incl X g := by
    rw [naturality_left, of_mem (E.part_mem X g)]
  have hexagon_forward_of_mem {g : G} {X : C} (hX : E.component g X)
      (Y Z : E.toTensorAction.Equivariantization) :
      E.equivariantBraidingOfMem hX (Y ⊗ Z) ≫ (α_ Y.obj Z.obj X).hom =
        (α_ X Y.obj Z.obj).inv ≫ E.equivariantBraidingOfMem hX Y ▷ Z.obj ≫
          (α_ Y.obj X Z.obj).hom ≫ Y.obj ◁ E.equivariantBraidingOfMem hX Z := by
    have hμ : μ (E.action.obj ⟨g⟩).toFunctor Y.obj Z.obj ▷ X ≫
        inv (μ (E.action.obj ⟨g⟩).toFunctor Y.obj Z.obj) ▷ X = 𝟙 _ := by
      rw [← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight]
    change ((E.braiding hX (Y.obj ⊗ Z.obj)).hom ≫
        (inv (μ (E.action.obj ⟨g⟩).toFunctor Y.obj Z.obj) ≫
          ((Y.iso g).hom ⊗ₘ (Z.iso g).hom)) ▷ X) ≫ (α_ Y.obj Z.obj X).hom = _
    rw [E.hexagon_right hX]
    simp only [equivariantBraidingOfMem, tensorHom_def, Category.assoc, comp_whiskerRight,
      reassoc_of% hμ]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
      Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp]
  have hexagon_reverse_of_mem {g h : G} {X Y : C} (hX : E.component g X)
      (hY : E.component h Y) (Z : E.toTensorAction.Equivariantization) :
      (α_ X Y Z.obj).inv ≫ E.equivariantBraidingOfMem (E.tensor_mem hX hY) Z ≫
        (α_ Z.obj X Y).inv = X ◁ E.equivariantBraidingOfMem hY Z ≫ (α_ X Z.obj Y).inv ≫
          E.equivariantBraidingOfMem hX Z ▷ Y := by
    have hn := E.braiding_naturality_right hX (Z.iso h).hom
    rw [equivariantBraidingOfMem, E.hexagon_left hX hY]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, Z.iso_mul g h, comp_whiskerRight_assoc,
      ← associator_naturality_left_assoc, ← associator_naturality_left_assoc, Iso.hom_inv_id,
      Category.comp_id, ← comp_whiskerRight_assoc, ← hn, Iso.inv_hom_id_assoc,
      equivariantBraidingOfMem, equivariantBraidingOfMem, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hexagon_forward (X : C) (Y Z : E.toTensorAction.Equivariantization) :
      (α_ X Y.obj Z.obj).hom ≫ E.equivariantBraiding X (Y ⊗ Z) ≫ (α_ Y.obj Z.obj X).hom =
        E.equivariantBraiding X Y ▷ Z.obj ≫ (α_ Y.obj X Z.obj).hom ≫
          Y.obj ◁ E.equivariantBraiding X Z := by
    rw [← cancel_epi (α_ X Y.obj Z.obj).inv, Iso.inv_hom_id_assoc]
    refine E.hom_ext_whiskerRight X fun g => ?_
    refine ((reassoc_of% (incl_whiskerRight X g (Y ⊗ Z))) _).trans ?_
    refine (congrArg (E.equivariantBraidingOfMem (E.part_mem X g) (Y ⊗ Z) ≫ ·)
      (associator_naturality_right Y.obj Z.obj (E.incl X g))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Y.obj ◁ Z.obj ◁ E.incl X g)
      (hexagon_forward_of_mem (E.part_mem X g) Y Z)).trans ?_
    rw [associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, incl_whiskerRight, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp,
      incl_whiskerRight, whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (Category.assoc _ _ _))))
  have hexagon_reverse (X Y : C) (Z : E.toTensorAction.Equivariantization) :
      (α_ X Y Z.obj).inv ≫ E.equivariantBraiding (X ⊗ Y) Z ≫ (α_ Z.obj X Y).inv =
        X ◁ E.equivariantBraiding Y Z ≫ (α_ X Z.obj Y).inv ≫
          E.equivariantBraiding X Z ▷ Y := by
    refine E.hom_ext_whiskerRight X fun g => ?_
    refine E.hom_ext_whiskerLeft_whiskerRight Y (E.part X g) fun h => ?_
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
    conv_lhs =>
      rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, ← tensorHom_def, reassoc_of% naturality_left,
        of_mem (E.tensor_mem (E.part_mem X g) (E.part_mem Y h)),
        tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right,
        associator_inv_naturality_middle_assoc,
        reassoc_of% (hexagon_reverse_of_mem (E.part_mem X g) (E.part_mem Y h))]
    conv_rhs =>
      rw [← whiskerLeft_comp_assoc, incl_whiskerRight,
        ← whisker_exchange_assoc, whiskerLeft_comp_assoc, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight, incl_whiskerRight, comp_whiskerRight,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange]
  { braiding X Y := TensorAction.Equivariantization.isoMk (X := X ⊗ Y) (Y := Y ⊗ X)
      ⟨E.equivariantBraiding X.obj Y, E.equivariantBraidingInv X.obj Y,
        hom_inv X.obj Y, inv_hom X.obj Y⟩ fun a => by
        change (E.action.obj ⟨a⟩).map (E.equivariantBraiding X.obj Y) ≫
            inv (μ (E.action.obj ⟨a⟩).toFunctor Y.obj X.obj) ≫
              ((Y.iso a).hom ⊗ₘ (X.iso a).hom) =
          (inv (μ (E.action.obj ⟨a⟩).toFunctor X.obj Y.obj) ≫
            ((X.iso a).hom ⊗ₘ (Y.iso a).hom)) ≫ E.equivariantBraiding X.obj Y
        rw [Category.assoc, equivariant, IsIso.inv_hom_id_assoc]
    braiding_naturality_right X _ _ f := Subtype.ext (naturality_right X.obj f)
    braiding_naturality_left f Z := Subtype.ext (naturality_left f.1 Z)
    hexagon_forward X Y Z := Subtype.ext (hexagon_forward X.obj Y Z)
    hexagon_reverse X Y Z := Subtype.ext (hexagon_reverse X.obj Y.obj Z) }

end GCrossedBraiding

end Braiding

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A *`G`-crossed modular* structure: `C` is fusion over `ℂ` and the trivial component is
nondegenerate: a transparent `X ∈ C_1` for the braiding `(u ▷ X) ∘ c_{X,Y}` of `C_1`
(`u : T_1 ≅ 𝟭`) is a multiple of `𝟙`. With the grading faithful this makes `C^G`
nondegenerate (DGNO).
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [79].
Catalogue: qt-def-g-crossed-modular-category. -/
def GCrossedBraiding.IsModular {G : Type u₃} [Group G] [Finite G] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] (E : GCrossedBraiding ℂ G C) : Prop :=
  IsFusionCategory ℂ C ∧ ∀ (X : C) (hX : E.component 1 X),
    (∀ (Y : C) (hY : E.component 1 Y),
      (E.braiding hX Y).hom ≫ (η E.action).hom.app Y ▷ X ≫ (E.braiding hY X).hom ≫
        (η E.action).hom.app X ▷ Y = 𝟙 (X ⊗ Y)) →
      ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)

end MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A module `M` over a monoid `A` is *local* (dyslectic): the action is unchanged by the
monodromy, `γ ∘ c_{M,A} ∘ c_{A,M} = γ`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
Catalogue: qt-def-boson-condensation. -/
def Mod.IsLocal {A : C} [MonObj A] (M : Mod C A) : Prop :=
  (β_ A M.X).hom ≫ (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) =
    ModObj.smul (M := A) (X := M.X)

namespace BraidedCategory

variable [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type u₃} [Group G] [Finite G]

/-- `A` is the *algebra of functions on the finite group `G`* for a braided `ℂ`-linear full
embedding `ι : Rep(G) ⥤ C` with trivial twists (so `E = ι(Rep G)` is a Tannakian ribbon
subcategory): a commutative separable algebra in `E` containing each simple `V` with multiplicity
`dim V`. The binder `[Finite G]` is carried by every declaration built on this one.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-con-de-equivariantization. -/
structure IsFunctionAlgebra [Finite G] (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] :
    Prop where
  full : ι.Full
  faithful : ι.Faithful
  linear : ∃ _ : ι.Additive, ι.Linear ℂ
  twist_eq (V : FDRep ℂ G) : (BalancedCategory.twist (ι.obj V)).hom = 𝟙 _
  mem : ι.essImage A
  mul_comm : (β_ A A).hom ≫ MonObj.mul = MonObj.mul
  finrank_simple (V : FDRep ℂ G) :
    Simple V → Module.finrank ℂ (ι.obj V ⟶ A) = Module.finrank ℂ V
  separable : ∃ Δ : A ⟶ A ⊗ A, Δ ≫ MonObj.mul = 𝟙 A ∧
    MonObj.mul ≫ Δ = A ◁ Δ ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A ∧
    MonObj.mul ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul

/-- Auxiliary: a function algebra `A` together with a faithful action `σ : G →* Aut(A)` by
algebra automorphisms, meant as the translation action of `G` on `Fun(G)`. Nothing here ties `σ`
to the translations: precomposing `σ` with an automorphism of `G` gives another such structure,
which relabels the components `(C_G)_g`. The notion with `σ` tied to the right translations is
`TranslationFunctionAlgebra`. The `G`-grading of `C_G` is read off `σ`.
Not claimed: that a faithful `σ` is the translation action up to an automorphism of `G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15] (auxiliary; the printed notion is `TranslationFunctionAlgebra`).
Catalogue: qt-con-de-equivariantization. -/
structure FunctionAlgebra (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] extends
    IsFunctionAlgebra ι A where
  /-- The translation action `σ_g : A ≅ A`. -/
  σ : G →* Aut A
  isMonHom (g : G) : IsMonHom (σ g).hom
  injective : Function.Injective σ

section Translation

variable {G : Type} [Group G] [Finite G]

variable (G) in
/-- The *regular algebra* `Fun(G)` in `Rep(G) = FDRep ℂ G`: the functions `G → ℂ`, with `G`
acting by left translations `(g · f)(x) = f(g⁻¹x)` (Mathlib's `leftRegular`); its algebra
structure is `funRepMonObj` and the right translations are `rightTranslation`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-con-de-equivariantization. -/
noncomputable abbrev funRep : FDRep ℂ G :=
  FDRep.of (TannakaDuality.FiniteGroup.leftRegular (k := ℂ) (G := G))

variable (G) in
/-- `Fun(G)` is an algebra (monoid object) of `FDRep ℂ G`: pointwise product and constant unit,
both `G`-equivariant.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-con-de-equivariantization. -/
noncomputable instance funRepMonObj : MonObj (funRep G) where
  one := ⟨FGModuleCat.ofHom (Algebra.linearMap ℂ (G → ℂ)), fun g => by
    ext : 1
    refine LinearMap.ext_ring ?_
    funext x
    rfl⟩
  mul := ⟨FGModuleCat.ofHom (LinearMap.mul' ℂ (G → ℂ)), fun g => by
    ext : 1
    refine TensorProduct.ext' fun (f f' : G → ℂ) => ?_
    funext x
    rfl⟩
  one_mul := by
    ext : 2
    refine TensorProduct.ext' fun (c : ℂ) (f : G → ℂ) => ?_
    funext x
    rfl
  mul_one := by
    ext : 2
    refine TensorProduct.ext' fun (f : G → ℂ) (c : ℂ) => ?_
    funext x
    exact mul_comm (f x) c
  mul_assoc := by
    ext : 2
    refine TensorProduct.ext_threefold fun (f f' f'' : G → ℂ) => ?_
    funext x
    exact mul_assoc (f x) (f' x) (f'' x)

variable (G) in
/-- The *right translations* `r_g f = f(- · g)` of `Fun(G)`: they commute with the left
translations, so each is an automorphism of `Fun(G)` in `FDRep ℂ G`, and `g ↦ r_g` is a
homomorphism `G →* Aut(Fun G)` (`r_{gh} = r_g ∘ r_h`): the action of `G` on `Fun(G)` by right
translations.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-con-de-equivariantization. -/
noncomputable def rightTranslation : G →* Aut (funRep G) where
  toFun g :=
    { hom := ⟨FGModuleCat.ofHom (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) g), fun h => by
        ext : 1
        refine LinearMap.ext fun (f : G → ℂ) => ?_
        funext x
        exact congrArg f (mul_assoc _ _ _).symm⟩
      inv := ⟨FGModuleCat.ofHom (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) g⁻¹), fun h => by
        ext : 1
        refine LinearMap.ext fun (f : G → ℂ) => ?_
        funext x
        exact congrArg f (mul_assoc _ _ _).symm⟩
      hom_inv_id := by
        ext : 2
        refine LinearMap.ext fun (f : G → ℂ) => ?_
        funext x
        exact congrArg f (inv_mul_cancel_right x g)
      inv_hom_id := by
        ext : 2
        refine LinearMap.ext fun (f : G → ℂ) => ?_
        funext x
        exact congrArg f (mul_inv_cancel_right x g) }
  map_one' := by
    ext : 3
    refine LinearMap.ext fun (f : G → ℂ) => ?_
    funext x
    exact congrArg f (mul_one x)
  map_mul' g h := by
    ext : 3
    refine LinearMap.ext fun (f : G → ℂ) => ?_
    funext x
    exact congrArg f (mul_assoc x g h).symm

/-- Each right translation `r_g` is an algebra automorphism of `Fun(G)`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-con-de-equivariantization. -/
instance isMonHom_rightTranslation (g : G) : IsMonHom (rightTranslation G g).hom where
  one_hom := by
    ext : 2
    refine LinearMap.ext_ring ?_
    funext x
    rfl
  mul_hom := by
    ext : 2
    refine TensorProduct.ext' fun (f f' : G → ℂ) => ?_
    funext x
    rfl

/-- A *function algebra with its translation action*: a `FunctionAlgebra` `(A, σ)` together with
an algebra isomorphism `e : A ≅ ι(Fun G)` (`ι(Fun G)` with the algebra structure carried by `ι`)
that carries each `σ_g` to the image of the right translation `r_g` (`rightTranslation`):
`σ_g = e ≫ ι(r_g) ≫ e⁻¹` (diagram order). So `A` is `Γ = Fun(G)` and `σ` is the action of `G`
on it by right translations; the `G`-grading of `C_G` is read off this `σ`. Two choices of `e`
differ by an algebra automorphism of `ι(Fun G)`; for abelian `G` every such `e` gives the same `σ`.
For non-abelian `G` the tie fixes `σ` only up to an inner automorphism of `G` (two choices of `e`
conjugate `σ`).
Not claimed: that every `FunctionAlgebra` carries such an `e`.
Not claimed: that `σ` is independent of `e` for non-abelian `G`; that the labels agree with DGNO
Prop. 4.55(i).
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-con-de-equivariantization. -/
structure TranslationFunctionAlgebra (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] extends
    FunctionAlgebra ι A where
  /-- The identification `e : A ≅ ι(Fun G)`. -/
  e : A ≅ ι.obj (funRep G)
  /-- `e` is an algebra isomorphism. -/
  isMonHom_e : letI : MonObj (ι.obj (funRep G)) := Functor.monObjObj (funRep G)
    IsMonHom e.hom
  /-- `σ_g` is the right translation `r_g`, through `e`. -/
  σ_eq (g : G) : (σ g).hom = e.hom ≫ ι.map (rightTranslation G g).hom ≫ e.inv

variable (G) in
/-- The *standard function algebra*: `Fun(G)` itself in `Rep(G) = FDRep ℂ G`, for `ι = 𝟭` and any
balanced structure on `FDRep ℂ G` with trivial twists, with `σ` the right translations and
`e = 𝟙`. Its multiplicities are Frobenius reciprocity `Hom(V, Fun G) ≅ V*`, `φ ↦ φ(-)(1)`, and
its separability idempotent is `f ↦ Σ_x f(x) δ_x ⊗ δ_x`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-con-de-equivariantization. -/
noncomputable def funRepTranslationFunctionAlgebra [BalancedCategory (FDRep ℂ G)]
    (htw : ∀ V : FDRep ℂ G, (BalancedCategory.twist V).hom = 𝟙 V) :
    TranslationFunctionAlgebra (𝟭 (FDRep ℂ G)) (funRep G) where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance, inferInstance⟩
  twist_eq V := htw V
  mem := (𝟭 _).obj_mem_essImage _
  mul_comm := by
    ext : 2
    refine TensorProduct.ext' fun (f f' : G → ℂ) => ?_
    exact mul_comm f' f
  finrank_simple V _ := by
    let Φ : (V ⟶ funRep G) ≃ₗ[ℂ] Module.Dual ℂ V :=
      { toFun := fun φ => LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1 ∘ₗ φ.hom.hom.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ℓ => ⟨FGModuleCat.ofHom (LinearMap.pi fun x => ℓ ∘ₗ V.ρ x⁻¹), fun h => by
          ext : 1
          refine LinearMap.ext fun v => ?_
          funext x
          change ℓ (V.ρ x⁻¹ (V.ρ h v)) = ℓ (V.ρ (h⁻¹ * x)⁻¹ v)
          rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]⟩
        left_inv := fun φ => by
          ext : 2
          refine LinearMap.ext fun v => ?_
          funext x
          have h := congr($(φ.comm x⁻¹).hom.hom v)
          change φ.hom.hom.hom (V.ρ x⁻¹ v) = fun t => φ.hom.hom.hom v (x⁻¹⁻¹ * t) at h
          change φ.hom.hom.hom (V.ρ x⁻¹ v) 1 = φ.hom.hom.hom v x
          rw [h, inv_inv]
          exact congrArg _ (mul_one x)
        right_inv := fun ℓ => by
          refine LinearMap.ext fun v => ?_
          change ℓ (V.ρ 1⁻¹ v) = ℓ v
          rw [inv_one, map_one, Module.End.one_apply] }
    change Module.finrank ℂ (V ⟶ funRep G) = _
    rw [Φ.finrank_eq, Subspace.dual_finrank_eq]
  separable := by
    classical
    have := Fintype.ofFinite G
    let δ : G → G → ℂ := fun x => Pi.single x 1
    have hδ : ∀ (a : G → ℂ) x, a * δ x = a x • δ x := fun a x => by
      funext t
      by_cases h : t = x
      · subst h; simp only [δ, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      · simp only [δ, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_eq_mul, mul_zero]
    have hδ' : ∀ (a : G → ℂ) x, δ x * a = a x • δ x := fun a x => by rw [mul_comm, hδ]
    let L : (G → ℂ) →ₗ[ℂ] TensorProduct ℂ (G → ℂ) (G → ℂ) :=
      ∑ x : G, (LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) x).smulRight (δ x ⊗ₜ δ x)
    have hL : ∀ f, L f = ∑ x : G, f x • (δ x ⊗ₜ[ℂ] δ x) := fun f => by
      simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    have hlr : ∀ (h x : G), TannakaDuality.FiniteGroup.leftRegular (k := ℂ) h (δ x) = δ (h * x) :=
      fun h x => by
        funext t
        simp only [δ, TannakaDuality.FiniteGroup.leftRegular_apply, Pi.single_apply,
          inv_mul_eq_iff_eq_mul]
    refine ⟨⟨FGModuleCat.ofHom L, fun h => ?_⟩, ?_, ?_, ?_⟩
    · ext : 1
      refine LinearMap.ext fun (f : G → ℂ) => ?_
      change L (TannakaDuality.FiniteGroup.leftRegular h f) =
        TensorProduct.map (TannakaDuality.FiniteGroup.leftRegular (k := ℂ) h)
          (TannakaDuality.FiniteGroup.leftRegular (k := ℂ) h) (L f)
      rw [hL, hL, map_sum]
      simp only [map_smul, TensorProduct.map_tmul, hlr]
      refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => ?_).symm
      simp only [Equiv.coe_mulLeft, TannakaDuality.FiniteGroup.leftRegular_apply,
        inv_mul_cancel_left]
    · ext : 2
      refine LinearMap.ext fun (f : G → ℂ) => ?_
      change LinearMap.mul' ℂ (G → ℂ) (L f) = f
      rw [hL, map_sum]
      simp only [map_smul, LinearMap.mul'_apply, hδ]
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, δ, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · ext : 2
      refine (TensorProduct.ext' fun (a b : G → ℂ) => ?_).symm
      change (MonObj.mul ▷ funRep G).hom.hom.hom
        ((α_ (funRep G) (funRep G) (funRep G)).inv.hom.hom.hom (a ⊗ₜ L b)) = L (a * b)
      rw [hL, hL, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [TensorProduct.tmul_smul, map_smul, map_smul]
      change b x • TensorProduct.tmul ℂ (a * δ x) (δ x) = _
      rw [hδ, ← TensorProduct.smul_tmul', smul_smul, Pi.mul_apply, mul_comm]
    · ext : 2
      refine (TensorProduct.ext' fun (a b : G → ℂ) => ?_).symm
      change (funRep G ◁ MonObj.mul).hom.hom.hom
        ((α_ (funRep G) (funRep G) (funRep G)).hom.hom.hom (L a ⊗ₜ b)) = L (a * b)
      rw [hL, hL, TensorProduct.sum_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      change a x • TensorProduct.tmul ℂ (δ x) (δ x * b) = _
      rw [hδ', TensorProduct.tmul_smul, smul_smul, Pi.mul_apply]
  σ := rightTranslation G
  isMonHom g := inferInstance
  injective g h hgh := by
    classical
    have key : (Pi.single g (1 : ℂ) : G → ℂ) (1 * g) = (Pi.single g (1 : ℂ) : G → ℂ) (1 * h) :=
      congr(($hgh).hom.hom.hom.hom (Pi.single g (1 : ℂ)) 1)
    rw [one_mul, one_mul, Pi.single_eq_same] at key
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at key
    exact one_ne_zero key
  e := Iso.refl _
  isMonHom_e :=
    letI : MonObj ((𝟭 (FDRep ℂ G)).obj (funRep G)) := Functor.monObjObj (funRep G)
    { one_hom := by
        ext : 2
        refine LinearMap.ext_ring ?_
        rfl
      mul_hom := by
        ext : 2
        refine TensorProduct.ext' fun (f f' : G → ℂ) => ?_
        rfl }
  σ_eq g := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Functor.id_map]
    exact (Category.comp_id ((rightTranslation G g).hom : funRep G ⟶ funRep G)).symm

end Translation

/-- The *`G`-de-equivariantization* `C_G`: the category of modules in `C` over the algebra `A`
of functions on `G` (`IsFunctionAlgebra`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-con-de-equivariantization. -/
abbrev Deequivariantization (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A]
    (_ : IsFunctionAlgebra ι A) : Type _ := Mod C A

/-- The *graded component* `(C_G)_g` of the de-equivariantization: the modules `M` whose
monodromy with `A` is the translation `σ_g`, `γ ∘ c_{M,A} ∘ c_{A,M} = γ ∘ (σ_g ▷ M)` (twisted
modules; RW fix no convention, `σ_g` rather than `σ_{g⁻¹}` is used here). `(C_G)_1` is the local
modules, the boson condensation.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-def-boson-condensation.
Catalogue: qt-con-de-equivariantization. -/
def Deequivariantization.component {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
    (F : FunctionAlgebra ι A) (g : G) : ObjectProperty (Mod C A) := fun M =>
  (β_ A M.X).hom ≫ (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) =
    (F.σ g).hom ▷ M.X ≫ ModObj.smul (M := A) (X := M.X)

/-- The *confined sector* `(C_G)_g` for `g ≠ 1`: a nontrivial graded component of `C_G`; its
objects are the *defects*.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
Catalogue: qt-def-boson-condensation. -/
def Deequivariantization.confinedSector {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
    (F : FunctionAlgebra ι A) (g : G) (_ : g ≠ 1) : ObjectProperty (Mod C A) :=
  component F g

section Tensor

variable {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]

/-- A left module `M` over the commutative function algebra `A` is an `A`-bimodule, with right
action `M ⊗ A → A ⊗ M → M` through the braiding.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-con-de-equivariantization. -/
def Deequivariantization.toBimod (h : IsFunctionAlgebra ι A) (M : Mod C A) :
    Bimod (Mon.mk A) (Mon.mk A) where
  X := M.X
  actLeft := ModObj.smul (M := A) (X := M.X)
  one_actLeft := ModObj.one_smul (M := A) M.X
  left_assoc := ModObj.mul_smul (M := A) M.X
  actRight := (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)
  actRight_one := by
    change M.X ◁ MonObj.one ≫ (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) = _
    rw [BraidedCategory.braiding_naturality_right_assoc]
    erw [ModObj.one_smul (M := A) M.X]
    exact braiding_leftUnitor M.X
  right_assoc := by
    change M.X ◁ MonObj.mul ≫ (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) =
      (α_ M.X A A).inv ≫ ((β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)) ▷ A ≫
        (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)
    have hm : (MonObj.mul : A ⊗ A ⟶ A) ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) =
        (α_ A A M.X).hom ≫ A ◁ ModObj.smul (M := A) (X := M.X) ≫
          ModObj.smul (M := A) (X := M.X) :=
      ModObj.mul_smul (M := A) M.X
    have hc : (β_ A A).hom ▷ M.X ≫ (MonObj.mul : A ⊗ A ⟶ A) ▷ M.X ≫
        ModObj.smul (M := A) (X := M.X) = MonObj.mul ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) := by
      rw [← comp_whiskerRight_assoc, h.mul_comm]
    rw [BraidedCategory.braiding_naturality_right_assoc, comp_whiskerRight, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc, braiding_tensor_left_hom,
      braiding_tensor_right_hom]
    simp only [Category.assoc]
    rw [← hm, hc]
  middle_assoc := by
    change ModObj.smul (M := A) (X := M.X) ▷ A ≫ (β_ M.X A).hom ≫
        ModObj.smul (M := A) (X := M.X) =
      (α_ A M.X A).hom ≫ A ◁ ((β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)) ≫
        ModObj.smul (M := A) (X := M.X)
    have hm : (MonObj.mul : A ⊗ A ⟶ A) ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) =
        (α_ A A M.X).hom ≫ A ◁ ModObj.smul (M := A) (X := M.X) ≫
          ModObj.smul (M := A) (X := M.X) :=
      ModObj.mul_smul (M := A) M.X
    have hc : (β_ A A).hom ▷ M.X ≫ (MonObj.mul : A ⊗ A ⟶ A) ▷ M.X ≫
        ModObj.smul (M := A) (X := M.X) = MonObj.mul ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) := by
      rw [← comp_whiskerRight_assoc, h.mul_comm]
    rw [BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_comp, Category.assoc]
    erw [braiding_tensor_left_hom]
    simp only [Category.assoc]
    rw [← hm, hc, hm, Iso.inv_hom_id_assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product `M ⊗_A N` of `C_G`: the coequalizer tensor product of the bimodules
`M`, `N` (Mathlib's `Bimod.tensorBimod`), with its left `A`-action.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered,
citing [99], [15].
Catalogue: qt-con-de-equivariantization. -/
noncomputable def Deequivariantization.tensorObj (h : IsFunctionAlgebra ι A) (M N : Mod C A) :
    Mod C A :=
  let P := (toBimod h M).tensorBimod (toBimod h N)
  { X := P.X
    mod := { smul := P.actLeft
             one_smul := P.one_actLeft
             mul_smul := P.left_assoc } }

end Tensor

/-- *Boson condensation* `C ↦ (C_G)_1`: the full subcategory of local modules of `C_G`, its
trivial graded component (`Deequivariantization.component F 1`); the other components
`(C_G)_g` are the confined sectors (`Deequivariantization.confinedSector`), whose objects are
the defects.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
Catalogue: qt-def-boson-condensation. -/
abbrev BosonCondensation (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A]
    (h : IsFunctionAlgebra ι A) : Type _ :=
  ObjectProperty.FullSubcategory fun M : Deequivariantization ι A h => M.IsLocal

end BraidedCategory

end CategoryTheory
