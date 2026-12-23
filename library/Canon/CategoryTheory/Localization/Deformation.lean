import Canon.CategoryTheory.DoubleCategory.Pseudo
import Canon.CategoryTheory.Localization.HomotopicalCategory.LeftDeformation
import Canon.CategoryTheory.Localization.HomotopicalCategory.RightDeformation
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Functor.TwoSquare

universe v v' u u'

open CategoryTheory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [HomotopicalCategory C]
variable {D : Type u'} [Category.{v'} D] [HomotopicalCategory D]

/-- A *right deformation for* a functor `G : C ⥤ D` between homotopical categories: a right
deformation `(R, r)` of `C` and a subcategory of fibrant objects `C_R` for it on which `G` is
homotopical. `G` is *right deformable* if it has one (`Functor.IsRightDeformable`).
Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 3.1 (dualized), 3.5; Riehl, Homotopical categories: from model categories to
(∞,1)-categories, arXiv:1904.00886; Shulman, Comparing composites of left and right derived
functors, arXiv:0706.2868, Remark 8.14.
Catalogue: ht-def-deformable-adjunction. -/
structure _root_.CategoryTheory.Functor.RightDeformation (G : C ⥤ D) where
  /-- The right deformation `(R, r)` of the source. -/
  deformation : HomotopicalAlgebra.RightDeformation C
  /-- The subcategory of fibrant objects `C_R`. -/
  fibrantObjects : ObjectProperty C
  isFibrantObjects : deformation.IsFibrantObjects fibrantObjects
  map_weakEquivalence {X Y : C} (f : X ⟶ Y) (hX : fibrantObjects X) (hY : fibrantObjects Y)
    (hf : weakEquivalences C f) : weakEquivalences D (G.map f)

/-- A functor between homotopical categories is *right deformable* if it admits a right
deformation in the sense of `Functor.RightDeformation`.
Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 3.1 (dualized), 3.5; Riehl, Homotopical categories: from model categories to
(∞,1)-categories, arXiv:1904.00886; Shulman, Comparing composites of left and right derived
functors, arXiv:0706.2868, Remark 8.14.
Catalogue: ht-def-deformable-adjunction. -/
def _root_.CategoryTheory.Functor.IsRightDeformable (G : C ⥤ D) : Prop :=
  Nonempty G.RightDeformation

/-- An adjunction `F ⊣ G` between homotopical categories is *deformable* if the left adjoint `F`
is left deformable and the right adjoint `G` is right deformable.
Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 3.1 (dualized), 3.5; Riehl, Homotopical categories: from model categories to
(∞,1)-categories, arXiv:1904.00886; Shulman, Comparing composites of left and right derived
functors, arXiv:0706.2868, Remark 8.14.
Catalogue: ht-def-deformable-adjunction. -/
def _root_.CategoryTheory.Adjunction.IsDeformable {F : C ⥤ D} {G : D ⥤ C} (_ : F ⊣ G) : Prop :=
  F.IsLeftDeformable ∧ G.IsRightDeformable

/-- An object of the 2-category `LDef`: a homotopical category `M` with a specified left
deformation `(Q, q)` and a specified subcategory of cofibrant objects `M_Q` for it.
Original citation: Riehl, Categorical Homotopy Theory, p. 19.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-con-the-2-category-ldef-of-homotopical-categories-with-specified. -/
structure LDef where
  /-- The underlying category. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [homotopical : HomotopicalCategory carrier]
  /-- The specified left deformation. -/
  deformation : LeftDeformation carrier
  /-- The specified subcategory of cofibrant objects. -/
  cofibrantObjects : ObjectProperty carrier
  isCofibrantObjects : deformation.IsCofibrantObjects cofibrantObjects

attribute [instance] LDef.category LDef.homotopical

/-- A 1-cell `M ⟶ N` of `LDef`: a functor that restricts to a homotopical functor `M_Q ⥤ N_Q`,
i.e. it preserves cofibrant objects and sends weak equivalences between cofibrant objects to weak
equivalences (a left deformable functor preserving cofibrant objects).
Original citation: Riehl, Categorical Homotopy Theory, p. 19.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-con-the-2-category-ldef-of-homotopical-categories-with-specified. -/
structure LDef.Hom (M N : LDef.{v, u}) where
  /-- The underlying functor. -/
  functor : M.carrier ⥤ N.carrier
  map_cofibrant {X : M.carrier} (hX : M.cofibrantObjects X) : N.cofibrantObjects (functor.obj X)
  map_weakEquivalence {X Y : M.carrier} (f : X ⟶ Y) (hX : M.cofibrantObjects X)
    (hY : M.cofibrantObjects Y) (hf : weakEquivalences _ f) : weakEquivalences _ (functor.map f)

/-- The 2-category `LDef`: 1-cells are `LDef.Hom`, 2-cells `F ⟶ G` are arbitrary natural
transformations `F.functor ⟶ G.functor`; whiskering, associators and unitors are those of functors.
Original citation: Riehl, Categorical Homotopy Theory, p. 19.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-con-the-2-category-ldef-of-homotopical-categories-with-specified. -/
instance LDef.bicategory : Bicategory LDef.{v, u} where
  Hom M N := InducedCategory (M.carrier ⥤ N.carrier) (LDef.Hom.functor (M := M) (N := N))
  id _ := ⟨𝟭 _, fun hX => hX, fun _ _ _ hf => hf⟩
  comp F G := ⟨F.functor ⋙ G.functor, fun hX => G.map_cofibrant (F.map_cofibrant hX),
    fun f hX hY hf => G.map_weakEquivalence _ (F.map_cofibrant hX) (F.map_cofibrant hY)
      (F.map_weakEquivalence f hX hY hf)⟩
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ η := InducedCategory.homMk (Functor.whiskerLeft (LDef.Hom.functor F) η.hom)
  whiskerRight η H := InducedCategory.homMk (Functor.whiskerRight η.hom (LDef.Hom.functor H))
  associator F G H := InducedCategory.isoMk
    (Functor.associator (LDef.Hom.functor F) (LDef.Hom.functor G) (LDef.Hom.functor H))
  leftUnitor F := InducedCategory.isoMk (Functor.leftUnitor (LDef.Hom.functor F))
  rightUnitor F := InducedCategory.isoMk (Functor.rightUnitor (LDef.Hom.functor F))
  whiskerLeft_id := by intros; ext; simp only [Functor.comp_obj, InducedCategory.id_hom,
    Functor.whiskerLeft_id', InducedCategory.homMk_hom, NatTrans.id_app]
  whiskerLeft_comp := by intros; ext; simp only [Functor.comp_obj, InducedCategory.comp_hom,
    Functor.whiskerLeft_comp, InducedCategory.homMk_hom, NatTrans.comp_app, Functor.whiskerLeft_app]
  id_whiskerLeft := by intros; ext; simp only [Functor.comp_obj, Functor.id_obj,
    InducedCategory.homMk_hom, Functor.whiskerLeft_app, InducedCategory.isoMk_hom,
    InducedCategory.isoMk_inv, InducedCategory.comp_hom, NatTrans.comp_app,
    Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app, Category.comp_id, Category.id_comp]
  comp_whiskerLeft := by intros; ext; simp only [Functor.comp_obj, InducedCategory.homMk_hom,
    Functor.whiskerLeft_app, InducedCategory.isoMk_hom, Functor.whiskerLeft_twice,
    InducedCategory.isoMk_inv, InducedCategory.comp_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]
  id_whiskerRight := by intros; ext; simp only [Functor.comp_obj, InducedCategory.id_hom,
    Functor.whiskerRight_id', InducedCategory.homMk_hom, NatTrans.id_app]
  comp_whiskerRight := by intros; ext; simp only [Functor.comp_obj, InducedCategory.comp_hom,
    Functor.whiskerRight_comp, InducedCategory.homMk_hom, NatTrans.comp_app,
    Functor.whiskerRight_app]
  whiskerRight_id := by intros; ext; simp only [Functor.comp_obj, Functor.id_obj,
    InducedCategory.homMk_hom, Functor.whiskerRight_app, Functor.id_map, InducedCategory.isoMk_hom,
    InducedCategory.isoMk_inv, InducedCategory.comp_hom, NatTrans.comp_app,
    Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id, Category.id_comp]
  whiskerRight_comp := by intros; ext; simp only [Functor.comp_obj, InducedCategory.homMk_hom,
    Functor.whiskerRight_app, Functor.comp_map, InducedCategory.isoMk_inv,
    Functor.whiskerRight_twice, InducedCategory.isoMk_hom, InducedCategory.comp_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  whisker_assoc := by intros; ext; simp only [Functor.comp_obj, InducedCategory.homMk_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, InducedCategory.isoMk_hom,
    InducedCategory.isoMk_inv, InducedCategory.comp_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.comp_id, Category.id_comp]
  whisker_exchange := by intros; ext; simp only [Functor.comp_obj, InducedCategory.comp_hom,
    InducedCategory.homMk_hom, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatTrans.naturality]
  pentagon := by intros; ext; simp only [Functor.comp_obj, InducedCategory.isoMk_hom,
    InducedCategory.homMk_hom, InducedCategory.comp_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, CategoryTheory.Functor.map_id,
    Functor.whiskerLeft_app, Category.comp_id]
  triangle := by intros; ext; simp only [Functor.comp_obj, Functor.id_obj,
    InducedCategory.isoMk_hom, InducedCategory.homMk_hom, InducedCategory.comp_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Category.comp_id, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, CategoryTheory.Functor.map_id]

/-- An object of the double category `Der`, a *deformable category*: an object of `LDef` (left
deformation `(Q, q)`, cofibrant objects `M_Q`) with a right deformation `(R, r)` and fibrant
objects `M_R`, such that `R` preserves `M_Q` or `Q` preserves `M_R`.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
structure Der where
  /-- The homotopical category with its left deformation and cofibrant objects. -/
  toLDef : LDef.{v, u}
  /-- The specified right deformation. -/
  rightDeformation : RightDeformation toLDef.carrier
  /-- The specified subcategory of fibrant objects. -/
  fibrantObjects : ObjectProperty toLDef.carrier
  isFibrantObjects : rightDeformation.IsFibrantObjects fibrantObjects
  compatible : (∀ X, toLDef.cofibrantObjects X →
      toLDef.cofibrantObjects (rightDeformation.functor.obj X)) ∨
    ∀ X, fibrantObjects X → fibrantObjects (toLDef.deformation.functor.obj X)

/-- A horizontal 1-cell of `Der`: a functor restricting to a homotopical functor `M_R ⥤ N_R`
(a right deformable functor preserving fibrant objects).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
structure Der.HorizontalHom (M N : Der.{v, u}) where
  /-- The underlying functor. -/
  functor : M.toLDef.carrier ⥤ N.toLDef.carrier
  map_fibrant {X : M.toLDef.carrier} (hX : M.fibrantObjects X) : N.fibrantObjects (functor.obj X)
  map_weakEquivalence {X Y : M.toLDef.carrier} (f : X ⟶ Y) (hX : M.fibrantObjects X)
    (hY : M.fibrantObjects Y) (hf : weakEquivalences _ f) : weakEquivalences _ (functor.map f)

/-- Horizontal identity of `Der` (the identity functor).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def Der.HorizontalHom.id (M : Der.{v, u}) : M.HorizontalHom M :=
  ⟨𝟭 _, fun hX => hX, fun _ _ _ hf => hf⟩

/-- Horizontal composition of `Der` (composition of functors, `F ⋙ G`).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def Der.HorizontalHom.comp {M N P : Der.{v, u}} (F : M.HorizontalHom N) (G : N.HorizontalHom P) :
    M.HorizontalHom P :=
  ⟨F.functor ⋙ G.functor, fun hX => G.map_fibrant (F.map_fibrant hX),
    fun f hX hY hf => G.map_weakEquivalence _ (F.map_fibrant hX) (F.map_fibrant hY)
      (F.map_weakEquivalence f hX hY hf)⟩

/-- A vertical 1-cell of `Der`: a 1-cell of `LDef` (a left deformable functor preserving
cofibrant objects); identities and composition are those of the bicategory `LDef`.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
abbrev Der.VerticalHom (M N : Der.{v, u}) : Type _ := LDef.Hom M.toLDef N.toLDef

/-- A square of `Der` with top `F`, left `U`, right `V` and bottom `G`: an arbitrary natural
transformation `F ⋙ V ⟶ U ⋙ G` (Riehl's `α : VF ⇒ GU`), i.e. a Mathlib `TwoSquare`.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definition 8.9; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
abbrev Der.Square {A B C' D' : Der.{v, u}} (F : A.HorizontalHom B) (U : A.VerticalHom C')
    (V : B.VerticalHom D') (G : C'.HorizontalHom D') : Type _ :=
  TwoSquare F.functor U.functor V.functor G.functor

/-- The vertical category of `Der`: morphisms are the vertical 1-cells `Der.VerticalHom`, with the
identities and composition of `LDef` (the identity functor and `⋙`, so the laws hold strictly).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
instance Der.category : Category.{max u v} Der.{v, u} where
  Hom M N := M.VerticalHom N
  id M := 𝟙 M.toLDef
  comp U V := CategoryStruct.comp (obj := LDef.{v, u}) U V
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The functor underlying a vertical identity of `Der` is the identity functor.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
lemma Der.id_functor (A : Der.{v, u}) : LDef.Hom.functor (𝟙 A) = 𝟭 _ := rfl

/-- The functor underlying a composite of vertical 1-cells of `Der` is the composite functor.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
lemma Der.comp_functor {A B C' : Der.{v, u}} (U : A ⟶ B) (V : B ⟶ C') :
    LDef.Hom.functor (U ≫ V) = U.functor ⋙ V.functor := rfl

/-- A square of `Der` with top `M` and bottom `N`, carrying its vertical sides: a left side `U`, a
right side `V` and a `Der.Square` (a `TwoSquare` `M ⋙ V ⟶ U ⋙ N`) with these four sides.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
structure Der.FramedSquare {A B C' D' : Der.{v, u}} (M : A.HorizontalHom B)
    (N : C'.HorizontalHom D') where
  /-- The left vertical side. -/
  left : A ⟶ C'
  /-- The right vertical side. -/
  right : B ⟶ D'
  /-- The 2-cell `M ⋙ right ⟶ left ⋙ N`. -/
  cell : Der.Square M left right N

namespace Der.FramedSquare

/-- The vertical identity square on a horizontal 1-cell `M` (`TwoSquare.vId`).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def vId {A B : Der.{v, u}} (M : A.HorizontalHom B) : FramedSquare M M :=
  ⟨𝟙 A, 𝟙 B, TwoSquare.vId M.functor⟩

/-- Vertical composition of squares of `Der`: `φ` above `ψ` (`TwoSquare.vComp`).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def vComp {A B C' D' E F : Der.{v, u}} {M : A.HorizontalHom B} {N : C'.HorizontalHom D'}
    {P : E.HorizontalHom F} (φ : FramedSquare M N) (ψ : FramedSquare N P) : FramedSquare M P :=
  ⟨φ.left ≫ ψ.left, φ.right ≫ ψ.right, φ.cell.vComp ψ.cell⟩

/-- The horizontal identity square on a vertical 1-cell `U` (`TwoSquare.hId`).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def hId {A B : Der.{v, u}} (U : A ⟶ B) :
    FramedSquare (Der.HorizontalHom.id A) (Der.HorizontalHom.id B) :=
  ⟨U, U, TwoSquare.hId U.functor⟩

/-- Horizontal composition of squares of `Der`: `ψ` followed by `φ` along the shared vertical side
`φ.left = ψ.right` (`TwoSquare.hComp`).
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def hComp {A B C' A' B' C'' : Der.{v, u}} {M : B.HorizontalHom C'} {M' : B'.HorizontalHom C''}
    {N : A.HorizontalHom B} {N' : A'.HorizontalHom B'} (φ : FramedSquare M M')
    (ψ : FramedSquare N N') (h : φ.left = ψ.right) : FramedSquare (N.comp M) (N'.comp M') :=
  ⟨ψ.left, φ.right, ψ.cell.hComp (h ▸ φ.cell)⟩

end Der.FramedSquare

open Der.FramedSquare in
/-- The double category `Der` as a pseudo double category: vertical category `Der.category`,
horizontal 1-cells `Der.HorizontalHom` (composed by `⋙`), squares `Der.FramedSquare`, composed
by `TwoSquare.hComp`/`vComp`; since functor composition is strict, the associator and unitors are
identity squares.
Original citation: Riehl, Categorical Homotopy Theory, p. 21.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definitions 8.1, 8.6, 8.9; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 16.7.
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
def Der.pseudoDoubleCategory : PseudoDoubleCategory.{max u v} Der.{v, u} where
  Hor M N := M.HorizontalHom N
  Sq M N := Der.FramedSquare M N
  left φ := φ.left
  right φ := φ.right
  vid M := vId M
  vcomp φ ψ := φ.vComp ψ
  left_vid _ := rfl
  right_vid _ := rfl
  left_vcomp _ _ := rfl
  right_vcomp _ _ := rfl
  vid_vcomp := by
    rintro _ _ _ _ _ _ ⟨l, r, c⟩
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [vId, id_functor, Functor.comp_obj, Functor.id_obj, TwoSquare.vComp_app,
      TwoSquare.vId_app, CategoryTheory.Functor.map_id, Category.id_comp]
  vcomp_vid := by
    rintro _ _ _ _ _ _ ⟨l, r, c⟩
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [vId, id_functor, Functor.comp_obj, Functor.id_obj, TwoSquare.vComp_app,
      Functor.id_map, TwoSquare.vId_app, Category.comp_id]
  vcomp_assoc := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨l₁, r₁, c₁⟩ ⟨l₂, r₂, c₂⟩ ⟨l₃, r₃, c₃⟩
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [vComp, comp_functor, Functor.comp_obj, TwoSquare.vComp_app, Functor.map_comp,
      Category.assoc, Functor.comp_map]
  hId A := Der.HorizontalHom.id A
  hIdSq U := hId U
  left_hIdSq _ := rfl
  right_hIdSq _ := rfl
  hIdSq_id _ := by
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1
  hIdSq_comp := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [comp_functor, Functor.comp_obj, Functor.id_obj, TwoSquare.hId_app, HorizontalHom.id,
      hId, TwoSquare.vComp_app, CategoryTheory.Functor.map_id, Category.comp_id]
  hComp M N := N.comp M
  hCompSq φ ψ h := hComp φ ψ h
  left_hCompSq _ _ _ := rfl
  right_hCompSq _ _ _ := rfl
  hCompSq_vid := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [vId, id_functor, Functor.comp_obj, Functor.id_obj, TwoSquare.hComp_app,
      TwoSquare.vId_app, CategoryTheory.Functor.map_id, Category.comp_id, HorizontalHom.comp]
  hCompSq_vcomp := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨l₁, r₁, c₁⟩ ⟨l₂, r₂, c₂⟩ ⟨l₃, r₃, c₃⟩ ⟨l₄, r₄, c₄⟩ h h'
    cases h; cases h'
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1
    exact TwoSquare.hCompVCompHComp _ _ _ _
  hAssoc _ _ _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  hAssocInv _ _ _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  left_hAssoc _ _ _ := rfl
  right_hAssoc _ _ _ := rfl
  left_hAssocInv _ _ _ := rfl
  right_hAssocInv _ _ _ := rfl
  hAssoc_hAssocInv := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hAssocInv_hAssoc := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hAssoc_naturality := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨l₁, r₁, c₁⟩ ⟨l₂, r₂, c₂⟩ ⟨l₃, r₃, c₃⟩ h h'
    cases h; cases h'
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.comp, hComp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.hComp_app, Functor.comp_map, Category.assoc, Functor.id_map,
      TwoSquare.vId_app, Category.comp_id, CategoryTheory.Functor.map_id, Functor.map_comp,
      Category.id_comp]
  hLeftUnitor _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  hLeftUnitorInv _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  left_hLeftUnitor _ := rfl
  right_hLeftUnitor _ := rfl
  left_hLeftUnitorInv _ := rfl
  right_hLeftUnitorInv _ := rfl
  hLeftUnitor_hLeftUnitorInv := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hLeftUnitorInv_hLeftUnitor := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hLeftUnitor_naturality := by
    rintro _ _ _ _ _ _ ⟨l, r, c⟩
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, hId, hComp, id_functor, Functor.comp_obj,
      Functor.id_obj, TwoSquare.vComp_app, TwoSquare.hComp_app, TwoSquare.hId_app, Functor.id_map,
      Category.id_comp, TwoSquare.vId_app, Category.comp_id, CategoryTheory.Functor.map_id]
  hRightUnitor _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  hRightUnitorInv _ := ⟨𝟙 _, 𝟙 _, TwoSquare.vId _⟩
  left_hRightUnitor _ := rfl
  right_hRightUnitor _ := rfl
  left_hRightUnitorInv _ := rfl
  right_hRightUnitorInv _ := rfl
  hRightUnitor_hRightUnitorInv := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hRightUnitorInv_hRightUnitor := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, id_functor, Functor.comp_obj, Functor.id_obj,
      TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, Category.comp_id]
  hRightUnitor_naturality := by
    rintro _ _ _ _ _ _ ⟨l, r, c⟩
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, hId, hComp, id_functor, Functor.comp_obj,
      Functor.id_obj, TwoSquare.vComp_app, TwoSquare.hComp_app, TwoSquare.hId_app,
      CategoryTheory.Functor.map_id, Category.comp_id, Functor.id_map, TwoSquare.vId_app,
      Category.id_comp]
  pentagon := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.comp, vId, hComp, id_functor, vComp, comp_functor, Functor.comp_obj,
      Functor.id_obj, TwoSquare.vComp_app, TwoSquare.hComp_app, TwoSquare.vId_app,
      CategoryTheory.Functor.map_id, Category.comp_id, Functor.comp_map, Functor.id_map]
  triangle := by
    intros
    show FramedSquare.mk _ _ _ = FramedSquare.mk _ _ _
    congr 1; ext
    simp only [HorizontalHom.id, HorizontalHom.comp, id_functor, vId, hComp, Functor.comp_obj,
      Functor.id_obj, TwoSquare.vComp_app, TwoSquare.vId_app, Functor.id_map, TwoSquare.hComp_app,
      CategoryTheory.Functor.map_id, Category.comp_id]

end HomotopicalAlgebra
