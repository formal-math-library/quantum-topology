import Canon.AlgebraicTopology.ModelCategory.DoubleCategory
import Canon.AlgebraicTopology.ModelCategory.Quillen
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Widesubcategory

universe w v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Bicategory

namespace HomotopicalAlgebra

set_option linter.checkUnivs false in
/-- A model category, bundled: the 0-cells of `ModCat` and `ModCat_r`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
structure ModelCat where
  /-- The underlying type. -/
  carrier : Type u
  [str : Category.{v} carrier]
  [model : ModelCategory carrier]

attribute [instance] ModelCat.str ModelCat.model

/-- Which adjoint of a Quillen adjunction is a 1-cell: `left` for `ModCat`, `right` for `ModCat_r`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
inductive QuillenSide
  /-- Quillen left adjoints. -/
  | left
  /-- Quillen right adjoints. -/
  | right

/-- `F` is a Quillen left adjoint (a left adjoint preserving cofibrations and trivial
cofibrations), resp. a Quillen right adjoint (a right adjoint preserving fibrations and trivial
fibrations).
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
def QuillenSide.IsOneCell {M : Type u₁} [Category.{v₁} M] [ModelCategory M] {N : Type u₂}
    [Category.{v₂} N] [ModelCategory N] : QuillenSide → (M ⥤ N) → Prop
  | .left, F => F.IsLeftAdjoint ∧ F.IsLeftQuillen
  | .right, F => F.IsRightAdjoint ∧ F.IsRightQuillen

/-- A 1-cell of `ModelCat.Bicat s`: a functor which is a Quillen adjoint on side `s`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
structure ModelCat.QuillenHom (s : QuillenSide) (M N : ModelCat.{v, u}) where
  /-- The underlying functor. -/
  functor : M.carrier ⥤ N.carrier
  /-- The functor is a Quillen adjoint on side `s` (`QuillenSide.IsOneCell`). -/
  isOneCell : s.IsOneCell functor

set_option linter.checkUnivs false in
/-- The 2-category of model categories whose 1-cells are the Quillen adjoints on side `s`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
structure ModelCat.Bicat (_s : QuillenSide) where
  /-- The underlying model category. -/
  as : ModelCat.{v, u}

/-- Laws of `ModelCat.Bicat s`, checked on components of natural transformations. -/
local macro "modcat_tac" : tactic => `(tactic| (intros; ext; simp only [
  Functor.comp_obj, Functor.id_obj, Functor.id_map, Functor.comp_map, InducedCategory.id_hom,
  InducedCategory.comp_hom, InducedCategory.homMk_hom, InducedCategory.isoMk_hom,
  InducedCategory.isoMk_inv, NatTrans.id_app, NatTrans.comp_app, Functor.whiskerLeft_id',
  Functor.whiskerLeft_comp, Functor.whiskerLeft_app, Functor.whiskerLeft_twice,
  Functor.whiskerRight_id', Functor.whiskerRight_comp, Functor.whiskerRight_app,
  Functor.whiskerRight_twice, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
  Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app,
  Functor.associator_inv_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
  Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]))

/-- The bicategory structure of `ModelCat.Bicat s`: 2-cells `F ⟶ G` are all natural
transformations `F.functor ⟶ G.functor`; identities, composites, whiskerings, associators and
unitors are those of functors.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
instance ModelCat.bicategory (s : QuillenSide) : Bicategory (ModelCat.Bicat.{v, u} s) where
  Hom M N := InducedCategory (M.as.carrier ⥤ N.as.carrier)
    (ModelCat.QuillenHom.functor (s := s) (M := M.as) (N := N.as))
  id _ := ⟨𝟭 _, by
    cases s <;>
      exact ⟨⟨⟨𝟭 _, ⟨Adjunction.id⟩⟩⟩, ⟨inferInstance, fun _ _ _ h => h, fun _ _ _ h => h⟩⟩⟩
  comp F G := ⟨F.functor ⋙ G.functor, by
    obtain ⟨F, hF⟩ := F
    obtain ⟨G, hG⟩ := G
    cases s <;>
    · obtain ⟨hF₁, hF₂⟩ := hF
      obtain ⟨hG₁, hG₂⟩ := hG
      have := hF₂.1
      have := hG₂.1
      exact ⟨inferInstance, ⟨inferInstance, fun _ _ f h => hG₂.2 _ (hF₂.2 f h),
        fun _ _ f h => hG₂.3 _ (hF₂.3 f h)⟩⟩⟩
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ η :=
    InducedCategory.homMk (Functor.whiskerLeft (ModelCat.QuillenHom.functor F) η.hom)
  whiskerRight η H :=
    InducedCategory.homMk (Functor.whiskerRight η.hom (ModelCat.QuillenHom.functor H))
  associator F G H := InducedCategory.isoMk (Functor.associator
    (ModelCat.QuillenHom.functor F) (ModelCat.QuillenHom.functor G) (ModelCat.QuillenHom.functor H))
  leftUnitor F := InducedCategory.isoMk (Functor.leftUnitor (ModelCat.QuillenHom.functor F))
  rightUnitor F := InducedCategory.isoMk (Functor.rightUnitor (ModelCat.QuillenHom.functor F))
  whiskerLeft_id := (by modcat_tac); whiskerLeft_comp := (by modcat_tac)
  id_whiskerLeft := (by modcat_tac); comp_whiskerLeft := (by modcat_tac)
  id_whiskerRight := (by modcat_tac); comp_whiskerRight := (by modcat_tac)
  whiskerRight_id := (by modcat_tac); whiskerRight_comp := (by modcat_tac)
  whisker_assoc := by modcat_tac
  whisker_exchange := by
    intros; ext
    simp only [Functor.comp_obj, InducedCategory.comp_hom, InducedCategory.homMk_hom,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.naturality]
  pentagon := (by modcat_tac); triangle := (by modcat_tac)

set_option linter.checkUnivs false in
/-- `ModCat`: model categories, Quillen left adjoints, natural transformations.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
abbrev ModCat : Type _ := ModelCat.Bicat.{v, u} .left

set_option linter.checkUnivs false in
/-- `ModCat_r`: model categories, Quillen right adjoints, natural transformations.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
abbrev ModCatR : Type _ := ModelCat.Bicat.{v, u} .right

end HomotopicalAlgebra

namespace CategoryTheory

variable {M : Type u} [Category.{v} M]

/-- Commutativity of squares of `W.doubleCategory` with identity or composite sides. -/
local macro "dmw_simp" : tactic => `(tactic| simp only [WideSubcategory.id_def,
  WideSubcategory.comp_def, Category.comp_id, Category.id_comp, Category.assoc])

/-- Equations of squares of `W.doubleCategory`, checked on their two vertical sides. -/
local macro "dmw_tac" : tactic => `(tactic| (intros; first | rfl |
  (refine Subtype.ext (Prod.ext ?_ ?_) <;> apply WideSubcategory.hom_ext <;> dmw_simp)))

/-- The double category `D(M, W)` of a category `M` with a wide subcategory `W`: objects of `M`,
vertical arrows the morphisms of `W`, horizontal arrows the morphisms of `M` (`M ⊙ N = N ≫ M`),
squares with top `f`, bottom `g`, sides `v`, `w` in `W` the commutative squares `f ≫ w = v ≫ g`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §3,
before Theorem 3.2.
Catalogue: ht-con-double-category-d-m-w-of-a-category-with-a-subcategory-of-we. -/
def MorphismProperty.doubleCategory (W : MorphismProperty M) [W.IsMultiplicative] :
    PseudoDoubleCategory.{v} (WideSubcategory W) where
  Hor a b := a.obj ⟶ b.obj
  Sq {a b c d} f g := {p : (a ⟶ c) × (b ⟶ d) // f ≫ p.2.hom = p.1.hom ≫ g}
  left φ := φ.1.1
  right φ := φ.1.2
  vid _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  vcomp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, φ.1.2 ≫ ψ.1.2), by
    simp only [WideSubcategory.comp_def, Category.assoc]; rw [reassoc_of% φ.2, ψ.2]⟩
  hId a := 𝟙 a.obj
  hIdSq v := ⟨(v, v), by dmw_simp⟩
  hComp f g := g ≫ f
  hCompSq φ ψ h := ⟨(ψ.1.1, φ.1.2), by
    rw [Category.assoc, φ.2, show φ.1.1 = ψ.1.2 from h, reassoc_of% ψ.2]⟩
  hAssoc _ _ _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  hAssocInv _ _ _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  hLeftUnitor _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  hLeftUnitorInv _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  hRightUnitor _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  hRightUnitorInv _ := ⟨(𝟙 _, 𝟙 _), by dmw_simp⟩
  left_vid := (by dmw_tac); right_vid := (by dmw_tac)
  left_vcomp := (by dmw_tac); right_vcomp := (by dmw_tac)
  vid_vcomp := (by dmw_tac); vcomp_vid := (by dmw_tac)
  vcomp_assoc := (by dmw_tac); left_hIdSq := (by dmw_tac)
  right_hIdSq := (by dmw_tac); hIdSq_id := (by dmw_tac)
  hIdSq_comp := (by dmw_tac); left_hCompSq := (by dmw_tac)
  right_hCompSq := (by dmw_tac); hCompSq_vid := (by dmw_tac)
  hCompSq_vcomp := (by dmw_tac); left_hAssoc := (by dmw_tac)
  right_hAssoc := (by dmw_tac); left_hAssocInv := (by dmw_tac)
  right_hAssocInv := (by dmw_tac); hAssoc_hAssocInv := (by dmw_tac)
  hAssocInv_hAssoc := (by dmw_tac); hAssoc_naturality := (by dmw_tac)
  left_hLeftUnitor := (by dmw_tac); right_hLeftUnitor := (by dmw_tac)
  left_hLeftUnitorInv := (by dmw_tac); right_hLeftUnitorInv := (by dmw_tac)
  hLeftUnitor_hLeftUnitorInv := (by dmw_tac); hLeftUnitorInv_hLeftUnitor := (by dmw_tac)
  hLeftUnitor_naturality := (by dmw_tac); left_hRightUnitor := (by dmw_tac)
  right_hRightUnitor := (by dmw_tac); left_hRightUnitorInv := (by dmw_tac)
  right_hRightUnitorInv := (by dmw_tac); hRightUnitor_hRightUnitorInv := (by dmw_tac)
  hRightUnitorInv_hRightUnitor := (by dmw_tac); hRightUnitor_naturality := (by dmw_tac)
  pentagon := (by dmw_tac); triangle := (by dmw_tac)

/-- A square (quintet) of the double category of quintets `Q(C)` of a bicategory `C`, with top
`f : a ⟶ b` and bottom `g : c ⟶ d`: vertical sides `left : a ⟶ c`, `right : b ⟶ d` and a 2-cell
`f ≫ right ⟶ left ≫ g` (May–Ponto's `α : kf → gj`). In `Q(Cat)` it is a natural transformation.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; notation Q(C).
Catalogue: ht-con-double-category-of-quintets. -/
structure Bicategory.Quintet {C : Type u} [Bicategory.{w, v} C] {a b c d : C} (f : a ⟶ b)
    (g : c ⟶ d) where
  /-- The left vertical side `j`. -/
  left : a ⟶ c
  /-- The right vertical side `k`. -/
  right : b ⟶ d
  /-- The 2-cell `α : f ≫ k ⟶ j ≫ g`. -/
  cell : f ≫ right ⟶ left ≫ g

namespace Bicategory.Quintet

variable {C : Type u} [Bicategory.{w, v} C]

/-- The quintet with identity vertical sides of a 2-cell `η : f ⟶ g` (a globular square).
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286.
Catalogue: ht-con-double-category-of-quintets. -/
def ofTwoCell {a b : C} {f g : a ⟶ b} (η : f ⟶ g) : Quintet f g :=
  ⟨𝟙 a, 𝟙 b, (ρ_ f).hom ≫ η ≫ (λ_ g).inv⟩

/-- The horizontal unit quintet `U_v` of a vertical 1-cell `v`, between identity 1-cells.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286.
Catalogue: ht-con-double-category-of-quintets. -/
def hId {a b : C} (v : a ⟶ b) : Quintet (𝟙 a) (𝟙 b) :=
  ⟨v, v, (λ_ v).hom ≫ (ρ_ v).inv⟩

/-- Vertical pasting of quintets, `φ` above `ψ`: sides `j ≫ j'`, `k ≫ k'`, 2-cell `α ▷ k'` then
`j ◁ β` (up to associators).
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286.
Catalogue: ht-con-double-category-of-quintets. -/
def vComp {a b c d e e' : C} {f : a ⟶ b} {g : c ⟶ d} {h : e ⟶ e'} (φ : Quintet f g)
    (ψ : Quintet g h) : Quintet f h :=
  ⟨φ.left ≫ ψ.left, φ.right ≫ ψ.right, (α_ f φ.right ψ.right).inv ≫ φ.cell ▷ ψ.right ≫
    (α_ φ.left g ψ.right).hom ≫ φ.left ◁ ψ.cell ≫ (α_ φ.left ψ.left h).inv⟩

/-- Horizontal pasting of quintets, `ψ` then `φ` along the shared vertical side
`φ.left = ψ.right`: 2-cell `N ◁ φ.cell` then `ψ.cell ▷ M'` (up to associators).
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286.
Catalogue: ht-con-double-category-of-quintets. -/
def hComp {a b c a' b' c' : C} {M : b ⟶ c} {M' : b' ⟶ c'} {N : a ⟶ b} {N' : a' ⟶ b'}
    (φ : Quintet M M') (ψ : Quintet N N') (h : φ.left = ψ.right) : Quintet (N ≫ M) (N' ≫ M') :=
  ⟨ψ.left, φ.right, (α_ N M φ.right).hom ≫ N ◁ φ.cell ≫ (α_ N φ.left M').inv ≫
    (N ◁ eqToHom h) ▷ M' ≫ ψ.cell ▷ M' ≫ (α_ ψ.left N' M').hom⟩

end Bicategory.Quintet

open Bicategory.Quintet in
/-- Laws of `Q(Cat)`, checked on components of the 2-cells of two quintets. -/
local macro "qcat_tac" : tactic => `(tactic| (
  dsimp only [ofTwoCell, hId, vComp, hComp]; congr 1; (repeat erw [eqToHom_refl]); ext
  simp only [Cat.Hom₂.comp_app, Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id,
    Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
    Cat.associator_inv_toNatTrans, Cat.leftUnitor_hom_toNatTrans, Cat.leftUnitor_inv_toNatTrans,
    Cat.rightUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans, Cat.Hom.comp_toFunctor,
    Cat.Hom.id_toFunctor, NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.rightUnitor_inv_app, Functor.comp_obj, Functor.id_obj, Functor.comp_map,
    Functor.id_map, Functor.map_id, Functor.map_comp, eqToHom_refl, Bicategory.whiskerLeft_id,
    Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]))

open Bicategory.Quintet in
/-- The double category of quintets `Q(Cat)`: objects small categories, vertical and horizontal
arrows functors (vertical composition in `Cat.category`, horizontal `M ⊙ N = N ≫ M`), squares the
quintets `Bicategory.Quintet f g` (natural transformations `f ⋙ k ⟶ j ⋙ g`), pasted by
`Quintet.vComp` and `Quintet.hComp`; associator and unitors are the quintets `ofTwoCell` of the
associator and unitors of `Cat`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, Example
4.4; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286.
Catalogue: ht-con-double-category-of-quintets. -/
def Cat.quintetDoubleCategory : PseudoDoubleCategory.{max v u} Cat.{v, u} where
  Hor a b := a ⟶ b
  Sq f g := Quintet f g
  left φ := φ.left
  right φ := φ.right
  vid f := ofTwoCell (𝟙 f)
  vcomp φ ψ := vComp φ ψ
  left_vid _ := rfl
  right_vid _ := rfl
  left_vcomp _ _ := rfl
  right_vcomp _ _ := rfl
  vid_vcomp := by rintro _ _ _ _ _ _ ⟨⟩; qcat_tac
  vcomp_vid := by rintro _ _ _ _ _ _ ⟨⟩; qcat_tac
  vcomp_assoc := by rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩; qcat_tac
  hId a := 𝟙 a
  hIdSq v := hId v
  left_hIdSq _ := rfl
  right_hIdSq _ := rfl
  hIdSq_id _ := by qcat_tac
  hIdSq_comp _ _ := by qcat_tac
  hComp M N := N ≫ M
  hCompSq φ ψ h := hComp φ ψ h
  left_hCompSq _ _ _ := rfl
  right_hCompSq _ _ _ := rfl
  hCompSq_vid _ _ := by qcat_tac
  hCompSq_vcomp := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨l₁, r₁, c₁⟩ ⟨l₂, r₂, c₂⟩ ⟨l₃, r₃, c₃⟩ ⟨l₄, r₄, c₄⟩ ⟨⟩ ⟨⟩
    qcat_tac
    congr 1
    simpa only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map] using
      c₂.toNatTrans.naturality_assoc (c₃.toNatTrans.app _) _
  hAssoc M N P := ofTwoCell (α_ P N M).inv
  hAssocInv M N P := ofTwoCell (α_ P N M).hom
  left_hAssoc _ _ _ := rfl
  right_hAssoc _ _ _ := rfl
  left_hAssocInv _ _ _ := rfl
  right_hAssocInv _ _ _ := rfl
  hAssoc_hAssocInv _ _ _ := by qcat_tac
  hAssocInv_hAssoc _ _ _ := by qcat_tac
  hAssoc_naturality := by rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; qcat_tac
  hLeftUnitor M := ofTwoCell (ρ_ M).hom
  hLeftUnitorInv M := ofTwoCell (ρ_ M).inv
  left_hLeftUnitor _ := rfl
  right_hLeftUnitor _ := rfl
  left_hLeftUnitorInv _ := rfl
  right_hLeftUnitorInv _ := rfl
  hLeftUnitor_hLeftUnitorInv _ := by qcat_tac
  hLeftUnitorInv_hLeftUnitor _ := by qcat_tac
  hLeftUnitor_naturality := by rintro _ _ _ _ _ _ ⟨⟩; qcat_tac
  hRightUnitor M := ofTwoCell (λ_ M).hom
  hRightUnitorInv M := ofTwoCell (λ_ M).inv
  left_hRightUnitor _ := rfl
  right_hRightUnitor _ := rfl
  left_hRightUnitorInv _ := rfl
  right_hRightUnitorInv _ := rfl
  hRightUnitor_hRightUnitorInv _ := by qcat_tac
  hRightUnitorInv_hRightUnitor _ := by qcat_tac
  hRightUnitor_naturality := by rintro _ _ _ _ _ _ ⟨⟩; qcat_tac
  pentagon _ _ _ _ := by qcat_tac
  triangle _ _ := by qcat_tac

end CategoryTheory
