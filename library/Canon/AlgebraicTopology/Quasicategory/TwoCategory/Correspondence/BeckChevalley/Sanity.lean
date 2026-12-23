import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.BeckChevalley
import Canon.AlgebraicGeometry.IndCoh.Correspondence.Proper
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe v v' u u' w

open CategoryTheory Limits Opposite Bicategory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.BeckChevalleySanity

/-- All maps as the vertical and horizontal classes (GR's case), in a category with pullbacks. -/
def allClasses (C : Type u) [Category.{v} C] [HasPullbacks C] : CorrespondenceClasses C where
  vert := ⊤
  horiz := ⊤

/-- The graph `X ← X → Y` of a map `f`. -/
def graphSpan {C : Type u} [Category.{v} C] {W W' : MorphismProperty C} [W.ContainsIdentities]
    {X Y : C} (f : X ⟶ Y) (hf : W' f) : Span W W' X Y :=
  ⟨X, 𝟙 X, f, W.id_mem X, hf⟩

/-- The graph of `f` as a 1-morphism of `Corr(C)_{2-Cat}`. -/
def twoGraph {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y) :
    (⟨X⟩ : TwoCorr (allClasses C)) ⟶ ⟨Y⟩ :=
  graphSpan (W := (allClasses C).horiz) f trivial

/-- The map `∅ → pt` of types. -/
def emptyToPoint : PEmpty.{1} ⟶ PUnit.{1} := TypeCat.ofHom PEmpty.elim

/-- For a discrete category the 2-morphisms of `Corr(C)_{2-Cat}` between two
correspondences are unique (the source's reduction to `Corr(C)` with only identity
2-morphisms). Catches 2-morphisms carrying data beyond a map of apexes.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem twoCorr_hom₂_subsingleton_of_discrete {α : Type u}
    (K : CorrespondenceClasses (Discrete α)) {X Y : TwoCorr K} (s t : X ⟶ Y) :
    Subsingleton (s ⟶ t) :=
  ⟨fun _ _ => Span.hom_ext (Subsingleton.elim _ _)⟩

/-- Non-instance: in `Corr(Type)_{2-Cat}` not every 2-morphism is invertible (the map from the
empty correspondence to the identity of a point). Catches `Corr(C)_{2-Cat}` collapsed to the
(2,1)-category `Corr(C)`, 2-morphisms only the isomorphisms of spans.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem not_forall_isIso_hom₂ :
    ¬ ∀ (s t : (⟨PUnit.{1}⟩ : TwoCorr (allClasses Type)) ⟶ ⟨PUnit⟩) (η : s ⟶ t), IsIso η := by
  intro H
  let s : (⟨PUnit.{1}⟩ : TwoCorr (allClasses Type)) ⟶ ⟨PUnit⟩ :=
    ⟨PEmpty, TypeCat.ofHom PEmpty.elim, TypeCat.ofHom PEmpty.elim, trivial, trivial⟩
  let η : s ⟶ 𝟙 _ := Span.Hom.mk (TypeCat.ofHom PEmpty.elim)
    (by ext x) (by ext x)
  have := H s (𝟙 _) η
  exact PEmpty.elim ((inv η).hom PUnit.unit)

/-- Characterisation: a 2-morphism between the graphs of `f` and `g` (a map of apexes over the
source and under the target) exists iff `f = g`. Catches 2-morphisms required to commute only
over the source, or not at all. Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem nonempty_hom₂_twoGraph_iff {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y : C}
    (f g : X ⟶ Y) : Nonempty (twoGraph f ⟶ twoGraph g) ↔ f = g := by
  refine ⟨fun ⟨η⟩ => ?_, fun h => h ▸ ⟨𝟙 _⟩⟩
  have hl : η.hom = 𝟙 X := (Category.comp_id η.hom).symm.trans η.hom_l
  have hr : η.hom ≫ g = f := η.hom_r
  rw [hl] at hr
  exact hr.symm.trans (Category.id_comp g)

/-- Agreement: composition of 1-morphisms is by fibre product, so the composite of the graphs of
`f` and `g` is 2-isomorphic to the graph of `f ≫ g`. Catches the opposite composition order.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem twoGraph_comp {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : Nonempty (twoGraph f ≫ twoGraph g ≅ twoGraph (f ≫ g)) :=
  ⟨Corr.compIsoOfIsPullback (s := twoGraph f) (t := twoGraph g) (twoGraph (f ≫ g))
    IsPullback.of_id_fst (Category.id_comp _) rfl⟩

/-- The two-element type `Bool` as an object of `Corr(Type)_{2-Cat}`, GR's case (all maps
vertical and horizontal); 1-morphisms out of it are spans of types `Bool ← A → Y`. -/
def twoCorrBool : TwoCorr (allClasses Type) := ⟨Bool⟩

/-- At `twoCorrBool` the 2-morphism from the empty span to the identity span of `Bool` is not
invertible: the object carries the non-invertible 2-cells of `Corr(Type)_{2-Cat}`. -/
theorem twoCorrBool_exists_not_isIso :
    ∃ (s : twoCorrBool ⟶ twoCorrBool) (η : s ⟶ 𝟙 twoCorrBool), ¬ IsIso η := by
  let s : twoCorrBool ⟶ twoCorrBool :=
    ⟨PEmpty, TypeCat.ofHom PEmpty.elim, TypeCat.ofHom PEmpty.elim, trivial, trivial⟩
  let η : s ⟶ 𝟙 _ := Span.Hom.mk (TypeCat.ofHom PEmpty.elim)
    (by ext x; exact x.elim) (by ext x; exact x.elim)
  refine ⟨s, η, fun _ => ?_⟩
  exact PEmpty.elim ((inv η).hom true)

section Agreement

variable {C : Type u} [Category.{v} C] (K : CorrespondenceClasses C)

/-- A 1-morphism of `TwoCorr K` as the 1-morphism of `CorrAdm K ⊤` with the same span.
Catalogue: ht-def-2-category-of-correspondences-2. -/
def toAdm₁ {X Y : TwoCorr K} (s : X ⟶ Y) : (⟨X.obj⟩ : CorrAdm K ⊤) ⟶ ⟨Y.obj⟩ := ⟨s⟩

/-- A 2-morphism of `TwoCorr K` as the 2-morphism `⟨η, trivial⟩` of `CorrAdm K ⊤`.
Catalogue: ht-def-2-category-of-correspondences-2. -/
def toAdm₂ {X Y : TwoCorr K} {s t : X ⟶ Y} (η : s ⟶ t) : toAdm₁ K s ⟶ toAdm₁ K t :=
  ⟨η, trivial⟩

/-- Agreement: GR's classes `CorrespondenceClasses.all` (this module) are
`CorrespondenceClasses.top` of `IndCoh.Correspondence.Proper`. Catches a vertical or horizontal
class other than all maps. Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem correspondenceClasses_all_eq_top (C : Type u) [Category.{v} C] [HasPullbacks C] :
    CorrespondenceClasses.all C = CorrespondenceClasses.top C :=
  rfl

variable {K}

/-- Agreement: the 1-morphisms of `TwoCorr K` and of `CorrAdm K ⊤` are the same spans, with the
same identities and composites (`Span.id`, `Span.comp`). Catches a composition other than that of
`Corr K`. Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem toAdm₁_bijective_id_comp {X Y Z : TwoCorr K} (s : X ⟶ Y) (t : Y ⟶ Z) :
    Function.Bijective (toAdm₁ K (X := X) (Y := Y)) ∧ toAdm₁ K (𝟙 X) = 𝟙 _ ∧
      toAdm₁ K (s ≫ t) = toAdm₁ K s ≫ toAdm₁ K t :=
  ⟨⟨fun _ _ h => by injection h, fun s => ⟨s.obj, rfl⟩⟩, rfl, rfl⟩

/-- Agreement: `η ↦ ⟨η, trivial⟩` is a bijection from the 2-morphisms of `TwoCorr K` to those of
`CorrAdm K ⊤`, compatible with identities and vertical composition. Catches 2-morphisms other than
all maps of spans. Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem toAdm₂_bijective_id_comp {X Y : TwoCorr K} {s t u : X ⟶ Y} (η : s ⟶ t) (θ : t ⟶ u) :
    Function.Bijective (toAdm₂ K (s := s) (t := t)) ∧ toAdm₂ K (𝟙 s) = 𝟙 _ ∧
      toAdm₂ K (η ≫ θ) = toAdm₂ K η ≫ toAdm₂ K θ :=
  ⟨⟨fun _ _ h => congrArg (·.hom) h, fun η => ⟨η.hom, rfl⟩⟩, rfl, rfl⟩

/-- Agreement: left whiskering of `TwoCorr K` (by `pullback.lift`) is that of `CorrAdm K ⊤` (by
`pullback.map`). Catches a whiskering other than the induced map of fibre products.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem toAdm₂_whiskerLeft {X Y Z : TwoCorr K} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    toAdm₂ K (f ◁ η) = toAdm₁ K f ◁ toAdm₂ K η := by
  apply WideSubcategory.hom_ext
  apply Span.hom_ext
  apply pullback.hom_ext
  all_goals
    simp only [toAdm₁, toAdm₂, CorrAdm.whiskerLeft_def, CorrAdm.whiskerLeft₂, pullback.map,
      Category.comp_id]
    rfl

/-- Agreement: right whiskering of `TwoCorr K` (by `pullback.lift`) is that of `CorrAdm K ⊤` (by
`pullback.map`). Catches a whiskering other than the induced map of fibre products.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem toAdm₂_whiskerRight {X Y Z : TwoCorr K} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    toAdm₂ K (η ▷ h) = toAdm₂ K η ▷ toAdm₁ K h := by
  apply WideSubcategory.hom_ext
  apply Span.hom_ext
  apply pullback.hom_ext
  all_goals
    simp only [toAdm₁, toAdm₂, CorrAdm.whiskerRight_def, CorrAdm.whiskerRight₂, pullback.map,
      Category.comp_id]
    rfl

/-- Agreement: `toAdm₂` sends the associator and unitors of `TwoCorr K` to those of
`CorrAdm K ⊤`; both are built from `Corr.assocIso`, `Corr.idCompIso` and `Corr.compIdIso`.
This check would detect a different choice of coherence isomorphisms.
Catalogue: ht-def-2-category-of-correspondences-2. -/
theorem toAdm₂_associator_unitors {W X Y Z : TwoCorr K} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    toAdm₂ K (α_ f g h).hom = (α_ (toAdm₁ K f) (toAdm₁ K g) (toAdm₁ K h)).hom ∧
      toAdm₂ K (Bicategory.leftUnitor f).hom = (Bicategory.leftUnitor (toAdm₁ K f)).hom ∧
      toAdm₂ K (Bicategory.rightUnitor f).hom = (Bicategory.rightUnitor (toAdm₁ K f)).hom :=
  ⟨rfl, rfl, rfl⟩

end Agreement

section Tensor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Degenerate case: the tensor of identity correspondences is the identity correspondence of the
product. Catches a tensor not built from the products of the legs.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem tensor_id (X X' : C) :
    ((Span.id X : Span (⊤ : MorphismProperty C) ⊤ X X).tensor (Span.id X')).l = 𝟙 (X ⊗ X') ∧
      ((Span.id X : Span (⊤ : MorphismProperty C) ⊤ X X).tensor (Span.id X')).r =
        𝟙 (X ⊗ X') :=
  ⟨id_tensorHom_id X X', id_tensorHom_id X X'⟩

/-- Characterisation: the right leg of `s ⊗ t` followed by the first projection is the first
projection followed by the right leg of `s`. Catches the factors swapped in the tensor.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem tensor_r_fst {X Y X' Y' : C} (s : Span (⊤ : MorphismProperty C) ⊤ X Y)
    (t : Span (⊤ : MorphismProperty C) ⊤ X' Y') :
    (s.tensor t).r ≫ fst Y Y' = fst s.apex t.apex ≫ s.r :=
  tensorHom_fst s.r t.r

/-- Characterisation: the symmetry is the graph of an isomorphism, both legs invertible. Catches
the product correspondence `X ⊗ Y ← (X ⊗ Y) ⊗ (Y ⊗ X) → Y ⊗ X` in place of the graph of the swap.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem braiding_legs_isIso (X Y : C) :
    IsIso (Span.braiding X Y).l ∧ IsIso (Span.braiding X Y).r := by
  refine ⟨show IsIso (𝟙 (X ⊗ Y)) from inferInstance, ?_⟩
  show IsIso (lift (snd X Y) (fst X Y))
  exact ⟨⟨lift (snd Y X) (fst Y X), by ext <;> simp, by ext <;> simp⟩⟩

/-- Characterisation: the symmetry is involutive, `σ_{Y,X} ∘ σ_{X,Y} = id` on right legs.
Catches a non-symmetric braiding.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem braiding_r_comp_braiding_r (X Y : C) :
    (Span.braiding X Y).r ≫ (Span.braiding Y X).r = 𝟙 (X ⊗ Y) := by
  show lift (snd X Y) (fst X Y) ≫ lift (snd Y X) (fst Y X) = 𝟙 (X ⊗ Y)
  ext <;> simp

end Tensor

section Monoidal

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [CartesianMonoidalCategory C]

/-- Test (unit): the unit object of `HoCorr` is the terminal object `𝟙_ C` of `C`.
Catches a unit other than the point.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_tensorUnit : (𝟙_ (HoCorr (CorrespondenceClasses.all C))).obj = 𝟙_ C :=
  rfl

/-- The tensor product of objects of `HoCorr` is the product `X × Y` of `C`, in this
order. Catches the factors swapped. Catalogue:
ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_tensorObj (X Y : HoCorr (CorrespondenceClasses.all C)) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- Agreement: the tensor product of the classes of two correspondences is the class of their
product `Span.tensor`. Catches a tensor of morphisms not induced by the product of spans.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_tensorHom_mk {X Y X' Y' : HoCorr (CorrespondenceClasses.all C)}
    (s : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert X.obj Y.obj)
    (t : Span (CorrespondenceClasses.all C).horiz (CorrespondenceClasses.all C).vert
      X'.obj Y'.obj) :
    MonoidalCategoryStruct.tensorHom (X₁ := X) (Y₁ := Y) (X₂ := X') (Y₂ := Y')
      (_root_.Quotient.mk _ s) (_root_.Quotient.mk _ t) = _root_.Quotient.mk _ (s.tensor t) :=
  rfl

/-- Agreement: the braiding of `HoCorr` is the class of `Span.braiding`, the graph of the swap.
Catches a braiding not built from the swap of factors.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_braiding_hom (X Y : HoCorr (CorrespondenceClasses.all C)) :
    (β_ X Y).hom = (⟦Span.braiding X.obj Y.obj⟧ : X ⊗ Y ⟶ Y ⊗ X) :=
  rfl

/-- Characterisation (symmetry): `β_{Y,X} ∘ β_{X,Y} = 𝟙` in `HoCorr`, computed on spans: the
composite of the two graphs of the swap is isomorphic to the identity correspondence. Catches a
braiding that is not involutive, e.g. the product correspondence in place of the graph.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_braiding_comp_braiding (X Y : HoCorr (CorrespondenceClasses.all C)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  _root_.Quotient.sound (Nonempty.intro (Corr.compIsoOfIsPullback
    (K := CorrespondenceClasses.all C)
    (s := Span.braiding X.obj Y.obj) (t := Span.braiding Y.obj X.obj) (Span.id _)
    (IsPullback.of_id_fst (f := lift (snd X.obj Y.obj) (fst X.obj Y.obj))) (Category.id_comp _)
    (braiding_r_comp_braiding_r X.obj Y.obj)))

/-- Agreement (the graph functor `C → HoCorr` is monoidal on morphisms): the tensor of the
classes of the graphs `X ← X → Y` of `f` and `X' ← X' → Y'` of `g` is the class of the graph of
`f ⊗ g`. Computed independently on spans, it tests the tensor of `HoCorr` against the product of
`C`. Catches the tensor factors reversed or a tensor of morphisms not built from the product.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_tensorHom_graph {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ((⟦graphSpan (W := (CorrespondenceClasses.all C).horiz) f trivial⟧ :
        HoCorr.mk X ⟶ HoCorr.mk Y) ⊗ₘ
      (⟦graphSpan (W := (CorrespondenceClasses.all C).horiz) g trivial⟧ :
        HoCorr.mk X' ⟶ HoCorr.mk Y') : HoCorr.mk (X ⊗ X') ⟶ HoCorr.mk (Y ⊗ Y')) =
      ⟦graphSpan (W := (CorrespondenceClasses.all C).horiz) (f ⊗ₘ g) trivial⟧ :=
  _root_.Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
    ((Category.id_comp _).trans (id_tensorHom_id _ _).symm) (Category.id_comp _)))

/-- Non-instance: the unit `𝟙_` of `HoCorr` of all correspondences of types is not terminal.
Out of `Bool`, the correspondences `Bool ← ∅ → pt` and `Bool ← Bool → pt` are not isomorphic.
So the tensor induced by the Cartesian product of `C` is not the Cartesian product of `HoCorr`.
Catches reading the tensor of correspondences as the categorical product of `Corr(C)`.
Catalogue: ht-con-symmetric-monoidal-structure-on-the-category-of-corresponden. -/
theorem hoCorr_tensorUnit_not_terminal :
    ¬ ∀ X : HoCorr (CorrespondenceClasses.all (Type u)),
      Subsingleton (X ⟶ 𝟙_ (HoCorr (CorrespondenceClasses.all (Type u)))) := by
  intro h
  let s₀ : Span (CorrespondenceClasses.all (Type u)).horiz
      (CorrespondenceClasses.all (Type u)).vert (ULift.{u} Bool) (𝟙_ (Type u)) :=
    ⟨PEmpty, TypeCat.ofHom PEmpty.elim, TypeCat.ofHom PEmpty.elim, trivial, trivial⟩
  let s₁ : Span (CorrespondenceClasses.all (Type u)).horiz
      (CorrespondenceClasses.all (Type u)).vert (ULift.{u} Bool) (𝟙_ (Type u)) :=
    ⟨ULift.{u} Bool, 𝟙 _, toUnit _, trivial, trivial⟩
  obtain ⟨e⟩ := _root_.Quotient.exact ((h ⟨ULift.{u} Bool⟩).elim
    (⟦s₀⟧ : HoCorr.mk _ ⟶ HoCorr.mk _) ⟦s₁⟧)
  exact (e.inv.hom ⟨true⟩).elim

end Monoidal

/-- Beck–Chevalley for direct and inverse image of subsets along a pullback square of types. -/
theorem image_preimage_of_isPullback {X₀₁ X₀₀ X₁₁ X₁₀ : Type} {α₀ : X₀₁ ⟶ X₀₀}
    {β₁ : X₀₁ ⟶ X₁₁} {β₀ : X₀₀ ⟶ X₁₀} {α₁ : X₁₁ ⟶ X₁₀} (h : IsPullback α₀ β₁ β₀ α₁)
    (U : Set X₀₀) : β₁ '' (α₀ ⁻¹' U) = α₁ ⁻¹' (β₀ '' U) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨α₀ p, hp, by simpa using congrArg (fun k => k p) h.w⟩
  · rintro ⟨x, hx, hxy⟩
    have w : TypeCat.ofHom (fun _ : PUnit.{1} => x) ≫ β₀ =
        TypeCat.ofHom (fun _ : PUnit.{1} => y) ≫ α₁ := by
      ext; simpa using hxy
    refine ⟨h.lift _ _ w PUnit.unit, ?_, ?_⟩
    · have := congrArg (fun k => k PUnit.unit) (h.lift_fst _ _ w)
      simp only [types_comp_apply] at this
      change α₀ _ ∈ U
      rw [this]; exact hx
    · have := congrArg (fun k => k PUnit.unit) (h.lift_snd _ _ w)
      simp only [types_comp_apply] at this
      exact this

/-- Direct image `Φ` and inverse image `Φ^!` of subsets, a bivariant functor on types. -/
def imagePreimage : BivariantFunctor Type Type where
  obj X := Set X
  map f := TypeCat.ofHom fun U => f '' U
  map_id X := by ext U x; simp
  map_comp f g := by ext U x; simp
  shriek f := TypeCat.ofHom fun U => f ⁻¹' U
  shriek_id X := by ext U x; simp
  shriek_comp f g := by ext U x; simp
  baseChange h := by ext U x; exact Set.ext_iff.mp (image_preimage_of_isPullback h U) x

/-- For direct and inverse image of subsets, `Φ^! : Cᵒᵖ → S` is the inverse image.
Catches `shriekFunctor` built from the covariant part.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
theorem imagePreimage_shriekFunctor {X Y : Type} (f : X ⟶ Y) (U : Set Y) :
    imagePreimage.shriekFunctor.map f.op U = f ⁻¹' U :=
  rfl

/-- Non-instance: base change is demanded only for Cartesian squares. The square `∅ → pt`,
`∅ → pt` over `pt = pt` commutes but is not Cartesian, and for image/preimage pull-push along
`∅ → pt` is not the identity. Catches base change required for every commutative square.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
theorem exists_shriek_map_ne_id :
    ∃ Φ : BivariantFunctor Type Type,
      Φ.shriek emptyToPoint ≫ Φ.map emptyToPoint ≠ 𝟙 (Φ.obj PUnit) := by
  refine ⟨{ imagePreimage with
    baseChange := fun h => by
      ext U; exact image_preimage_of_isPullback h U }, fun h => ?_⟩
  have h1 := congrArg (fun k => k (Set.univ : Set PUnit)) h
  change emptyToPoint '' (emptyToPoint ⁻¹' Set.univ) = Set.univ at h1
  have h2 : PUnit.unit ∈ emptyToPoint '' (emptyToPoint ⁻¹' Set.univ) := by rw [h1]; trivial
  obtain ⟨p, -, -⟩ := h2
  exact p.elim

/-- Non-instance: `Φ` and `Φ^!` are not assumed inverse: for `Bool → pt`, inverse image after
direct image is not the identity. Catches `Φ^!` forced to be an inverse of `Φ`.
Catalogue: ht-def-bivariant-functor-with-base-change-isomorphisms. -/
theorem imagePreimage_map_shriek_ne_id :
    imagePreimage.map (TypeCat.ofHom fun _ => PUnit.unit : Bool ⟶ PUnit.{1}) ≫
      imagePreimage.shriek (TypeCat.ofHom fun _ => PUnit.unit : Bool ⟶ PUnit.{1}) ≠
        𝟙 (imagePreimage.obj Bool) := by
  intro h
  have h1 := congrArg (fun k => k ({true} : Set Bool)) h
  change (fun _ : Bool => PUnit.unit) ⁻¹' ((fun _ : Bool => PUnit.unit) '' {true}) =
    ({true} : Set Bool) at h1
  have h2 : false ∈ (fun _ : Bool => PUnit.unit) ⁻¹' ((fun _ : Bool => PUnit.unit) '' {true}) :=
    ⟨true, rfl, rfl⟩
  rw [h1] at h2
  simp at h2

section Corr

variable {C : Type u} [Category.{v} C] {S : Type u'} [Category.{v'} S]

/-- Agreement: `Φ^corr` on the graph `X ← X → Y` of a vertical map is `Φ(f)`.
Catches `Φ^corr` not restricting to `Φ` along `C_vert → Corr(C)`.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem corr_map_graph (Φ : BivariantFunctor C S) (K : CorrespondenceClasses C) {X Y : C}
    (f : X ⟶ Y) (hf : K.vert f) :
    (Φ.corr K).map (X := ⟨X⟩) (Y := ⟨Y⟩)
      (_root_.Quotient.mk _ (graphSpan (W := K.horiz) f hf)) = Φ.map f := by
  change Φ.shriek (𝟙 X) ≫ Φ.map f = _
  rw [Φ.shriek_id, Category.id_comp]

/-- Agreement: `Φ^corr` on the reversed graph `Y ← X → X` of a horizontal map is `Φ^!(f)`.
Catches extra factors `Φ(f) ∘ Φ^!(f)` in `Φ^corr`, or the legs used the wrong way round.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem corr_map_transpose (Φ : BivariantFunctor C S) (K : CorrespondenceClasses C) {X Y : C}
    (f : X ⟶ Y) (hf : K.horiz f) :
    (Φ.corr K).map (X := ⟨Y⟩) (Y := ⟨X⟩)
      (_root_.Quotient.mk _ (⟨X, f, 𝟙 X, hf, K.vert.id_mem X⟩ : Span K.horiz K.vert Y X)) =
        Φ.shriek f := by
  change Φ.shriek f ≫ Φ.map (𝟙 X) = _
  rw [Φ.map_id, Category.comp_id]

/-- For image/preimage, `Φ^corr` of `X ← A → Y` is pull-push of subsets `r(l⁻¹ U)`.
Catches any `Φ^corr` other than `Φ(α) ∘ Φ^!(β)`.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem imagePreimage_corr {X Y : Type}
    (s : Span (allClasses Type).horiz (allClasses Type).vert X Y) (U : Set X) :
    (imagePreimage.corr (allClasses Type)).map (X := ⟨X⟩) (Y := ⟨Y⟩) (_root_.Quotient.mk _ s) U =
      s.r '' (s.l ⁻¹' U) :=
  rfl

end Corr

section BC

variable {C : Type u} [Category.{v} C]
  {Φ : LocallyDiscrete (WideSubcategory (⊤ : MorphismProperty C)) ⥤ᵖ Cat.{w, w}}
  (hΦ : Φ.IsLeftBeckChevalley ⊤ le_rfl) (K : CorrespondenceClasses C)

/-- Agreement: `Φ^corr` of a Beck–Chevalley `Φ` restricts on graphs to `Φ`.
Catches `Φ^corr` built from something other than `Φ` on the covariant part.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem bc_corr_map_graph {X Y : C} (f : X ⟶ Y) (hf : K.vert f) :
    (hΦ.corr K).map (X := ⟨X⟩) (Y := ⟨Y⟩)
      (_root_.Quotient.mk _ (graphSpan (W := K.horiz) f hf)) =
      (Quotient.functor Cat.isoRel).map (Φ.map ((⊤ : MorphismProperty C).locHom f trivial)) :=
  corr_map_graph hΦ.toBivariantFunctor K f hf

/-- Agreement: on reversed graphs it is the passage to right adjoints. Catches `Φ^!` not given by
right adjoints.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem bc_corr_map_transpose {X Y : C} (f : X ⟶ Y) (hf : K.horiz f) :
    (hΦ.corr K).map (X := ⟨Y⟩) (Y := ⟨X⟩)
      (_root_.Quotient.mk _ (⟨X, f, 𝟙 X, hf, K.vert.id_mem X⟩ : Span K.horiz K.vert Y X)) =
        (Quotient.functor Cat.isoRel).map (hΦ.rightAdj f).right :=
  corr_map_transpose hΦ.toBivariantFunctor K f hf

end BC

/-- Characterisation: isomorphic functors have the same class in `Ho(1-Cat)`. Catches the
quotient by equality of functors.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem catHo_map_eq_of_iso {X Y : Cat.{w, w}} {F G : X ⟶ Y} (e : F ≅ G) :
    (Quotient.functor Cat.isoRel).map F = (Quotient.functor Cat.isoRel).map G :=
  Quotient.sound _ ⟨e⟩

/-- Non-instance: the two points `0`, `1` of the poset `Fin 2`, joined by a non-invertible
natural transformation, stay distinct in `Ho(1-Cat)`. Catches the quotient by existence of a
natural transformation (connected components of functor categories) instead of isomorphism.
Catalogue: ht-con-functor-corr-out-of-corr-c-from-a-bivariant-functor. -/
theorem catHo_points_ne :
    (Quotient.functor Cat.isoRel.{0, 0}).map
        ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toCatHom ≠
      (Quotient.functor Cat.isoRel.{0, 0}).map
        ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)).toCatHom := by
  rw [Ne, Quotient.functor_map_eq_iff]
  rintro ⟨e⟩
  have h : (1 : Fin 2) ⟶ 0 := (Cat.Hom.toNatIso e).inv.app ⟨PUnit.unit⟩
  exact absurd (leOfHom h) (by decide)

end CategoryTheory.BeckChevalleySanity
