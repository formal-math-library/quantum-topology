import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Level
import Mathlib.Algebra.Category.MonCat.Basic

/-!
# Simplicial objects of action categories

A homomorphism `δ : M → Z` of commutative monoids has an action category (`ActionCat δ`): its
objects are the elements of `Z`, and its morphisms from `z` to `z'` are the elements `c` of `M` with
`z + δ c = z'`.  A map of simplicial monoids gives a simplicial object of such categories, and so a
simplicial object `actionSpace δ` of Segal categories.

* `isLimitActionCone`: the limit of `actionSpace δ` weighted by a simplicial set `W` is the Segal
  category of the action category of the families on `W`.
* `weightedLimFlipObjMap_actionSpace_iff`: maps of weights induce the restriction of families.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.DiscreteBisimplicial SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

section ActionCategory

variable {M Z M' Z' : Type} [AddCommMonoid M] [AddCommMonoid Z] [AddCommMonoid M']
  [AddCommMonoid Z']

/-- The category of the action of a monoid `M` on a monoid `Z` along a homomorphism `δ`. Its objects
are the elements of `Z`. -/
structure ActionCat (δ : M →+ Z) where
  /-- the element of `Z` -/
  val : Z

variable (δ : M →+ Z) (δ' : M' →+ Z')

/-- A morphism `z ⟶ z'` is an element `c` of `M` with `z + δ c = z'`. -/
instance : SmallCategory (ActionCat δ) where
  Hom x y := {c : M // x.val + δ c = y.val}
  id x := ⟨0, by rw [map_zero, add_zero]⟩
  comp f g := ⟨f.1 + g.1, by rw [map_add, ← add_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (zero_add _)
  comp_id f := Subtype.ext (add_zero _)
  assoc f g h := Subtype.ext (add_assoc _ _ _)

variable {δ δ'}

/-- The element of `M` of a morphism. -/
def ActionCat.elt {x y : ActionCat δ} (f : x ⟶ y) : M := f.1

/-- The morphism of an element of `M`. -/
def ActionCat.homMk {x y : ActionCat δ} (c : M) (h : x.val + δ c = y.val) : x ⟶ y := ⟨c, h⟩

@[simp]
theorem ActionCat.elt_homMk {x y : ActionCat δ} (c : M) (h : x.val + δ c = y.val) :
    elt (homMk c h) = c := rfl

@[ext]
theorem ActionCat.hom_ext {x y : ActionCat δ} {f g : x ⟶ y} (h : elt f = elt g) : f = g :=
  Subtype.ext h

@[simp]
theorem ActionCat.elt_id (x : ActionCat δ) : elt (𝟙 x) = 0 := rfl

@[simp]
theorem ActionCat.elt_comp {x y z : ActionCat δ} (f : x ⟶ y) (g : y ⟶ z) :
    elt (f ≫ g) = elt f + elt g := rfl

theorem ActionCat.elt_eqToHom {x y : ActionCat δ} (h : x = y) : elt (eqToHom h) = 0 := by
  subst h
  rfl

theorem ActionCat.elt_comp_eqToHom {x y z : ActionCat δ} (f : x ⟶ y) (h : y = z) :
    elt (f ≫ eqToHom h) = elt f := by
  rw [elt_comp, elt_eqToHom, add_zero]

universe v u in
/-- Functors to an action category are determined by their elements. -/
theorem ActionCat.functor_ext {J : Type u} [Category.{v} J] {F G : J ⥤ ActionCat δ}
    (h : ∀ j, (F.obj j).val = (G.obj j).val)
    (h' : ∀ {j k} (f : j ⟶ k), elt (F.map f) = elt (G.map f)) : F = G :=
  CategoryTheory.Functor.ext (fun j ↦ congrArg ActionCat.mk (h j))
    fun j k f ↦ ActionCat.hom_ext (by simp [elt_eqToHom, h'])

/-- The functor of action categories given by a commutative square of homomorphisms. -/
def ActionCat.map (f : M →+ M') (g : Z →+ Z') (h : ∀ c, g (δ c) = δ' (f c)) :
    ActionCat δ ⥤ ActionCat δ' where
  obj x := ⟨g x.val⟩
  map c := homMk (f (elt c)) (by
    change g _ + δ' (f _) = g _
    rw [← h, ← map_add]
    exact congrArg g c.2)
  map_id x := hom_ext (map_zero f)
  map_comp c c' := hom_ext (map_add f _ _)

end ActionCategory

section Families

variable (W : SSet.{0}) (C : SimplicialObject AddCommMonCat.{0})

/-- The monoid of the maps from a simplicial set to a simplicial monoid. -/
def families : AddSubmonoid (∀ j : SimplexCategoryᵒᵖ, W.obj j → C.obj j) where
  carrier := {f | ∀ ⦃j j'⦄ (θ : j ⟶ j') (x : W.obj j), f j' (W.map θ x) = (C.map θ).hom (f j x)}
  zero_mem' _ _ θ _ := (map_zero (C.map θ).hom).symm
  add_mem' hf hg _ _ θ x := (congrArg₂ (· + ·) (hf θ x) (hg θ x)).trans
    (map_add (C.map θ).hom _ _).symm

variable {W C} {C' : SimplicialObject AddCommMonCat.{0}} (δ : C ⟶ C')

/-- The value at a simplex. -/
def evalAt {j : SimplexCategoryᵒᵖ} (x : W.obj j) : families W C →+ C.obj j where
  toFun f := f.1 j x
  map_zero' := rfl
  map_add' _ _ := rfl

variable (W) in
/-- The map of families given by a map of simplicial monoids. -/
def mapFamilies : families W C →+ families W C' where
  toFun f := ⟨fun j x ↦ (δ.app j).hom (f.1 j x), fun j _ θ x ↦
    (congrArg (δ.app _).hom (f.2 θ x)).trans
      (congrArg (fun φ ↦ φ.hom (f.1 j x)) (δ.naturality θ))⟩
  map_zero' := Subtype.ext (funext fun j ↦ funext fun _ ↦ map_zero (δ.app j).hom)
  map_add' _ _ := Subtype.ext (funext fun j ↦ funext fun _ ↦ map_add (δ.app j).hom _ _)

variable {V : SSet.{0}}

variable (C) in
/-- The restriction of families along a map of simplicial sets. -/
def restrictFamilies (i : W ⟶ V) : families V C →+ families W C where
  toFun f := ⟨fun j x ↦ f.1 j (i.app j x), fun j j' θ x ↦
    (congrArg (f.1 j') (NatTrans.naturality_apply i θ x)).trans (f.2 θ (i.app j x))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end Families

section WeightedLimit

variable {C C' : SimplicialObject AddCommMonCat.{0}} (δ : C ⟶ C')

/-- The functor of action categories given by a simplicial operator. -/
def operator {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    ActionCat (δ.app j).hom ⥤ ActionCat (δ.app j').hom :=
  ActionCat.map (C.map θ).hom (C'.map θ).hom
    fun c ↦ (congrArg (fun φ ↦ φ.hom c) (δ.naturality θ)).symm

theorem operator_id (j : SimplexCategoryᵒᵖ) : operator δ (𝟙 j) = 𝟭 _ :=
  ActionCat.functor_ext (fun x ↦ congrArg (fun φ ↦ φ.hom x.val) (C'.map_id j))
    fun f ↦ congrArg (fun φ ↦ φ.hom (ActionCat.elt f)) (C.map_id j)

theorem operator_comp {j j' j'' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (θ' : j' ⟶ j'') :
    operator δ (θ ≫ θ') = operator δ θ ⋙ operator δ θ' :=
  ActionCat.functor_ext (fun x ↦ congrArg (fun φ ↦ φ.hom x.val) (C'.map_comp θ θ'))
    fun f ↦ congrArg (fun φ ↦ φ.hom (ActionCat.elt f)) (C.map_comp θ θ')

/-- The simplicial Segal category of the action categories of a map of simplicial monoids. -/
def actionSpace : SimplicialObject Precategory where
  obj j := levelwiseDiscrete.obj (nerve (ActionCat (δ.app j).hom))
  map θ := levelwiseDiscrete.map (nerveMap (operator δ θ))
  map_id j := congrArg (fun F ↦ levelwiseDiscrete.map (nerveMap F)) (operator_id δ j)
  map_comp θ θ' := congrArg (fun F ↦ levelwiseDiscrete.map (nerveMap F)) (operator_comp δ θ θ')

variable {W V : SSet.{0}}

/-- The evaluation of families at a simplex, as a functor of action categories. -/
def evalFunctor {j : SimplexCategoryᵒᵖ} (x : W.obj j) :
    ActionCat (mapFamilies W δ) ⥤ ActionCat (δ.app j).hom :=
  ActionCat.map (evalAt x) (evalAt x) fun _ ↦ rfl

theorem evalFunctor_comp_operator {j j' : SimplexCategoryᵒᵖ} (x : W.obj j) (θ : j ⟶ j') :
    evalFunctor δ x ⋙ operator δ θ = evalFunctor δ (W.map θ x) :=
  ActionCat.functor_ext (fun z ↦ (z.val.2 θ x).symm) fun f ↦ ((ActionCat.elt f).2 θ x).symm

/-- A compatible family of functors to the action categories at the simplices of `W`, as one functor
to the action category of families. -/
def familyFunctor {J : Type} [SmallCategory J]
    (F : ∀ ⦃j : SimplexCategoryᵒᵖ⦄ (_ : W.obj j), J ⥤ ActionCat (δ.app j).hom)
    (hF : ∀ ⦃j j'⦄ (x : W.obj j) (θ : j ⟶ j'), F x ⋙ operator δ θ = F (W.map θ x)) :
    J ⥤ ActionCat (mapFamilies W δ) where
  obj k := ⟨fun _ x ↦ ((F x).obj k).val, fun _ _ θ x ↦
    (congrArg (fun G ↦ (G.obj k).val) (hF x θ)).symm⟩
  map f := ActionCat.homMk ⟨fun _ x ↦ ActionCat.elt ((F x).map f), fun _ _ θ x ↦
    (congrArg (fun G ↦ ActionCat.elt (G.map f)) (hF x θ)).symm⟩
      (Subtype.ext (funext fun _ ↦ funext fun x ↦ ((F x).map f).2))
  map_id k := ActionCat.hom_ext (Subtype.ext (funext fun _ ↦ funext fun x ↦
    congrArg ActionCat.elt ((F x).map_id k)))
  map_comp f g := ActionCat.hom_ext (Subtype.ext (funext fun _ ↦ funext fun x ↦
    congrArg ActionCat.elt ((F x).map_comp f g)))

/-- Functors to the action category of families are determined by their values at the simplices. -/
theorem functor_ext_of_evalFunctor {J : Type} [SmallCategory J]
    {F G : J ⥤ ActionCat (mapFamilies W δ)}
    (h : ∀ ⦃j : SimplexCategoryᵒᵖ⦄ (x : W.obj j), F ⋙ evalFunctor δ x = G ⋙ evalFunctor δ x) :
    F = G :=
  ActionCat.functor_ext
    (fun k ↦ Subtype.ext (funext fun _ ↦ funext fun x ↦ congrArg (fun H ↦ (H.obj k).val) (h x)))
    fun f ↦ Subtype.ext (funext fun j ↦ funext fun x ↦
      congrArg (fun H : J ⥤ ActionCat (δ.app j).hom ↦ ActionCat.elt (H.map f)) (h x))

variable (W) in
/-- The weighted cone over the simplicial Segal category of action categories given by the action
category of families. -/
def actionCone : WeightedCone W (actionSpace δ) :=
  WeightedCone.mk (levelwiseDiscrete.obj (nerve (ActionCat (mapFamilies W δ))))
    (fun _ x ↦ levelwiseDiscrete.map (nerveMap (evalFunctor δ x)))
    (fun _ _ x θ ↦ congrArg (fun F ↦ levelwiseDiscrete.map (nerveMap F))
      (evalFunctor_comp_operator δ x θ))

variable (W) in
/-- The weighted limit of the simplicial Segal category of action categories is the Segal category
of the action category of families. -/
def isLimitActionCone : (actionCone δ W).IsLimit where
  lift s := ObjectProperty.homMk
    { app m :=
        { app l := TypeCat.ofHom fun t ↦ familyFunctor δ
            (fun _ x ↦ ((WeightedCone.π s x).hom.app m).app l t)
            (fun _ _ x θ ↦ congrArg (fun φ : s.pt ⟶ (actionSpace δ).obj _ ↦ (φ.hom.app m).app l t)
              (WeightedCone.w s x θ))
          naturality l l' g := by
            ext t
            refine functor_ext_of_evalFunctor δ fun j x ↦ ?_
            exact NatTrans.naturality_apply ((WeightedCone.π s x).hom.app m) g t }
      naturality m m' f := by
        refine SSet.hom_ext fun l ↦ ?_
        ext t
        refine functor_ext_of_evalFunctor δ fun j x ↦ ?_
        exact congrArg (fun φ ↦ φ.app l t) ((WeightedCone.π s x).hom.naturality f) }
  fac s x := rfl
  uniq s φ hφ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m ↦ SSet.hom_ext fun l ↦ by
    ext t
    refine functor_ext_of_evalFunctor δ fun j x ↦ ?_
    exact congrArg (fun ψ : s.pt ⟶ (actionSpace δ).obj _ ↦ (ψ.hom.app m).app l t) (hφ ⟨j, x⟩)))

/-- The restriction of families, as a functor of action categories. -/
def restrictFunctor (i : W ⟶ V) : ActionCat (mapFamilies V δ) ⥤ ActionCat (mapFamilies W δ) :=
  ActionCat.map (restrictFamilies C i) (restrictFamilies C' i) fun _ ↦ rfl

variable (W) in
/-- The weighted limit of the simplicial Segal category of action categories. -/
noncomputable def weightedLimActionIso [HasWeightedLimit W (actionSpace δ)] :
    W.weightedLimObjObj (actionSpace δ) ≅
      levelwiseDiscrete.obj (nerve (ActionCat (mapFamilies W δ))) :=
  IsLimit.conePointUniqueUpToIso (W.isLimitWeightedLimCone _) (isLimitActionCone δ W)

theorem weightedLimActionIso_hom_π [HasWeightedLimit W (actionSpace δ)] {j : SimplexCategoryᵒᵖ}
    (x : W.obj j) : (weightedLimActionIso δ W).hom ≫
      levelwiseDiscrete.map (nerveMap (evalFunctor δ x)) = W.weightedLimObjObjπ (actionSpace δ) x :=
  IsLimit.conePointUniqueUpToIso_hom_comp (W.isLimitWeightedLimCone _) (isLimitActionCone δ W)
    ⟨j, x⟩

variable (i : W ⟶ V) [HasWeightedLimit W (actionSpace δ)] [HasWeightedLimit V (actionSpace δ)]

/-- The map of weighted limits of the simplicial Segal category of action categories induced by a
map of weights is the restriction of families. -/
theorem weightedLimFlipObjMap_actionSpace :
    Functor.weightedLimFlipObjMap i (actionSpace δ) ≫ (weightedLimActionIso δ W).hom =
      (weightedLimActionIso δ V).hom ≫ levelwiseDiscrete.map (nerveMap (restrictFunctor δ i)) := by
  refine WeightedCone.IsLimit.hom_ext (isLimitActionCone δ W) fun {j} x ↦ ?_
  refine (Category.assoc _ _ (levelwiseDiscrete.map (nerveMap (evalFunctor δ x)))).trans ?_
  refine (congrArg (Functor.weightedLimFlipObjMap i (actionSpace δ) ≫ ·)
    (weightedLimActionIso_hom_π δ x)).trans ?_
  refine (Functor.weightedLimObjObjMap_π i (actionSpace δ) x).trans ?_
  refine (weightedLimActionIso_hom_π δ (i.app j x)).symm.trans ?_
  exact (Category.assoc (weightedLimActionIso δ V).hom
    (levelwiseDiscrete.map (nerveMap (restrictFunctor δ i)))
    (levelwiseDiscrete.map (nerveMap (evalFunctor δ x)))).symm

/-- A class of maps closed under isomorphisms contains the map of weighted limits of the simplicial
Segal category of action categories induced by `i` exactly when it contains the map given by the
restriction of families along `i`. -/
theorem weightedLimFlipObjMap_actionSpace_iff (T : MorphismProperty Precategory) [T.RespectsIso] :
    T (Functor.weightedLimFlipObjMap i (actionSpace δ)) ↔
      T (levelwiseDiscrete.map (nerveMap (restrictFunctor δ i))) := by
  rw [← T.cancel_right_of_respectsIso _ (weightedLimActionIso δ W).hom,
    weightedLimFlipObjMap_actionSpace, T.cancel_left_of_respectsIso]

end WeightedLimit

end ComplementaryLemmas.SegalPrecategory
