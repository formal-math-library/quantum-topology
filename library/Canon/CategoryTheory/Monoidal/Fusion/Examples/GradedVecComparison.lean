import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace GrFGModuleCat

open GradedObject.Monoidal

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]

open Classical in
/-- The unit of `Vec_G` vanishes off degree `1` (as a vector space).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem isZero_tensorUnit_apply (g : Additive G) (h : g ≠ 0) :
    IsZero ((𝟙_ (GrFGModuleCat k G)) g).obj :=
  (ModuleCat.isFG k).ι.map_isZero (isInitialTensorUnitApply g h).isZero

open Classical in
/-- The unit of `Vec_G` is `k` in degree `1`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6.
Catalogue: qt-con-category-of-g-graded-vector-spaces -/
def tensorUnitZeroIso : (𝟙_ (GrFGModuleCat k G)) 0 ≅ 𝟙_ (FGModuleCat k) :=
  tensorUnit₀

variable [DecidableEq G]

omit [Group G] [Finite G] [DecidableEq G] in
/-- Morphisms between finite-dimensional objects of `k-Vec_G` agree if they agree in every
degree. -/
theorem finiteDimensional_hom_ext
    {X Y : (MonoidGradedVect.finiteDimensional k G).FullSubcategory}
    {f g : X ⟶ Y} (h : ∀ i, f.hom i = g.hom i) : f = g :=
  ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ h)

omit [Finite G] in
/-- An isomorphism between finite-dimensional objects of `k-Vec_G` from isomorphisms in each
degree. -/
def finiteDimensionalIsoMk
    {X Y : (MonoidGradedVect.finiteDimensional k G).FullSubcategory}
    (e : ∀ i, X.obj i ≅ Y.obj i) : X ≅ Y :=
  ObjectProperty.isoMk _ (GradedObject.isoMk _ _ e)

variable (k G) in
/-- The comparison of the two definitions of finite-dimensional graded vector spaces: a `G`-graded
family `(V_g)` of finite-dimensional spaces (an object of `GrFGModuleCat k G`) is sent to the same
family of spaces, as a finite-dimensional object of `MonoidGradedVect k G` (the support is finite
because `G` is); a family of linear maps to itself.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
def toMonoidGradedVect :
    GrFGModuleCat k G ⥤ (MonoidGradedVect.finiteDimensional k G).FullSubcategory where
  obj V := ⟨fun g => (V g).obj, Set.toFinite _, fun g => (V g).property⟩
  map f := ObjectProperty.homMk fun g => (f g).hom

/-- The comparison `⊕_{ab = g} V_a ⊗ W_b ⟶ (V ⊗ W)_g` of the coproduct in `ModuleCat k` with the
coproduct in `FGModuleCat k` (an isomorphism: finite coproducts are preserved).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6, formula (2.17).
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
def toMonoidGradedVectμ (V W : GrFGModuleCat k G) (g : Additive G) :
    tensorObj (fun i => (V i).obj) (fun i => (W i).obj) g ⟶ ((V ⊗ W) g).obj :=
  sigmaComparison (ModuleCat.isFG k).ι
    ((((GradedObject.mapBifunctor (curriedTensor (FGModuleCat k)) (Additive G) (Additive G)).obj
      V).obj W).mapObjFun (fun p : Additive G × Additive G => p.1 + p.2) g)

omit [DecidableEq G] in
/-- The comparison is an isomorphism (`FGModuleCat k ⥤ ModuleCat k` preserves finite
coproducts). -/
instance toMonoidGradedVectμ_isIso (V W : GrFGModuleCat k G) (g : Additive G) :
    IsIso (toMonoidGradedVectμ V W g) := by
  have : PreservesFiniteColimits (ModuleCat.isFG k).ι :=
    inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat k) (ModuleCat k)))
  let : Fintype ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {g}) := Fintype.ofFinite _
  let : DecidableEq ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {g}) := Classical.decEq _
  have : PreservesColimitsOfShape
      (Discrete ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {g})) (ModuleCat.isFG k).ι :=
    PreservesFiniteColimits.preservesFiniteColimits _
  have : PreservesColimit (Discrete.functor
    ((((GradedObject.mapBifunctor (curriedTensor (FGModuleCat k)) (Additive G) (Additive G)).obj
      V).obj W).mapObjFun (fun p : Additive G × Additive G => p.1 + p.2) g)) (ModuleCat.isFG k).ι :=
    inferInstance
  exact inferInstanceAs (IsIso (sigmaComparison (ModuleCat.isFG k).ι
    ((((GradedObject.mapBifunctor (curriedTensor (FGModuleCat k)) (Additive G) (Additive G)).obj
      V).obj W).mapObjFun (fun p : Additive G × Additive G => p.1 + p.2) g)))

omit [DecidableEq G] in
/-- On the summand `V_a ⊗ W_b` the comparison is the inclusion of that summand. -/
theorem ι_toMonoidGradedVectμ (V W : GrFGModuleCat k G) (a b g : Additive G)
    (h : a + b = g) :
    ιTensorObj (fun i => (V i).obj) (fun i => (W i).obj) a b g h ≫
        toMonoidGradedVectμ V W g = (ιTensorObj V W a b g h).hom :=
  ι_comp_sigmaComparison (ModuleCat.isFG k).ι
    ((((GradedObject.mapBifunctor (curriedTensor (FGModuleCat k)) (Additive G) (Additive G)).obj
      V).obj W).mapObjFun (fun p : Additive G × Additive G => p.1 + p.2) g) ⟨(a, b), h⟩

/-- The unit comparison, degree by degree: `k` in degree `1` on both sides, zero elsewhere.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
def toMonoidGradedVectεApp (g : Additive G) :
    tensorUnit (C := ModuleCat k) (I := Additive G) g ≅ ((𝟙_ (GrFGModuleCat k G)) g).obj :=
  if h : g = 0 then eqToIso (by subst h; rfl) ≪≫ tensorUnit₀ ≪≫
    ((ModuleCat.isFG k).ι.mapIso (tensorUnitZeroIso (G := G))).symm ≪≫
      eqToIso (by subst h; rfl)
  else (isInitialTensorUnitApply g h).isZero.iso (isZero_tensorUnit_apply g h)

/-- The unit comparison in degree `1`. -/
theorem toMonoidGradedVectεApp_zero :
    (toMonoidGradedVectεApp (k := k) (G := G) 0).hom =
      tensorUnit₀.hom ≫
        (ModuleCat.isFG k).ι.map (tensorUnitZeroIso (G := G)).inv := by
  rw [toMonoidGradedVectεApp, dif_pos rfl]
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv]

/-- The comparison functor is faithful. -/
instance toMonoidGradedVect_faithful : (toMonoidGradedVect k G).Faithful where
  map_injective {_ _ _ _} h := GradedObject.hom_ext _ _ fun i =>
    ObjectProperty.hom_ext _ (congrArg (fun φ => φ.hom i) h)

/-- The comparison functor is full. -/
instance toMonoidGradedVect_full : (toMonoidGradedVect k G).Full where
  map_surjective {_ _} f := ⟨fun i => ObjectProperty.homMk (f.hom i), rfl⟩

/-- The comparison functor is essentially surjective: a finite-dimensional object of `k-Vec_G` is
finite-dimensional in each degree. -/
instance toMonoidGradedVect_essSurj : (toMonoidGradedVect k G).EssSurj where
  mem_essImage Y := ⟨fun i => ⟨Y.obj i, Y.property.2 i⟩, ⟨Iso.refl _⟩⟩

omit [DecidableEq G] in
/-- Naturality of `μ` in the left variable, in each degree. -/
theorem toMonoidGradedVectμ_natural_left {X Y : GrFGModuleCat k G} (f : X ⟶ Y)
    (X' : GrFGModuleCat k G) (g : Additive G) :
    GradedObject.Monoidal.tensorHom (X₁ := fun i => (X i).obj)
        (X₂ := fun i => (Y i).obj) (fun i => (f i).hom) (𝟙 (fun i => (X' i).obj)) g ≫
        toMonoidGradedVectμ Y X' g =
      toMonoidGradedVectμ X X' g ≫ (GradedObject.Monoidal.tensorHom f (𝟙 X') g).hom := by
  refine tensorObj_ext _ _ fun a b h => ?_
  rw [ι_tensorHom_assoc, ι_toMonoidGradedVectμ, reassoc_of% ι_toMonoidGradedVectμ,
    ← ObjectProperty.FullSubcategory.comp_hom, ι_tensorHom]
  rfl

omit [DecidableEq G] in
/-- Naturality of `μ` in the right variable, in each degree. -/
theorem toMonoidGradedVectμ_natural_right {X Y : GrFGModuleCat k G}
    (X' : GrFGModuleCat k G) (f : X ⟶ Y) (g : Additive G) :
    GradedObject.Monoidal.tensorHom (Y₁ := fun i => (X i).obj)
        (Y₂ := fun i => (Y i).obj) (𝟙 (fun i => (X' i).obj)) (fun i => (f i).hom) g ≫
        toMonoidGradedVectμ X' Y g =
      toMonoidGradedVectμ X' X g ≫ (GradedObject.Monoidal.tensorHom (𝟙 X') f g).hom := by
  refine tensorObj_ext _ _ fun a b h => ?_
  rw [ι_tensorHom_assoc, ι_toMonoidGradedVectμ, reassoc_of% ι_toMonoidGradedVectμ,
    ← ObjectProperty.FullSubcategory.comp_hom, ι_tensorHom]
  rfl

omit [DecidableEq G] in
/-- `μ` is compatible with the associators, in each degree. -/
theorem toMonoidGradedVectμ_associativity (X Y Z : GrFGModuleCat k G) (g : Additive G) :
    GradedObject.Monoidal.tensorHom (X₂ := fun i => ((X ⊗ Y) i).obj)
        (fun i => toMonoidGradedVectμ X Y i) (𝟙 (fun i => (Z i).obj)) g ≫
        toMonoidGradedVectμ (X ⊗ Y) Z g ≫
          ((GradedObject.Monoidal.associator X Y Z).hom g).hom =
      (GradedObject.Monoidal.associator (fun i => (X i).obj) (fun i => (Y i).obj)
          (fun i => (Z i).obj)).hom g ≫
        GradedObject.Monoidal.tensorHom (Y₂ := fun i => ((Y ⊗ Z) i).obj)
          (𝟙 (fun i => (X i).obj)) (fun i => toMonoidGradedVectμ Y Z i) g ≫
          toMonoidGradedVectμ X (Y ⊗ Z) g := by
  refine tensorObj₃'_ext _ _ fun a b c h => ?_
  have e := ιTensorObj₃'_associator_hom X Y Z a b c g h
  rw [ιTensorObj₃'_eq X Y Z a b c g h (a + b) rfl,
    ιTensorObj₃_eq X Y Z a b c g h (b + c) rfl] at e
  have e' := (ModuleCat.isFG k).ι.congr_map e
  simp only [Functor.map_comp, Category.assoc] at e'
  rw [ιTensorObj₃'_eq_assoc _ _ _ a b c g h (a + b) rfl, ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, tensorHom_id, ← comp_whiskerRight_assoc,
    ι_toMonoidGradedVectμ, reassoc_of% ι_toMonoidGradedVectμ,
    ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq_assoc _ _ _ a b c g h (b + c) rfl,
    ι_tensorHom_assoc, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_toMonoidGradedVectμ,
    ι_toMonoidGradedVectμ]
  exact e'

/-- `μ` is compatible with the left unitors, in each degree. -/
theorem toMonoidGradedVectμ_left_unitality (X : GrFGModuleCat k G) (g : Additive G) :
    (GradedObject.Monoidal.leftUnitor (fun i => (X i).obj)).inv g ≫
        GradedObject.Monoidal.tensorHom (X₂ := fun i => ((𝟙_ (GrFGModuleCat k G)) i).obj)
          (fun i => (toMonoidGradedVectεApp i).hom) (𝟙 (fun i => (X i).obj)) g ≫
          toMonoidGradedVectμ (𝟙_ _) X g = ((λ_ X).inv g).hom := by
  have hl : (λ_ X).inv g = (λ_ (X g)).inv ≫ (tensorUnitZeroIso (G := G)).inv ▷ X g ≫
      ιTensorObj (𝟙_ (GrFGModuleCat k G)) X 0 g g (zero_add g) := rfl
  rw [hl, GradedObject.Monoidal.leftUnitor_inv_apply, Category.assoc, Category.assoc,
    ι_tensorHom_assoc, ι_toMonoidGradedVectμ, toMonoidGradedVectεApp_zero,
    GradedObject.categoryOfGradedObjects_id, tensorHom_id, comp_whiskerRight,
    Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rfl

/-- `μ` is compatible with the right unitors, in each degree. -/
theorem toMonoidGradedVectμ_right_unitality (X : GrFGModuleCat k G) (g : Additive G) :
    (GradedObject.Monoidal.rightUnitor (fun i => (X i).obj)).inv g ≫
        GradedObject.Monoidal.tensorHom (Y₂ := fun i => ((𝟙_ (GrFGModuleCat k G)) i).obj)
          (𝟙 (fun i => (X i).obj)) (fun i => (toMonoidGradedVectεApp i).hom) g ≫
          toMonoidGradedVectμ X (𝟙_ _) g = ((ρ_ X).inv g).hom := by
  have hr : (ρ_ X).inv g = (ρ_ (X g)).inv ≫ X g ◁ (tensorUnitZeroIso (G := G)).inv ≫
      ιTensorObj X (𝟙_ (GrFGModuleCat k G)) g 0 g (add_zero g) := rfl
  rw [hr, GradedObject.Monoidal.rightUnitor_inv_apply, Category.assoc, Category.assoc,
    ι_tensorHom_assoc, ι_toMonoidGradedVectμ, toMonoidGradedVectεApp_zero,
    GradedObject.categoryOfGradedObjects_id, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- The comparison functor is monoidal: the unit `k` in degree `1` goes to the unit, and
`(V ⊗ W)_g = ⊕_{xy = g} V_x ⊗ W_y` is computed by the same formula on both sides (the finite
coproduct of finite-dimensional spaces is their coproduct as spaces).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6, formula (2.17), and
the accompanying description of the tensor product of graded vector spaces.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
instance toMonoidGradedVect_monoidal : (toMonoidGradedVect k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := finiteDimensionalIsoMk toMonoidGradedVectεApp
      μIso := fun V W => finiteDimensionalIsoMk fun g => (asIso (toMonoidGradedVectμ V W g) :)
      μIso_hom_natural_left := fun f X' => finiteDimensional_hom_ext fun g =>
        toMonoidGradedVectμ_natural_left f X' g
      μIso_hom_natural_right := fun X' f => finiteDimensional_hom_ext fun g =>
        toMonoidGradedVectμ_natural_right X' f g
      associativity := fun X Y Z => finiteDimensional_hom_ext fun g =>
        toMonoidGradedVectμ_associativity X Y Z g
      left_unitality := fun X => by
        rw [← cancel_mono ((toMonoidGradedVect k G).map (λ_ X).inv), Category.assoc,
          Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id]
        exact ((Iso.inv_comp_eq _).1 (finiteDimensional_hom_ext fun g =>
          toMonoidGradedVectμ_left_unitality X g)).symm
      right_unitality := fun X => by
        rw [← cancel_mono ((toMonoidGradedVect k G).map (ρ_ X).inv), Category.assoc,
          Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id]
        exact ((Iso.inv_comp_eq _).1 (finiteDimensional_hom_ext fun g =>
          toMonoidGradedVectμ_right_unitality X g)).symm }

/-- The comparison functor is an equivalence of categories: for a finite group `G`,
`GrFGModuleCat k G` is the category of finite-dimensional objects of `MonoidGradedVect k G`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.6 (the category of
finite-dimensional `G`-graded vector spaces).
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
instance toMonoidGradedVect_isEquivalence : (toMonoidGradedVect k G).IsEquivalence := { }

end GrFGModuleCat

end CategoryTheory
