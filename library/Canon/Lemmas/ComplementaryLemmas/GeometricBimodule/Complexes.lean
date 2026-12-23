import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Bicategory
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Biproduct
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Reversed
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Bicategory

/-!
# Khovanov's 2-category of complexes of geometric bimodules

The bounded complexes of geometric bimodules are the 1-cells of a bicategory whose 2-cells are the
homotopy classes of chain maps.
-/

open CategoryTheory Limits Bicategory FoamCat Khovanov ComplementaryLemmas.BoundedComplexes

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

/-- The bicategory of geometric bimodules in which the composite of `M` and `N` is `M ⊗ N`. -/
abbrev tensorBicategory : Bicategory.{0, 1} FlatTangle.TwoCategory.Obj :=
  @reversed FlatTangle.TwoCategory.Obj bicategory

attribute [local instance] tensorBicategory

/-- The geometric bimodules form a preadditive category. -/
abbrev homPreadditive (n m : FlatTangle.TwoCategory.Obj) : Preadditive (n ⟶ m) :=
  inferInstanceAs (Preadditive (Khovanov.GeometricBimodule n.as m.as))

attribute [local instance] homPreadditive

/-- The geometric bimodules have finite biproducts. -/
theorem hasFiniteBiproducts_hom (n m : FlatTangle.TwoCategory.Obj) :
    HasFiniteBiproducts (n ⟶ m) :=
  inferInstanceAs (HasFiniteBiproducts (Khovanov.GeometricBimodule n.as m.as))

/-- The tensor product of geometric bimodules is additive. -/
theorem locallyPreadditive : LocallyPreadditive FlatTangle.TwoCategory.Obj where
  whiskerLeft_add M _ N η θ := ObjectProperty.hom_ext _ (tensor_hom_ext fun v w =>
    map_add (tmul M.obj N.obj v) (η.hom.1 w) (θ.hom.1 w))
  add_whiskerRight {_ _ _ _ N} η θ P := ObjectProperty.hom_ext _ (tensor_hom_ext fun v w =>
    LinearMap.map_add₂ (tmul N.obj P.obj) (η.hom.1 v) (θ.hom.1 v) w)

attribute [local instance] hasFiniteBiproducts_hom locallyPreadditive

/-- The bicategory of bounded complexes of geometric bimodules. -/
abbrev complexBicategory : Bicategory.{0, 1} FlatTangle.TwoCategory.Obj :=
  @reversed FlatTangle.TwoCategory.Obj (homotopyBicategory FlatTangle.TwoCategory.Obj)

/-- Identities between three morphisms drop out. -/
theorem comp_id_comp_id_comp {C : Type*} [Category C] {W X Y Z : C} (u : W ⟶ X) (d : X ⟶ Y)
    (v : Y ⟶ Z) : u ≫ 𝟙 X ≫ d ≫ 𝟙 Y ≫ v = u ≫ d ≫ v := by
  simp

/-- **Khovanov's 2-category `K`** of complexes of geometric bimodules. -/
def geometricHomotopyBicategory : HomotopyBicategory where
  gb := geometricBimoduleBicategory
  bicategory := complexBicategory
  homEquiv n m := (CategoryTheory.Equivalence.refl :
    GeometricHomotopyCategory m.as n.as ≌ GeometricHomotopyCategory m.as n.as)
  obj_bijective _ _ := Function.bijective_id
  compBicone f g p := bicone (complexOf g) (complexOf f) p
  isBilimit f g p := isBilimit (complexOf g) (complexOf f) p
  comp_X _ _ _ := rfl
  comp_d_left f g i j := (comp_id_comp_id_comp _ _ _).trans
    (ι_d_proj_left (K := complexOf g) (L := complexOf f) i j (i + 1) (i + j) (i + 1 + j) rfl rfl
      (by omega))
  comp_d_right f g i j := (comp_id_comp_id_comp _ _ _).trans
    (ι_d_proj_right (K := complexOf g) (L := complexOf f) i j (j + 1) (i + j) (i + (j + 1)) rfl rfl
      (by omega))
  comp_d_other f g i j l hl hl' := (comp_id_comp_id_comp _ _ _).trans
    (ι_d_proj_of_ne (K := complexOf g) (L := complexOf f) i j l.1.1 l.1.2 (i + j) (i + j + 1) rfl
      rfl l.2 (fun h => hl (Prod.ext h (by have := l.2; omega)))
      fun h => hl' (Prod.ext h (by have := l.2; omega)))
  whiskerRight {_ _ _ f f'} η g φ hφ := by
    obtain rfl : mk (K := f) (L := f') φ = η := ObjectProperty.hom_ext _ hφ
    refine ⟨hcompComplexMap (K := complexOf g) (K' := complexOf g) (L := complexOf f)
      (L' := complexOf f') (𝟙 _) φ, ?_, fun i j => ?_, fun i j l hl => ?_⟩
    · exact congrArg (fun ζ : comp g f ⟶ comp g f' => ζ.hom) (hmap_mk (K := g) (𝟙 _) φ).symm
    · exact (comp_id_comp_id_comp _ _ _).trans (ι_id_map_proj (K := complexOf g) (L := complexOf f)
        (L' := complexOf f') φ i j _ rfl)
    · exact (comp_id_comp_id_comp _ _ _).trans (ι_map_proj_of_ne (K := complexOf g)
        (K' := complexOf g) (L := complexOf f) (L' := complexOf f') (𝟙 _) φ rfl l.2 fun h =>
          hl (Prod.ext h.symm (by have := l.2; omega)))
  whiskerLeft f g g' θ φ hφ := by
    obtain rfl : mk (K := g) (L := g') φ = θ := ObjectProperty.hom_ext _ hφ
    refine ⟨hcompComplexMap (K := complexOf g) (K' := complexOf g') (L := complexOf f)
      (L' := complexOf f) φ (𝟙 _), ?_, fun i j => ?_, fun i j l hl => ?_⟩
    · exact congrArg (fun ζ : comp g f ⟶ comp g' f => ζ.hom) (hmap_mk (L := f) φ (𝟙 _)).symm
    · exact (comp_id_comp_id_comp _ _ _).trans (ι_map_id_proj (K := complexOf g) (L := complexOf f)
        (K' := complexOf g') φ i j _ rfl)
    · exact (comp_id_comp_id_comp _ _ _).trans (ι_map_proj_of_ne (K := complexOf g)
        (K' := complexOf g') (L := complexOf f) (L' := complexOf f) φ (𝟙 _) rfl l.2 fun h =>
          hl (Prod.ext h.symm (by have := l.2; omega)))
  id_X n := ⟨⟨unitBimodule n.as, isGeometric_unitBimodule n.as⟩, verticalTangle n.as, _,
    ⟨Iso.refl _⟩, rfl, isDiagramSum_of_iso (unitIso n.as).symm (isDiagramSum_flat _)⟩

end ComplementaryLemmas.GeometricBimodule
