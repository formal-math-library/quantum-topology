/-
Bimodules over the image of the unit object under a lax monoidal functor.
-/
import Canon.Lemmas.Bimod.TensorPi

/-!
# The bimodules given by a lax monoidal functor

Let `L : C ⥤ E` be a lax monoidal functor. The image `L 𝟙` of the unit object is an algebra of
`E`, and every `L Y` is a bimodule over it, through the comparison maps
`L 𝟙 ⊗ L Y ⟶ L (𝟙 ⊗ Y)` and `L Y ⊗ L 𝟙 ⟶ L (Y ⊗ 𝟙)`. The comparison map
`L X ⊗ L Y ⟶ L (X ⊗ Y)` factors through the tensor product over `L 𝟙`. When the comparison
maps have sections that invert them after the projection onto the tensor product over `L 𝟙`,
the functor `Y ↦ L Y` to bimodules is monoidal.

* `Bimod.laxUnit L`: the algebra `L 𝟙`.
* `Bimod.ofLax L Y`: the bimodule `L Y`; `Bimod.ofLaxMap L f` the map of bimodules `L f`.
* `Bimod.laxTensor L X Y`: the map of bimodules `L X ⊗ L Y ⟶ L (X ⊗ Y)` over `L 𝟙`.
* `BimodCatB.laxFunctor L`: the functor `Y ↦ L Y` to the bimodules over `L 𝟙`; it is faithful,
  additive, linear when `L` is.
* `BimodCatB.laxFunctorCoreMonoidal`: its monoidal structure, from sections of the comparison
  maps.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (L : C ⥤ E) [L.LaxMonoidal]

/-- The image of the unit object under a lax monoidal functor is an algebra: the unit is the
unit comparison map, the multiplication is the comparison map `L 𝟙 ⊗ L 𝟙 ⟶ L (𝟙 ⊗ 𝟙)`
followed by the image of the unitor. -/
def laxUnit : Mon E where
  X := L.obj (𝟙_ C)
  mon :=
    { one := ε L
      mul := μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom
      one_mul := (left_unitality L (𝟙_ C)).symm
      mul_one := by
        rw [unitors_equal]
        exact (right_unitality L (𝟙_ C)).symm
      mul_assoc := by
        have hc : (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
            (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
          monoidal
        rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
          ← associativity_assoc, ← L.map_comp, ← L.map_comp, ← L.map_comp, hc] }

/-- The image of an object under a lax monoidal functor is a bimodule over the image of the
unit object. -/
abbrev ofLax (Y : C) : Bimod (laxUnit L) (laxUnit L) where
  X := L.obj Y
  actLeft := μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom
  actRight := μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom
  one_actLeft := (left_unitality L Y).symm
  actRight_one := (right_unitality L Y).symm
  left_assoc := by
    have hc : (λ_ (𝟙_ C)).hom ▷ Y ≫ (λ_ Y).hom =
        (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫ 𝟙_ C ◁ (λ_ Y).hom ≫ (λ_ Y).hom := by
      monoidal
    change (μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ▷ L.obj Y ≫ μ L (𝟙_ C) Y ≫
        L.map (λ_ Y).hom =
      (α_ (L.obj (𝟙_ C)) (L.obj (𝟙_ C)) (L.obj Y)).hom ≫
        L.obj (𝟙_ C) ◁ (μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom) ≫ μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← associativity_assoc, ← L.map_comp, ← L.map_comp, ← L.map_comp, hc]
  right_assoc := by
    have hc : (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ Y ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ Y).hom =
        (ρ_ Y).hom ▷ 𝟙_ C ≫ (ρ_ Y).hom := by
      monoidal
    change L.obj Y ◁ (μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ≫ μ L Y (𝟙_ C) ≫
        L.map (ρ_ Y).hom =
      (α_ (L.obj Y) (L.obj (𝟙_ C)) (L.obj (𝟙_ C))).inv ≫
        (μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom) ▷ L.obj (𝟙_ C) ≫ μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← cancel_epi
      (α_ (L.obj Y) (L.obj (𝟙_ C)) (L.obj (𝟙_ C))).hom, Iso.hom_inv_id_assoc,
      ← associativity_assoc, ← L.map_comp, ← L.map_comp, ← L.map_comp, hc]
  middle_assoc := by
    have hc : (λ_ Y).hom ▷ 𝟙_ C ≫ (ρ_ Y).hom =
        (α_ (𝟙_ C) Y (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ Y).hom ≫ (λ_ Y).hom := by
      monoidal
    change (μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom) ▷ L.obj (𝟙_ C) ≫ μ L Y (𝟙_ C) ≫
        L.map (ρ_ Y).hom =
      (α_ (L.obj (𝟙_ C)) (L.obj Y) (L.obj (𝟙_ C))).hom ≫
        L.obj (𝟙_ C) ◁ (μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom) ≫ μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← associativity_assoc, ← L.map_comp, ← L.map_comp, ← L.map_comp, hc]

/-- The image of a morphism under a lax monoidal functor is a map of bimodules over the image
of the unit object. -/
def ofLaxMap {X Y : C} (f : X ⟶ Y) : ofLax L X ⟶ ofLax L Y where
  hom := L.map f
  left_act_hom := by
    change (μ L (𝟙_ C) X ≫ L.map (λ_ X).hom) ≫ L.map f =
      L.obj (𝟙_ C) ◁ L.map f ≫ μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom
    rw [μ_natural_right_assoc, Category.assoc, ← L.map_comp, ← L.map_comp,
      leftUnitor_naturality]
  right_act_hom := by
    change (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ≫ L.map f =
      L.map f ▷ L.obj (𝟙_ C) ≫ μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom
    rw [μ_natural_left_assoc, Category.assoc, ← L.map_comp, ← L.map_comp,
      rightUnitor_naturality]

/-- The bimodule of the unit object is the regular bimodule. -/
def ofLaxUnitIso : regular (laxUnit L) ≅ ofLax L (𝟙_ C) :=
  isoOfIso (Iso.refl _)
    (by
      change (μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
        L.obj (𝟙_ C) ◁ 𝟙 _ ≫ μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom
      rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by
      change (μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
        𝟙 _ ▷ L.obj (𝟙_ C) ≫ μ L (𝟙_ C) (𝟙_ C) ≫ L.map (ρ_ (𝟙_ C)).hom
      rw [Category.comp_id, id_whiskerRight, Category.id_comp, unitors_equal])

/-- The isomorphism of the regular bimodule with the bimodule of the unit object is the identity
on underlying objects. -/
theorem ofLaxUnitIso_hom_hom : (ofLaxUnitIso L).hom.hom = 𝟙 (L.obj (𝟙_ C)) :=
  rfl

/-- The comparison map `L X ⊗ L Y ⟶ L (X ⊗ Y)` coequalizes the two actions of `L 𝟙`. -/
theorem ofLax_balanced (X Y : C) :
    (ofLax L X).actRight ▷ (ofLax L Y).X ≫ μ L X Y =
      (α_ _ _ _).hom ≫ (ofLax L X).X ◁ (ofLax L Y).actLeft ≫ μ L X Y := by
  have hc : (ρ_ X).hom ▷ Y = (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom := by
    monoidal
  change (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ▷ L.obj Y ≫ μ L X Y =
    (α_ (L.obj X) (L.obj (𝟙_ C)) (L.obj Y)).hom ≫
      L.obj X ◁ (μ L (𝟙_ C) Y ≫ L.map (λ_ Y).hom) ≫ μ L X Y
  rw [comp_whiskerRight, Category.assoc, μ_natural_left, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, μ_natural_right, ← associativity_assoc, ← L.map_comp, hc]

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The comparison map of a lax monoidal functor, on the tensor product over the image of the
unit object, as a map of bimodules. -/
noncomputable def laxTensor (X Y : C) : (ofLax L X).tensorBimod (ofLax L Y) ⟶ ofLax L (X ⊗ Y) where
  hom := tensorDesc (ofLax L X) (ofLax L Y) (μ L X Y) (ofLax_balanced L X Y)
  left_act_hom := by
    have hc : (λ_ X).hom ▷ Y = (α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom := by
      monoidal
    rw [← cancel_epi ((laxUnit L).X ◁ tensorπ (ofLax L X) (ofLax L Y)),
      whiskerLeft_tensorπ_actLeft_assoc, tensorπ_tensorDesc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_tensorDesc]
    change (α_ (L.obj (𝟙_ C)) (L.obj X) (L.obj Y)).inv ≫
        (μ L (𝟙_ C) X ≫ L.map (λ_ X).hom) ▷ L.obj Y ≫ μ L X Y =
      L.obj (𝟙_ C) ◁ μ L X Y ≫ μ L (𝟙_ C) (X ⊗ Y) ≫ L.map (λ_ (X ⊗ Y)).hom
    rw [comp_whiskerRight, Category.assoc, μ_natural_left, hc, L.map_comp,
      associativity_assoc, Iso.inv_hom_id_assoc]
  right_act_hom := by
    have hc : (α_ X Y (𝟙_ C)).hom ≫ X ◁ (ρ_ Y).hom = (ρ_ (X ⊗ Y)).hom := by
      monoidal
    rw [← cancel_epi (tensorπ (ofLax L X) (ofLax L Y) ▷ (laxUnit L).X),
      tensorπ_whiskerRight_actRight_assoc, tensorπ_tensorDesc,
      ← comp_whiskerRight_assoc, tensorπ_tensorDesc]
    change (α_ (L.obj X) (L.obj Y) (L.obj (𝟙_ C))).hom ≫
        L.obj X ◁ (μ L Y (𝟙_ C) ≫ L.map (ρ_ Y).hom) ≫ μ L X Y =
      μ L X Y ▷ L.obj (𝟙_ C) ≫ μ L (X ⊗ Y) (𝟙_ C) ≫ L.map (ρ_ (X ⊗ Y)).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right,
      ← associativity_assoc, ← L.map_comp, hc]

/-- The comparison map on the tensor product over the image of the unit object, after the
projection onto that tensor product, is the comparison map `L X ⊗ L Y ⟶ L (X ⊗ Y)`. -/
@[reassoc]
theorem tensorπ_laxTensor_hom (X Y : C) :
    tensorπ (ofLax L X) (ofLax L Y) ≫ (laxTensor L X Y).hom = μ L X Y :=
  tensorπ_tensorDesc _ _ _ (ofLax_balanced L X Y)

/-- The comparison maps on the tensor product over the image of the unit object are natural
in the first variable. -/
theorem whiskerRight_laxTensor {X Y : C} (f : X ⟶ Y) (Z : C) :
    whiskerRight (ofLaxMap L f) (ofLax L Z) ≫ laxTensor L Y Z =
      laxTensor L X Z ≫ ofLaxMap L (f ▷ Z) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (tensorπ (ofLax L X) (ofLax L Z))]
  change tensorπ (ofLax L X) (ofLax L Z) ≫ (whiskerRight (ofLaxMap L f) (ofLax L Z)).hom ≫
      (laxTensor L Y Z).hom =
    tensorπ (ofLax L X) (ofLax L Z) ≫ (laxTensor L X Z).hom ≫ L.map (f ▷ Z)
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_laxTensor_hom, tensorπ_laxTensor_hom_assoc]
  exact μ_natural_left L f Z

/-- The comparison maps on the tensor product over the image of the unit object are natural
in the second variable. -/
theorem whiskerLeft_laxTensor (Z : C) {X Y : C} (f : X ⟶ Y) :
    whiskerLeft (ofLax L Z) (ofLaxMap L f) ≫ laxTensor L Z Y =
      laxTensor L Z X ≫ ofLaxMap L (Z ◁ f) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (tensorπ (ofLax L Z) (ofLax L X))]
  change tensorπ (ofLax L Z) (ofLax L X) ≫ (whiskerLeft (ofLax L Z) (ofLaxMap L f)).hom ≫
      (laxTensor L Z Y).hom =
    tensorπ (ofLax L Z) (ofLax L X) ≫ (laxTensor L Z X).hom ≫ L.map (Z ◁ f)
  rw [tensorπ_whiskerLeft_hom_assoc, tensorπ_laxTensor_hom, tensorπ_laxTensor_hom_assoc]
  exact μ_natural_right L Z f

/-- The comparison maps on the tensor product over the image of the unit object are
associative. -/
theorem laxTensor_associativity (X Y Z : C) :
    whiskerRight (laxTensor L X Y) (ofLax L Z) ≫ laxTensor L (X ⊗ Y) Z ≫
        ofLaxMap L (α_ X Y Z).hom =
      (associatorBimod (ofLax L X) (ofLax L Y) (ofLax L Z)).hom ≫
        whiskerLeft (ofLax L X) (laxTensor L Y Z) ≫ laxTensor L X (Y ⊗ Z) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (tensorπ ((ofLax L X).tensorBimod (ofLax L Y)) (ofLax L Z)),
    ← cancel_epi (tensorπ (ofLax L X) (ofLax L Y) ▷ (ofLax L Z).X)]
  change tensorπ (ofLax L X) (ofLax L Y) ▷ (ofLax L Z).X ≫
      tensorπ ((ofLax L X).tensorBimod (ofLax L Y)) (ofLax L Z) ≫
      (whiskerRight (laxTensor L X Y) (ofLax L Z)).hom ≫ (laxTensor L (X ⊗ Y) Z).hom ≫
        L.map (α_ X Y Z).hom =
    tensorπ (ofLax L X) (ofLax L Y) ▷ (ofLax L Z).X ≫
      tensorπ ((ofLax L X).tensorBimod (ofLax L Y)) (ofLax L Z) ≫
      (associatorBimod (ofLax L X) (ofLax L Y) (ofLax L Z)).hom.hom ≫
        (whiskerLeft (ofLax L X) (laxTensor L Y Z)).hom ≫ (laxTensor L X (Y ⊗ Z)).hom
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_laxTensor_hom_assoc, ← comp_whiskerRight_assoc,
    tensorπ_laxTensor_hom, tensorπ_tensorπ_associator_hom_assoc,
    tensorπ_whiskerLeft_hom_assoc, tensorπ_laxTensor_hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_laxTensor_hom]
  exact associativity L X Y Z

/-- The comparison maps on the tensor product over the image of the unit object are unital on
the left. -/
theorem laxTensor_left_unitality (X : C) :
    (leftUnitorBimod (ofLax L X)).hom =
      whiskerRight (ofLaxUnitIso L).hom (ofLax L X) ≫ laxTensor L (𝟙_ C) X ≫
        ofLaxMap L (λ_ X).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (tensorπ (regular (laxUnit L)) (ofLax L X)), tensorπ_leftUnitor_hom]
  change μ L (𝟙_ C) X ≫ L.map (λ_ X).hom =
    tensorπ (regular (laxUnit L)) (ofLax L X) ≫
      (whiskerRight (ofLaxUnitIso L).hom (ofLax L X)).hom ≫ (laxTensor L (𝟙_ C) X).hom ≫
        L.map (λ_ X).hom
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_laxTensor_hom_assoc, ofLaxUnitIso_hom_hom]
  change _ = 𝟙 (L.obj (𝟙_ C)) ▷ L.obj X ≫ _
  rw [id_whiskerRight, Category.id_comp]

/-- The comparison maps on the tensor product over the image of the unit object are unital on
the right. -/
theorem laxTensor_right_unitality (X : C) :
    (rightUnitorBimod (ofLax L X)).hom =
      whiskerLeft (ofLax L X) (ofLaxUnitIso L).hom ≫ laxTensor L X (𝟙_ C) ≫
        ofLaxMap L (ρ_ X).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (tensorπ (ofLax L X) (regular (laxUnit L))), tensorπ_rightUnitor_hom]
  change μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom =
    tensorπ (ofLax L X) (regular (laxUnit L)) ≫
      (whiskerLeft (ofLax L X) (ofLaxUnitIso L).hom).hom ≫ (laxTensor L X (𝟙_ C)).hom ≫
        L.map (ρ_ X).hom
  rw [tensorπ_whiskerLeft_hom_assoc, tensorπ_laxTensor_hom_assoc, ofLaxUnitIso_hom_hom]
  change _ = L.obj X ◁ 𝟙 (L.obj (𝟙_ C)) ≫ _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The comparison map on the tensor product over the image of the unit object is an
isomorphism of bimodules when the comparison map `L X ⊗ L Y ⟶ L (X ⊗ Y)` has a section that
inverts it after the projection onto the tensor product over the image of the unit object. -/
noncomputable def laxTensorIso (X Y : C) (d : L.obj (X ⊗ Y) ⟶ L.obj X ⊗ L.obj Y)
    (hd : d ≫ μ L X Y = 𝟙 _)
    (hd' : μ L X Y ≫ d ≫ tensorπ (ofLax L X) (ofLax L Y) = tensorπ (ofLax L X) (ofLax L Y)) :
    (ofLax L X).tensorBimod (ofLax L Y) ≅ ofLax L (X ⊗ Y) :=
  isoOfIso
    { hom := (laxTensor L X Y).hom
      inv := d ≫ tensorπ (ofLax L X) (ofLax L Y)
      hom_inv_id := by
        rw [← cancel_epi (tensorπ (ofLax L X) (ofLax L Y)), tensorπ_laxTensor_hom_assoc, hd',
          Category.comp_id]
      inv_hom_id := by
        rw [Category.assoc, tensorπ_laxTensor_hom, hd] }
    (laxTensor L X Y).left_act_hom (laxTensor L X Y).right_act_hom

/-- The comparison isomorphism of bimodules has the comparison map as its morphism. -/
theorem laxTensorIso_hom (X Y : C) (d : L.obj (X ⊗ Y) ⟶ L.obj X ⊗ L.obj Y)
    (hd : d ≫ μ L X Y = 𝟙 _)
    (hd' : μ L X Y ≫ d ≫ tensorπ (ofLax L X) (ofLax L Y) = tensorπ (ofLax L X) (ofLax L Y)) :
    (laxTensorIso L X Y d hd hd').hom = laxTensor L X Y :=
  Bimod.hom_ext _ _ rfl

end Bimod

namespace BimodCatB

open Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (L : C ⥤ E) [L.LaxMonoidal]

/-- The functor from `C` to the bimodules over the image of the unit object under a lax
monoidal functor `L`, with values the objects `L Y`. -/
def laxFunctor : C ⥤ BimodCatB (laxUnit L) where
  obj Y := ofLax L Y
  map f := ofLaxMap L f
  map_id X := Bimod.hom_ext _ _ (L.map_id X)
  map_comp f g := Bimod.hom_ext _ _ (L.map_comp f g)

/-- The functor to the bimodules over the image of the unit object is faithful when the lax
monoidal functor is. -/
instance laxFunctor_faithful [L.Faithful] : (laxFunctor L).Faithful where
  map_injective h := L.map_injective (congrArg Bimod.Hom.hom h)

/-- The functor to the bimodules over the image of the unit object is additive when the lax
monoidal functor is. -/
instance laxFunctor_additive [Preadditive C] [Preadditive E] [MonoidalPreadditive E]
    [L.Additive] : (laxFunctor L).Additive where
  map_add := Bimod.hom_ext _ _ L.map_add

/-- The functor to the bimodules over the image of the unit object is linear when the lax
monoidal functor is. -/
instance laxFunctor_linear (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [Preadditive E] [MonoidalPreadditive E] [Linear k E] [MonoidalLinear k E] [L.Additive]
    [L.Linear k] : (laxFunctor L).Linear k where
  map_smul f a := Bimod.hom_ext _ _ (L.map_smul a f)

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor to the bimodules over the image of the unit object is monoidal when the
comparison maps `L X ⊗ L Y ⟶ L (X ⊗ Y)` have sections that invert them after the projection
onto the tensor product over the image of the unit object. -/
noncomputable def laxFunctorCoreMonoidal (d : ∀ X Y : C, L.obj (X ⊗ Y) ⟶ L.obj X ⊗ L.obj Y)
    (hd : ∀ X Y, d X Y ≫ μ L X Y = 𝟙 _)
    (hd' : ∀ X Y, μ L X Y ≫ d X Y ≫ tensorπ (ofLax L X) (ofLax L Y) =
      tensorπ (ofLax L X) (ofLax L Y)) : (laxFunctor L).CoreMonoidal where
  εIso := ofLaxUnitIso L
  μIso X Y := laxTensorIso L X Y (d X Y) (hd X Y) (hd' X Y)
  μIso_hom_natural_left f Z := by
    rw [laxTensorIso_hom, laxTensorIso_hom]
    exact whiskerRight_laxTensor L f Z
  μIso_hom_natural_right Z f := by
    rw [laxTensorIso_hom, laxTensorIso_hom]
    exact whiskerLeft_laxTensor L Z f
  associativity X Y Z := by
    rw [laxTensorIso_hom, laxTensorIso_hom, laxTensorIso_hom, laxTensorIso_hom]
    exact laxTensor_associativity L X Y Z
  left_unitality X := by
    rw [laxTensorIso_hom]
    exact laxTensor_left_unitality L X
  right_unitality X := by
    rw [laxTensorIso_hom]
    exact laxTensor_right_unitality L X

end BimodCatB
