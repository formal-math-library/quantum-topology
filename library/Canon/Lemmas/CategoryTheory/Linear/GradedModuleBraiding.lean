/-
The braiding of graded modules twisted by a unit: the exchange of factors multiplied by
`q ^ (i * j)` on the tensor product of the components of degrees `i` and `j`.
-/
import Canon.Lemmas.CategoryTheory.Linear.GradedModule

/-!
# The twisted braiding of graded modules

Let `k` be a commutative ring and `q` a unit of `k`. On the monoidal category of `k`-modules
graded by the integers, the exchange of the factors `Xᵢ ⊗ Yⱼ ⟶ Yⱼ ⊗ Xᵢ` multiplied by
`q ^ (i * j)` is a braiding. It is symmetric only when `q ^ 2 = 1` on the modules concerned.

The twisted exchange is the twist, the multiplication by `q ^ (i * j)` on `Xᵢ ⊗ Yⱼ`, followed by
the exchange of factors, which is Mathlib's braiding of graded objects. The twist is natural, and
the two hexagon identities follow from those of the exchange and from
`q ^ (i₁ * (i₂ + i₃)) = q ^ (i₁ * i₂) * q ^ (i₁ * i₃)` and its mirror image.

## Main definitions

* `CategoryTheory.Linear.GradedModule.twistHom`: the twist of `X ⊗ Y`.
* `CategoryTheory.Linear.GradedModule.braiding`: the twisted exchange `X ⊗ Y ≅ Y ⊗ X`.
* `CategoryTheory.Linear.GradedModule.braidedCategory`: the braided monoidal category of graded
  modules with the twisted exchange.

## Main results

* `CategoryTheory.Linear.GradedModule.ι_braiding_hom`: the twisted exchange on a component.
* `CategoryTheory.Linear.GradedModule.braiding_hom_eq`: the twisted exchange is the twist followed
  by the exchange.
* `CategoryTheory.Linear.GradedModule.hexagon_forward`, `hexagon_reverse`: the hexagon identities.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.Linear.GradedModule

open GradedObject.Monoidal

variable {k : Type w} [CommRing k] (q : kˣ)

/-- The twist of the tensor product of two graded modules: the multiplication by `q ^ (i * j)`
on the tensor product of the components of degrees `i` and `j`. -/
noncomputable def twistHom (X Y : GradedObject ℤ (ModuleCat.{w} k)) : X ⊗ Y ⟶ X ⊗ Y :=
  fun n => tensorObjDesc (fun i j hij => ((q ^ (i * j) : kˣ) : k) • ιTensorObj X Y i j n hij)

/-- The twist on the component of degrees `i` and `j`. -/
theorem ι_twistHom (X Y : GradedObject ℤ (ModuleCat.{w} k)) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ twistHom q X Y n =
      ((q ^ (i * j) : kˣ) : k) • ιTensorObj X Y i j n h :=
  ι_tensorObjDesc _ _ _ _

/-- The tensor product with a morphism on the right, on the component of degrees `i` and `j`. -/
theorem ι_whiskerLeft (X : GradedObject ℤ (ModuleCat.{w} k))
    {Y Z : GradedObject ℤ (ModuleCat.{w} k)} (f : Y ⟶ Z) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (X ◁ f) n = (X i ◁ f j) ≫ ιTensorObj X Z i j n h := by
  have := ι_tensorHom (𝟙 X) f i j n h
  rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom] at this
  exact this

/-- The tensor product with a morphism on the left, on the component of degrees `i` and `j`. -/
theorem ι_whiskerRight {X Y : GradedObject ℤ (ModuleCat.{w} k)} (f : X ⟶ Y)
    (Z : GradedObject ℤ (ModuleCat.{w} k)) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Z i j n h ≫ (f ▷ Z) n = (f i ▷ Z j) ≫ ιTensorObj Y Z i j n h := by
  have := ι_tensorHom f (𝟙 Z) i j n h
  rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id] at this
  exact this

/-- The exchange of factors without the twist, on the component of degrees `i` and `j`. -/
theorem ι_braiding (X Y : GradedObject ℤ (ModuleCat.{w} k)) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (β_ X Y).hom n =
      (β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h) := by
  change ιTensorObj X Y i j n h ≫ (GradedObject.Monoidal.braiding X Y).hom n = _
  dsimp [GradedObject.Monoidal.braiding]
  exact ι_tensorObjDesc _ _ _ _

/-- The twist is natural in its second variable. -/
theorem whiskerLeft_twistHom (X : GradedObject ℤ (ModuleCat.{w} k))
    {Y Z : GradedObject ℤ (ModuleCat.{w} k)} (f : Y ⟶ Z) :
    X ◁ f ≫ twistHom q X Z = twistHom q X Y ≫ X ◁ f := by
  funext n
  refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ (fun i j hij => ?_)
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    reassoc_of% (ι_whiskerLeft X f i j n hij), ι_twistHom,
    reassoc_of% (ι_twistHom q X Y i j n hij), Linear.comp_smul, Linear.smul_comp, ι_whiskerLeft]

/-- The twist is natural in its first variable. -/
theorem whiskerRight_twistHom {X Y : GradedObject ℤ (ModuleCat.{w} k)} (f : X ⟶ Y)
    (Z : GradedObject ℤ (ModuleCat.{w} k)) :
    f ▷ Z ≫ twistHom q Y Z = twistHom q X Z ≫ f ▷ Z := by
  funext n
  refine tensorObj_ext (X₁ := X) (X₂ := Z) _ _ (fun i j hij => ?_)
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    reassoc_of% (ι_whiskerRight f Z i j n hij), ι_twistHom,
    reassoc_of% (ι_twistHom q X Z i j n hij), Linear.comp_smul, Linear.smul_comp, ι_whiskerRight]

/-- The exchange of the factors of the tensor product of two graded modules, multiplied by
`q ^ (i * j)` on the component of degrees `i` and `j`. -/
noncomputable def braiding (X Y : GradedObject ℤ (ModuleCat.{w} k)) : X ⊗ Y ≅ Y ⊗ X where
  hom n := tensorObjDesc (fun i j hij => ((q ^ (i * j) : kˣ) : k) •
    ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact hij)))
  inv n := tensorObjDesc (fun i j hij => ((q ^ (-(j * i)) : kˣ) : k) •
    ((β_ (X j) (Y i)).inv ≫ ιTensorObj X Y j i n (by rw [add_comm]; exact hij)))
  hom_inv_id := by
    funext n
    refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ (fun i j hij => ?_)
    rw [GradedObject.categoryOfGradedObjects_comp]
    erw [ι_tensorObjDesc_assoc]
    rw [Linear.smul_comp, Category.assoc]
    erw [ι_tensorObjDesc]
    rw [Linear.comp_smul, Iso.hom_inv_id_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    funext n
    refine tensorObj_ext (X₁ := Y) (X₂ := X) _ _ (fun i j hij => ?_)
    rw [GradedObject.categoryOfGradedObjects_comp]
    erw [ι_tensorObjDesc_assoc]
    rw [Linear.smul_comp, Category.assoc]
    erw [ι_tensorObjDesc]
    rw [Linear.comp_smul, Iso.inv_hom_id_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    exact (Category.comp_id _).symm

/-- The twisted exchange on the component of degrees `i` and `j`. -/
theorem ι_braiding_hom (X Y : GradedObject ℤ (ModuleCat.{w} k)) (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ (braiding q X Y).hom n =
      ((q ^ (i * j) : kˣ) : k) •
        ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i n (by rw [add_comm]; exact h)) := by
  dsimp [braiding]
  exact ι_tensorObjDesc _ _ _ _

/-- The twisted exchange is the twist followed by the exchange of factors. -/
theorem braiding_hom_eq (X Y : GradedObject ℤ (ModuleCat.{w} k)) :
    (braiding q X Y).hom = twistHom q X Y ≫ (β_ X Y).hom := by
  funext n
  refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ (fun i j hij => ?_)
  rw [ι_braiding_hom, GradedObject.categoryOfGradedObjects_comp,
    reassoc_of% (ι_twistHom q X Y i j n hij), Linear.smul_comp, ι_braiding]

/-- The twisted exchange is natural in its second variable. -/
theorem braiding_naturality_right (X : GradedObject ℤ (ModuleCat.{w} k))
    {Y Z : GradedObject ℤ (ModuleCat.{w} k)} (f : Y ⟶ Z) :
    X ◁ f ≫ (braiding q X Z).hom = (braiding q X Y).hom ≫ f ▷ X := by
  rw [braiding_hom_eq, braiding_hom_eq, reassoc_of% (whiskerLeft_twistHom q X f), Category.assoc,
    BraidedCategory.braiding_naturality_right]

/-- The twisted exchange is natural in its first variable. -/
theorem braiding_naturality_left {X Y : GradedObject ℤ (ModuleCat.{w} k)} (f : X ⟶ Y)
    (Z : GradedObject ℤ (ModuleCat.{w} k)) :
    f ▷ Z ≫ (braiding q Y Z).hom = (braiding q X Z).hom ≫ Z ◁ f := by
  rw [braiding_hom_eq, braiding_hom_eq, reassoc_of% (whiskerRight_twistHom q f Z), Category.assoc,
    BraidedCategory.braiding_naturality_left]


section Triple

variable (X Y Z : GradedObject ℤ (ModuleCat.{w} k))

/-- The associator on the component of degrees `i₁`, `i₂` and `i₃`. -/
theorem ι₃'_associator_hom (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ (α_ X Y Z).hom n =
      (α_ (X i₁) (Y i₂) (Z i₃)).hom ≫ ιTensorObj₃ X Y Z i₁ i₂ i₃ n h :=
  ιTensorObj₃'_associator_hom X Y Z i₁ i₂ i₃ n h

/-- The inverse of the associator on the component of degrees `i₁`, `i₂` and `i₃`. -/
theorem ι₃_associator_inv (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ (α_ X Y Z).inv n =
      (α_ (X i₁) (Y i₂) (Z i₃)).inv ≫ ιTensorObj₃' X Y Z i₁ i₂ i₃ n h :=
  ιTensorObj₃_associator_inv X Y Z i₁ i₂ i₃ n h

/-- The twist of `X` and `Y ⊗ Z` on the component of degrees `i₁`, `i₂` and `i₃`. -/
theorem ι₃_twistHom (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ twistHom q X (Y ⊗ Z) n =
      ((q ^ (i₁ * (i₂ + i₃)) : kˣ) : k) • ιTensorObj₃ X Y Z i₁ i₂ i₃ n h := by
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_twistHom q X (Y ⊗ Z) i₁ (i₂ + i₃) n (by rw [← add_assoc, h])]
  rw [Linear.comp_smul]
  rfl

/-- The twist of `Y` and `Z`, tensored with `X`, on the component of degrees `i₁`, `i₂` and
`i₃`. -/
theorem ι₃_whiskerLeft_twistHom (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ (X ◁ twistHom q Y Z) n =
      ((q ^ (i₂ * i₃) : kˣ) : k) • ιTensorObj₃ X Y Z i₁ i₂ i₃ n h := by
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_whiskerLeft X (twistHom q Y Z) i₁ (i₂ + i₃) n (by rw [← add_assoc, h])]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι_twistHom, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp]
  rfl

/-- The twist of `X` and `Y`, tensored with `Z`, on the component of degrees `i₁`, `i₂` and
`i₃`. -/
theorem ι₃'_twistHom_whiskerRight (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ (twistHom q X Y ▷ Z) n =
      ((q ^ (i₁ * i₂) : kˣ) : k) • ιTensorObj₃' X Y Z i₁ i₂ i₃ n h := by
  rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_whiskerRight (twistHom q X Y) Z (i₁ + i₂) i₃ n h]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ι_twistHom, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]
  rfl

/-- The twist of `X ⊗ Y` and `Z` on the component of degrees `i₁`, `i₂` and `i₃`. -/
theorem ι₃'_twistHom (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ twistHom q (X ⊗ Y) Z n =
      ((q ^ ((i₁ + i₂) * i₃) : kˣ) : k) • ιTensorObj₃' X Y Z i₁ i₂ i₃ n h := by
  rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_twistHom q (X ⊗ Y) Z (i₁ + i₂) i₃ n h]
  rw [Linear.comp_smul]
  rfl

/-- The exchange of `X` and `Y`, tensored with `Z`, on the component of degrees `i₁`, `i₂` and
`i₃`. -/
theorem ι₃'_braiding_whiskerRight (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ ((β_ X Y).hom ▷ Z) n =
      ((β_ (X i₁) (Y i₂)).hom ▷ Z i₃) ≫
        ιTensorObj₃' Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]) := by
  rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_whiskerRight (β_ X Y).hom Z (i₁ + i₂) i₃ n h]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ι_braiding, MonoidalCategory.comp_whiskerRight,
    Category.assoc,
    ιTensorObj₃'_eq Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]) (i₁ + i₂) (add_comm i₂ i₁)]
  rfl

/-- The exchange of `Y` and `Z`, tensored with `X`, on the component of degrees `i₁`, `i₂` and
`i₃`. -/
theorem ι₃_whiskerLeft_braiding (i₁ i₂ i₃ n : ℤ) (h : i₁ + i₂ + i₃ = n) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ (X ◁ (β_ Y Z).hom) n =
      (X i₁ ◁ (β_ (Y i₂) (Z i₃)).hom) ≫
        ιTensorObj₃ X Z Y i₁ i₃ i₂ n (by rw [add_assoc, add_comm i₃ i₂, ← add_assoc, h]) := by
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc]
  erw [ι_whiskerLeft X (β_ Y Z).hom i₁ (i₂ + i₃) n (by rw [← add_assoc, h])]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι_braiding, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ιTensorObj₃_eq X Z Y i₁ i₃ i₂ n
      (by rw [add_assoc, add_comm i₃ i₂, ← add_assoc, h]) (i₂ + i₃) (add_comm i₃ i₂)]
  rfl

/-- The first hexagon identity of the twisted exchange, from
`q ^ (i₁ * (i₂ + i₃)) = q ^ (i₁ * i₂) * q ^ (i₁ * i₃)`. -/
theorem hexagon_forward :
    (α_ X Y Z).hom ≫ (braiding q X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braiding q X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braiding q X Z).hom := by
  have key := BraidedCategory.hexagon_forward X Y Z
  rw [braiding_hom_eq, braiding_hom_eq, braiding_hom_eq, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  funext n
  refine tensorObj₃'_ext (X₁ := X) (X₂ := Y) (X₃ := Z) _ _ (fun i₁ i₂ i₃ h => ?_)
  have keyn := congrArg (fun f => ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ f n) key
  simp only [GradedObject.categoryOfGradedObjects_comp, Category.assoc] at keyn ⊢
  rw [reassoc_of% (ι₃'_associator_hom X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃_twistHom q X Y Z i₁ i₂ i₃ n h), Linear.smul_comp, Linear.comp_smul,
    reassoc_of% (ι₃'_twistHom_whiskerRight q X Y Z i₁ i₂ i₃ n h), Linear.smul_comp,
    reassoc_of% (ι₃'_braiding_whiskerRight X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃'_associator_hom Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h])),
    reassoc_of% (ι₃_whiskerLeft_twistHom q Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h])),
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, ← Units.val_mul, ← zpow_add,
    ← mul_add]
  rw [reassoc_of% (ι₃'_associator_hom X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃'_braiding_whiskerRight X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃'_associator_hom Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]))] at keyn
  rw [keyn]

/-- The second hexagon identity of the twisted exchange, from
`q ^ ((i₁ + i₂) * i₃) = q ^ (i₂ * i₃) * q ^ (i₁ * i₃)`. -/
theorem hexagon_reverse :
    (α_ X Y Z).inv ≫ (braiding q (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braiding q Y Z).hom ≫ (α_ X Z Y).inv ≫ (braiding q X Z).hom ▷ Y := by
  have key := BraidedCategory.hexagon_reverse X Y Z
  rw [braiding_hom_eq, braiding_hom_eq, braiding_hom_eq, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  funext n
  refine tensorObj₃_ext (X₁ := X) (X₂ := Y) (X₃ := Z) _ _ (fun i₁ i₂ i₃ h => ?_)
  have keyn := congrArg (fun f => ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ f n) key
  have hq : ((q ^ (i₂ * i₃) : kˣ) : k) * ((q ^ (i₁ * i₃) : kˣ) : k) =
      ((q ^ ((i₁ + i₂) * i₃) : kˣ) : k) := by
    rw [← Units.val_mul, ← zpow_add, ← add_mul, add_comm i₂ i₁]
  have h' : i₁ + i₃ + i₂ = n := by rw [add_assoc, add_comm i₃ i₂, ← add_assoc, h]
  simp only [GradedObject.categoryOfGradedObjects_comp, Category.assoc] at keyn ⊢
  rw [reassoc_of% (ι₃_associator_inv X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃'_twistHom q X Y Z i₁ i₂ i₃ n h), Linear.smul_comp, Linear.comp_smul,
    reassoc_of% (ι₃_whiskerLeft_twistHom q X Y Z i₁ i₂ i₃ n h), Linear.smul_comp,
    reassoc_of% (ι₃_whiskerLeft_braiding X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃_associator_inv X Z Y i₁ i₃ i₂ n h'),
    reassoc_of% (ι₃'_twistHom_whiskerRight q X Z Y i₁ i₃ i₂ n h'),
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, hq]
  rw [reassoc_of% (ι₃_associator_inv X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃_whiskerLeft_braiding X Y Z i₁ i₂ i₃ n h),
    reassoc_of% (ι₃_associator_inv X Z Y i₁ i₃ i₂ n h')] at keyn
  rw [keyn]

end Triple

/-- The graded modules with the exchange of factors twisted by `q` are a braided monoidal
category. Not an instance: Mathlib's instance is the exchange without the twist. -/
@[reducible]
noncomputable def braidedCategory : BraidedCategory (GradedObject ℤ (ModuleCat.{w} k)) where
  braiding X Y := braiding q X Y
  braiding_naturality_left f Z := braiding_naturality_left q f Z
  braiding_naturality_right X _ _ f := braiding_naturality_right q X f
  hexagon_forward X Y Z := hexagon_forward q X Y Z
  hexagon_reverse X Y Z := hexagon_reverse q X Y Z


end CategoryTheory.Linear.GradedModule
