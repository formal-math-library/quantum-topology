import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.Lemmas.CategoryTheory.Linear.DegreeZeroDG

/-!
# The closed morphisms of degree zero of a strict dg symmetric monoidal category

The objects of a strictly monoidal differential graded symmetric monoidal category with a strict
unit object, with the closed morphisms of degree zero, form a symmetric monoidal category in Mac
Lane's sense, Mathlib's `CategoryTheory.SymmetricCategory`, that is strict: its associativity and
unit isomorphisms are identities, while its symmetry is the exchange.
-/

universe w v u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

namespace StrictUnitalDGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The identity between two equal objects is closed of degree zero. -/
theorem closedDegZero_eqToHom {X Y : C} (h : X = Y) : closedDegZero C (eqToHom h) := by
  subst h
  exact (closedDegZero C).id_mem X

/-- The identity between two equal objects, as an isomorphism of the closed morphisms of degree
zero. -/
def eqIso {X Y : ZeroCycleCategory C} (h : X.obj = Y.obj) : X ≅ Y where
  hom := ⟨eqToHom h, closedDegZero_eqToHom h⟩
  inv := ⟨eqToHom h.symm, closedDegZero_eqToHom h.symm⟩
  hom_inv_id := WideSubcategory.hom_ext _ (by simp)
  inv_hom_id := WideSubcategory.hom_ext _ (by simp)

section

variable [DGSymmetricMonoidalCategory R C]

/-- The tensor product of closed morphisms of degree zero is closed of degree zero. -/
theorem closedDegZero_tensorHom {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : closedDegZero C f) (hg : closedDegZero C g) : closedDegZero C (tensorHom f g) := by
  refine ⟨by simpa only [add_zero] using tensorHom_mem hf.1 hg.1, ?_⟩
  rw [d_tensorHom g hf.1, hf.2, hg.2]
  simp

/-- The tensor product of closed morphisms of degree zero. -/
def tensorZero {X X' Y Y' : ZeroCycleCategory C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (⟨tensorObj X.obj Y.obj⟩ : ZeroCycleCategory C) ⟶ ⟨tensorObj X'.obj Y'.obj⟩ :=
  ⟨tensorHom f.hom g.hom, closedDegZero_tensorHom f.property g.property⟩

/-- The exchange, as an isomorphism of the closed morphisms of degree zero. -/
def exchange (X Y : ZeroCycleCategory C) :
    (⟨tensorObj X.obj Y.obj⟩ : ZeroCycleCategory C) ≅ ⟨tensorObj Y.obj X.obj⟩ where
  hom := ⟨(braiding X.obj Y.obj).hom, braiding_mem _ _⟩
  inv := ⟨(braiding Y.obj X.obj).hom, braiding_mem _ _⟩
  hom_inv_id := WideSubcategory.hom_ext _ (symmetry _ _)
  inv_hom_id := WideSubcategory.hom_ext _ (symmetry _ _)

/-- The inverse of the exchange is the exchange. -/
@[simp] theorem exchange_inv (X Y : ZeroCycleCategory C) :
    (exchange X Y).inv = (exchange Y X).hom := rfl

/-- Tensoring with an identity between equal objects. -/
theorem tensorHom_id_eqToHom (X : C) {Y Z : C} (h : Y = Z) :
    tensorHom (𝟙 X) (eqToHom h) = eqToHom (congrArg (tensorObj X) h) := by
  subst h
  simpa using tensorHom_id X Y

/-- Tensoring an identity between equal objects with an identity. -/
theorem tensorHom_eqToHom_id {X Y : C} (h : X = Y) (Z : C) :
    tensorHom (eqToHom h) (𝟙 Z) = eqToHom (congrArg (fun X => tensorObj X Z) h) := by
  subst h
  simpa using tensorHom_id X Z

end

variable [StrictUnitalDGSymmetricMonoidalCategory R C]

variable (C) in
/-- **The closed morphisms of degree zero of a strict dg symmetric monoidal category with unit are
a monoidal category**: the tensor product is the given one, and the associativity and unit
isomorphisms are identities. -/
instance : MonoidalCategory (ZeroCycleCategory C) :=
  letI : MonoidalCategoryStruct (ZeroCycleCategory C) :=
    { tensorObj X Y := ⟨tensorObj X.obj Y.obj⟩
      whiskerLeft X _ _ f := tensorZero (𝟙 X) f
      whiskerRight f Y := tensorZero f (𝟙 Y)
      tensorHom f g := tensorZero f g
      tensorUnit := ⟨unit⟩
      associator X Y Z := eqIso (StrictDGSymmetricMonoidalCategory.tensor_assoc X.obj Y.obj Z.obj)
      leftUnitor X := eqIso (unit_tensor X.obj)
      rightUnitor X := eqIso (tensor_unit X.obj) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => WideSubcategory.hom_ext _ (tensorHom_id X.obj Y.obj))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f g f' g' => WideSubcategory.hom_ext _ (by
      refine (tensorHom_comp f'.hom g.hom f.property.1 g'.property.1).trans ?_
      rw [zero_mul, Int.negOnePow_zero, one_smul]
      rfl))
    (associator_naturality := fun f g h => WideSubcategory.hom_ext _ (by
      have e := associator_naturality f.hom g.hom h.hom
      simp only [StrictDGSymmetricMonoidalCategory.associator_eq] at e
      exact e))
    (leftUnitor_naturality := fun f => WideSubcategory.hom_ext _ (unit_tensorHom f.hom))
    (rightUnitor_naturality := fun f => WideSubcategory.hom_ext _ (tensorHom_unit f.hom))
    (pentagon := fun W X Y Z => WideSubcategory.hom_ext _ (by
      have e := pentagon W.obj X.obj Y.obj Z.obj
      simp only [StrictDGSymmetricMonoidalCategory.associator_eq] at e
      exact e))
    (triangle := fun X Y => WideSubcategory.hom_ext _ (by
      show eqToHom (StrictDGSymmetricMonoidalCategory.tensor_assoc X.obj unit Y.obj) ≫
        tensorHom (𝟙 X.obj) (eqToHom (unit_tensor Y.obj)) =
          tensorHom (eqToHom (tensor_unit X.obj)) (𝟙 Y.obj)
      rw [tensorHom_id_eqToHom, tensorHom_eqToHom_id, eqToHom_trans]))

open MonoidalCategory in
/-- The hexagon identity for the exchange of the closed morphisms of degree zero. -/
theorem exchange_hexagon (X Y Z : ZeroCycleCategory C) :
    (α_ X Y Z).hom ≫ (exchange X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (exchange X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (exchange X Z).hom :=
  WideSubcategory.hom_ext _ (by
    have e := hexagon X.obj Y.obj Z.obj
    simp only [StrictDGSymmetricMonoidalCategory.associator_eq] at e
    exact e)

open MonoidalCategory in
variable (C) in
/-- **The closed morphisms of degree zero of a strict dg symmetric monoidal category with unit are
a symmetric monoidal category**, whose symmetry is the exchange. -/
instance : SymmetricCategory (ZeroCycleCategory C) where
  braiding := exchange
  braiding_naturality_right X Y Z f := WideSubcategory.hom_ext _ (by
    have e := braiding_naturality (id_mem X.obj) f.property.1
    rwa [zero_mul, Int.negOnePow_zero, one_smul] at e)
  braiding_naturality_left {X Y} f Z := WideSubcategory.hom_ext _ (by
    have e := braiding_naturality f.property.1 (id_mem Z.obj)
    rwa [zero_mul, Int.negOnePow_zero, one_smul] at e)
  hexagon_forward := exchange_hexagon
  hexagon_reverse X Y Z := by
    have e : α_ Z X Y ≪≫ exchange Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (exchange Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (exchange Z Y) :=
      Iso.ext (exchange_hexagon Z X Y)
    simpa using congrArg Iso.inv e
  symmetry X Y := WideSubcategory.hom_ext _ (symmetry X.obj Y.obj)

open MonoidalCategory in
/-- The symmetric monoidal structure on the closed morphisms of degree zero, in terms of the given
one: objects, morphisms and the symmetry are tensored and exchanged as they are, and the
associativity and unit isomorphisms are identities. -/
theorem zeroCycle_monoidal (X Y Z : ZeroCycleCategory C) :
    (X ⊗ Y).obj = tensorObj X.obj Y.obj ∧ (𝟙_ (ZeroCycleCategory C)).obj = unit ∧
      (∀ {X' Y' : ZeroCycleCategory C} (f : X ⟶ X') (g : Y ⟶ Y'),
        (f ⊗ₘ g).hom = tensorHom f.hom g.hom) ∧
      (β_ X Y).hom.hom = (braiding X.obj Y.obj).hom ∧
      (α_ X Y Z).hom.hom =
        eqToHom (StrictDGSymmetricMonoidalCategory.tensor_assoc X.obj Y.obj Z.obj) ∧
      (λ_ X).hom.hom = eqToHom (unit_tensor X.obj) ∧
      (ρ_ X).hom.hom = eqToHom (tensor_unit X.obj) :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

end StrictUnitalDGSymmetricMonoidalCategory

namespace DegreeZeroDG

open MonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [SymmetricCategory C]

/-- **A strict symmetric monoidal category is a strict dg symmetric monoidal category with unit**:
if the associativity and unit isomorphisms of a linear symmetric monoidal category are identities,
then it is, in degree zero, a strict dg symmetric monoidal category, with the same tensor product,
unit and symmetry. -/
theorem exists_strictUnital (ha : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ Y ⊗ Z)
    (hα : ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (ha X Y Z))
    (hl : ∀ X : C, 𝟙_ C ⊗ X = X) (hl' : ∀ X : C, (λ_ X).hom = eqToHom (hl X))
    (hr : ∀ X : C, X ⊗ 𝟙_ C = X) (hr' : ∀ X : C, (ρ_ X).hom = eqToHom (hr X)) :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory R (DegreeZeroDG R C),
      S.toDGSymmetricMonoidalCategory =
        (inferInstance : DGSymmetricMonoidalCategory R (DegreeZeroDG R C)) ∧ S.unit = 𝟙_ C := by
  have h₁ {X Y : C} (f : X ⟶ Y) : (𝟙 (𝟙_ C) ⊗ₘ f) ≫ eqToHom (hl Y) = eqToHom (hl X) ≫ f := by
    rw [← hl', ← hl', id_tensorHom, leftUnitor_naturality]
  have h₂ {X Y : C} (f : X ⟶ Y) : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ eqToHom (hr Y) = eqToHom (hr X) ≫ f := by
    rw [← hr', ← hr', MonoidalCategory.tensorHom_id, rightUnitor_naturality]
  have h₃ (X : C) : (β_ X (𝟙_ C)).hom = eqToHom ((hr X).trans (hl X).symm) := by
    have e := braiding_leftUnitor X
    rw [hl', hr', comp_eqToHom_iff, eqToHom_trans] at e
    exact e
  exact ⟨{ toDGSymmetricMonoidalCategory := inferInstance
           tensor_assoc := ha
           associator_eq := hα
           unit := 𝟙_ C
           unit_tensor := hl
           tensor_unit := hr
           unit_tensorHom := h₁
           tensorHom_unit := h₂
           braiding_unit := h₃ }, rfl, rfl⟩

end DegreeZeroDG

end CategoryTheory
