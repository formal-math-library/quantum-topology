/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.DrinfeldCenter.Forget

/-!
# The linear structure of the Drinfeld centre

The centre of a linear tensor category is a linear tensor category whose morphisms are added and
multiplied by scalars in the original category (Müger, *From subfactors to categories and topology
II*, Lemma 3.5).  When the category has direct sums, so has its centre, whose additive structure is
then unique; a linear structure for which the tensor product is bilinear is determined by the
scalars in the endomorphisms of the unit object.  So `TensorCat.DrinfeldCenter.IsInherited` is a
condition on these endomorphisms alone.

## Main results

* `Checks.isInherited_iff_smul_id_unit`: the inherited structures are those in which the scalars act
  on the unit object of the centre as they do in the category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.DrinfeldCenter

universe w v u

namespace Checks

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a linear monoidal category the multiples of a morphism are determined by those of the
identity of the unit object. -/
theorem smul_eq_leftUnitor [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {X Y : C} (r : k) (f : X ⟶ Y) :
    r • f = (λ_ X).inv ≫ (r • 𝟙 (𝟙_ C)) ▷ X ≫ (λ_ X).hom ≫ f := by
  rw [MonoidalLinear.smul_whiskerRight]
  simp

/-- The centre of a category with direct sums has one additive structure. -/
theorem subsingleton_preadditive_drinfeldCenter [Preadditive C] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] : Subsingleton (Preadditive (DrinfeldCenter C)) := by
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  have := hasBinaryBiproducts_of_finite_biproducts (DrinfeldCenter C)
  exact subsingleton_preadditive_of_hasBinaryBiproducts

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C]

/-- Let `C` be a linear monoidal category with direct sums, and let its centre have an additive and
a linear structure for which the tensor product is bilinear.  They are inherited from `C` exactly
when every scalar acts on the unit object of the centre as it does on the unit object of `C`. -/
theorem isInherited_iff_smul_id_unit [P : Preadditive (DrinfeldCenter C)]
    [Linear k (DrinfeldCenter C)] [MonoidalPreadditive (DrinfeldCenter C)]
    [MonoidalLinear k (DrinfeldCenter C)] :
    IsInherited k C ↔
      ∀ r : k, (forget C).map (r • 𝟙 (𝟙_ (DrinfeldCenter C))) = r • 𝟙 (𝟙_ C) := by
  obtain rfl : P = instPreadditive := subsingleton_preadditive_drinfeldCenter.elim _ _
  constructor
  · exact fun h r => (h.2 r _).trans (congrArg (r • ·) ((forget C).map_id _))
  · refine fun h => ⟨forget_map_add, fun {X Y} r f => ?_⟩
    rw [smul_eq_leftUnitor r f, smul_eq_leftUnitor r ((forget C).map f), ← h]
    simp only [CategoryTheory.Functor.map_comp, forget_map_leftUnitor_inv, forget_map_whiskerRight,
      forget_map_leftUnitor_hom]
    rfl

end Checks
