import Canon.Lemmas.CategoryTheory.Monoidal.PushCoordinates

/-!
# Maps from the unit are natural

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  The maps
from the unit to an object of `D` are the elements of its fibre at the unit of `U`, naturally and
additively.

## Main results

* `CategoryTheory.unitEquiv_comp`, `CategoryTheory.unitEquiv_add`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U : S} [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U}
  [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

theorem coeff_comp_baseIso {N : D} (v : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map (1 : 𝟙_ S ⟶ U)).obj (E'.obj N)) :
    letI := convolution F E'
    (HasPush.base F E' N).coeff (Category.comp_id _) v ≫ (HasPush.baseIso F E' N).hom =
      unitEquiv F E' N v := by
  rw [HasPush.coeff_comp, HasPush.pushEquiv_baseIso, F.map_idIso, Category.comp_id]

/-- Maps from the unit are natural. -/
theorem unitEquiv_comp {N N' : D} (g : N ⟶ N')
    (v : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map (1 : 𝟙_ S ⟶ U)).obj (E'.obj N)) :
    letI := convolution F E'
    unitEquiv F E' N v ≫ g = unitEquiv F E' N' (v ≫ (F.map 1).map (E'.map g)) := by
  rw [← coeff_comp_baseIso, Category.assoc, HasPush.coeff_comp, HasPush.pushEquiv_comp,
    HasPush.pushEquiv_baseIso, F.idIso_naturality, Functor.map_comp, Category.assoc, F.map_idIso,
    Category.comp_id]

theorem unitEquiv_add [∀ A, Preadditive (𝒜 A)] [Preadditive D]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] {N : D}
    (v v' : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map (1 : 𝟙_ S ⟶ U)).obj (E'.obj N)) :
    unitEquiv F E' N (v + v') = unitEquiv F E' N v + unitEquiv F E' N v' := by
  rw [← coeff_comp_baseIso, HasPush.coeff_add, Preadditive.add_comp, coeff_comp_baseIso,
    coeff_comp_baseIso]

end CategoryTheory

end
