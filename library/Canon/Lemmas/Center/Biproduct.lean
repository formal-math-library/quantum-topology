/-
Finite direct sums and retracts in the Drinfeld centre.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite direct sums and retracts in the Drinfeld centre

## Direct sums

Let `C` be a monoidal preadditive category with additive tensor product and
`F : J → DrinfeldCenter C` a finite family of objects of its Drinfeld centre. If `b` is a
bicone of the underlying objects with `∑ j, b.π j ≫ b.ι j = 𝟙 b.pt` (a direct sum in `C`), then
`b.pt` carries the half-braiding

`β U = ∑ j, b.π j ▷ U ≫ (halfBraiding (F j) U).hom ≫ U ◁ b.ι j`,

the inclusions and projections of `b` are morphisms of the centre, and they form a direct sum
of the family `F` in the centre (`CenterBiproduct.bicone`, `CenterBiproduct.isBilimit`). In
particular the centre has finite biproducts when `C` has them
(`CenterBiproduct.hasFiniteBiproducts`). This is Lemma 3.6 of Müger, *From subfactors to
categories and topology II*.

## Retracts

Let `Y` be an object of the Drinfeld centre of a monoidal category `C`, and let
`v : U ⟶ (forget C).obj Y`, `w : (forget C).obj Y ⟶ U` exhibit `U` as a retract of the
underlying object, `v ≫ w = 𝟙 U`, such that the idempotent `w ≫ v` commutes with the
half-braiding of `Y`. Then `U` carries the half-braiding

`β X = v ▷ X ≫ (halfBraiding Y X).hom ≫ X ◁ w`,

and `v`, `w` are morphisms of the centre (`CenterRetract.pt`, `CenterRetract.incl`,
`CenterRetract.proj`). Hence an idempotent of the centre splits in the centre as soon as its
underlying idempotent splits in `C`, and the centre of an idempotent complete category is
idempotent complete. This is Lemma 3.7 of Müger, *From subfactors to categories and
topology II*.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

noncomputable section

namespace CenterBiproduct

open TensorCat TensorCat.DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {J : Type w} [Fintype J] (F : J → DrinfeldCenter C)
  (b : Bicone fun j => (forget C).obj (F j))

/-- The half-braiding of a direct sum at `U`: the sum of the half-braidings of the summands. -/
def braidingHom (U : C) : b.pt ⊗ U ⟶ U ⊗ b.pt :=
  ∑ j, b.π j ▷ U ≫ (halfBraiding (F j) U).hom ≫ U ◁ b.ι j

/-- The inverse of the half-braiding of a direct sum at `U`. -/
def braidingInv (U : C) : U ⊗ b.pt ⟶ b.pt ⊗ U :=
  ∑ j, U ◁ b.π j ≫ (halfBraiding (F j) U).inv ≫ b.ι j ▷ U

/-- An inclusion followed by the half-braiding of the direct sum. -/
@[reassoc]
theorem ι_braidingHom (j : J) (U : C) :
    b.ι j ▷ U ≫ braidingHom F b U = (halfBraiding (F j) U).hom ≫ U ◁ b.ι j := by
  rw [braidingHom, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← comp_whiskerRight_assoc, bicone_ι_π_self, id_whiskerRight, Category.id_comp]
  · intro l _ hl
    rw [← comp_whiskerRight_assoc, bicone_ι_π_ne b (Ne.symm hl),
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The half-braiding of the direct sum followed by a projection. -/
@[reassoc]
theorem braidingHom_π (j : J) (U : C) :
    braidingHom F b U ≫ U ◁ b.π j = b.π j ▷ U ≫ (halfBraiding (F j) U).hom := by
  rw [braidingHom, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, bicone_ι_π_self,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  · intro l _ hl
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      bicone_ι_π_ne b hl, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- An inclusion followed by the inverse half-braiding of the direct sum. -/
@[reassoc]
theorem ι_braidingInv (j : J) (U : C) :
    U ◁ b.ι j ≫ braidingInv F b U = (halfBraiding (F j) U).inv ≫ b.ι j ▷ U := by
  rw [braidingInv, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, bicone_ι_π_self,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · intro l _ hl
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, bicone_ι_π_ne b (Ne.symm hl),
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)

include hb in
/-- Two morphisms out of `b.pt ⊗ U` that agree on every summand are equal. -/
theorem whiskerRight_hom_ext {U T : C} {f g : b.pt ⊗ U ⟶ T}
    (h : ∀ j, b.ι j ▷ U ≫ f = b.ι j ▷ U ≫ g) : f = g := by
  have key : ∀ f' : b.pt ⊗ U ⟶ T, f' = ∑ j, b.π j ▷ U ≫ b.ι j ▷ U ≫ f' := by
    intro f'
    simp only [← comp_whiskerRight_assoc, ← Preadditive.sum_comp, ← sum_whiskerRight, hb,
      id_whiskerRight, Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

include hb in
/-- The two families of morphisms are inverse to each other, in one order. -/
theorem braidingHom_braidingInv (U : C) : braidingHom F b U ≫ braidingInv F b U = 𝟙 _ := by
  conv_lhs => rw [braidingHom, Preadditive.sum_comp]
  simp only [Category.assoc, ι_braidingInv, Iso.hom_inv_id_assoc]
  simp only [← comp_whiskerRight, ← sum_whiskerRight, hb, id_whiskerRight]

include hb in
/-- The two families of morphisms are inverse to each other, in the other order. -/
theorem braidingInv_braidingHom (U : C) : braidingInv F b U ≫ braidingHom F b U = 𝟙 _ := by
  conv_lhs => rw [braidingInv, Preadditive.sum_comp]
  simp only [Category.assoc, ι_braidingHom, Iso.inv_hom_id_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum, hb,
    MonoidalCategory.whiskerLeft_id]

/-- The half-braiding of a direct sum of objects of the centre (Müger, Lemma 3.6): at `U` it is
`∑ j, b.π j ▷ U ≫ (halfBraiding (F j) U).hom ≫ U ◁ b.ι j`. -/
def halfBraidingPt : HalfBraiding b.pt where
  β U := ⟨braidingHom F b U, braidingInv F b U, braidingHom_braidingInv F b hb U,
    braidingInv_braidingHom F b hb U⟩
  monoidal U U' := by
    refine whiskerRight_hom_ext F b hb fun j => ?_
    have h := halfBraiding_tensor (F j) U U'
    dsimp only
    rw [ι_braidingHom, h]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ι_braidingHom,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ι_braidingHom,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
    simp only [Category.assoc]
  naturality {U U'} f := by
    refine whiskerRight_hom_ext F b hb fun j => ?_
    dsimp only
    rw [ι_braidingHom_assoc, ← whisker_exchange_assoc, ι_braidingHom,
      halfBraiding_naturality_assoc, whisker_exchange]

/-- The direct sum of a family of objects of the centre: the object `b.pt` with the half-braiding
`halfBraidingPt`. -/
def pt : DrinfeldCenter C :=
  mk b.pt (halfBraidingPt F b hb)

/-- The inclusion of a summand, as a morphism of the centre. -/
def ι (j : J) : F j ⟶ pt F b hb :=
  homMk (b.ι j) fun U => ι_braidingHom F b j U

/-- The projection to a summand, as a morphism of the centre. -/
def π (j : J) : pt F b hb ⟶ F j :=
  homMk (b.π j) fun U => (braidingHom_π F b j U).symm

/-- The underlying morphism of the inclusion of a summand. -/
@[simp]
theorem forget_map_ι (j : J) : (forget C).map (ι F b hb j) = b.ι j :=
  rfl

/-- The underlying morphism of the projection to a summand. -/
@[simp]
theorem forget_map_π (j : J) : (forget C).map (π F b hb j) = b.π j :=
  rfl

/-- The bicone of the centre over a direct sum of the underlying objects. -/
def bicone : Bicone F where
  pt := pt F b hb
  π := π F b hb
  ι := ι F b hb
  ι_π j j' := by
    refine hom_ext ?_
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact bicone_ι_π_self b j
    · rw [dif_neg h, forget_map_zero]
      exact bicone_ι_π_ne b h

/-- The bicone of the centre over a direct sum of the underlying objects is a direct sum in the
centre (Müger, Lemma 3.6). -/
noncomputable def isBilimit : (bicone F b hb).IsBilimit :=
  isBilimitOfTotal _ <| hom_ext <| by
    rw [Functor.map_sum]
    exact hb

include hb in
/-- A family of objects of the centre has a direct sum in the centre as soon as the underlying
family has a direct sum `b` in `C`. -/
theorem hasBiproduct : HasBiproduct F :=
  HasBiproduct.mk ⟨bicone F b hb, isBilimit F b hb⟩

/-- The Drinfeld centre has finite biproducts when the underlying category has them. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (DrinfeldCenter C) :=
  ⟨fun _ => ⟨fun F => hasBiproduct F (biproduct.bicone fun j => (forget C).obj (F j))
    (biproduct.total (f := fun j => (forget C).obj (F j)))⟩⟩

end CenterBiproduct

namespace CenterRetract

open TensorCat TensorCat.DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (Y : DrinfeldCenter C) {U : C} (v : U ⟶ (forget C).obj Y) (w : (forget C).obj Y ⟶ U)

/-- The half-braiding of a retract at `X`. -/
def braidingHom (X : C) : U ⊗ X ⟶ X ⊗ U :=
  v ▷ X ≫ (halfBraiding Y X).hom ≫ X ◁ w

/-- The inverse of the half-braiding of a retract at `X`. -/
def braidingInv (X : C) : X ⊗ U ⟶ U ⊗ X :=
  X ◁ v ≫ (halfBraiding Y X).inv ≫ w ▷ X

variable (hvw : v ≫ w = 𝟙 U)
  (hcomm : ∀ X : C, (w ≫ v) ▷ X ≫ (halfBraiding Y X).hom =
    (halfBraiding Y X).hom ≫ X ◁ (w ≫ v))

include hvw hcomm in
/-- The inclusion of a retract commutes with the half-braidings. -/
@[reassoc]
theorem whiskerRight_comp_halfBraiding (X : C) :
    v ▷ X ≫ (halfBraiding Y X).hom = braidingHom Y v w X ≫ X ◁ v := by
  have h : v ≫ w ≫ v = v := by rw [reassoc_of% hvw]
  rw [braidingHom, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← hcomm X, ← comp_whiskerRight_assoc, h]

include hvw hcomm in
/-- The projection to a retract commutes with the half-braidings. -/
@[reassoc]
theorem whiskerRight_comp_braidingHom (X : C) :
    w ▷ X ≫ braidingHom Y v w X = (halfBraiding Y X).hom ≫ X ◁ w := by
  have h : (w ≫ v) ≫ w = w := by rw [Category.assoc, hvw, Category.comp_id]
  rw [braidingHom, ← comp_whiskerRight_assoc, reassoc_of% hcomm X,
    ← MonoidalCategory.whiskerLeft_comp, h]

include hvw hcomm in
/-- The two families of morphisms are inverse to each other, in one order. -/
theorem braidingHom_braidingInv (X : C) :
    braidingHom Y v w X ≫ braidingInv Y v w X = 𝟙 _ := by
  rw [braidingInv, ← whiskerRight_comp_halfBraiding_assoc Y v w hvw hcomm,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, hvw, id_whiskerRight]

include hvw hcomm in
/-- The two families of morphisms are inverse to each other, in the other order. -/
theorem braidingInv_braidingHom (X : C) :
    braidingInv Y v w X ≫ braidingHom Y v w X = 𝟙 _ := by
  rw [braidingInv, Category.assoc, Category.assoc,
    whiskerRight_comp_braidingHom Y v w hvw hcomm, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, hvw, MonoidalCategory.whiskerLeft_id]

/-- The half-braiding of a retract of an object of the centre along an idempotent that commutes
with the half-braiding (Müger, Lemma 3.7): at `X` it is
`v ▷ X ≫ (halfBraiding Y X).hom ≫ X ◁ w`. -/
def halfBraidingPt : HalfBraiding U where
  β X := ⟨braidingHom Y v w X, braidingInv Y v w X, braidingHom_braidingInv Y v w hvw hcomm X,
    braidingInv_braidingHom Y v w hvw hcomm X⟩
  monoidal X X' := by
    dsimp only
    have h₁ : braidingHom Y v w (X ⊗ X') =
        v ▷ (X ⊗ X') ≫ (halfBraiding Y (X ⊗ X')).hom ≫ (X ⊗ X') ◁ w := rfl
    rw [h₁, halfBraiding_tensor]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_right, associator_inv_naturality_left_assoc]
    congr 1
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      ← whiskerRight_comp_braidingHom Y v w hvw hcomm X',
      MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
    rfl
  naturality {X X'} f := by
    dsimp only
    rw [braidingHom, braidingHom, whisker_exchange_assoc, halfBraiding_naturality_assoc,
      Category.assoc, Category.assoc, ← whisker_exchange]

/-- A retract of an object of the centre along an idempotent that commutes with the
half-braiding, as an object of the centre. -/
def pt : DrinfeldCenter C :=
  mk U (halfBraidingPt Y v w hvw hcomm)

/-- The inclusion of a retract, as a morphism of the centre. -/
def incl : pt Y v w hvw hcomm ⟶ Y :=
  homMk v fun X => whiskerRight_comp_halfBraiding Y v w hvw hcomm X

/-- The projection to a retract, as a morphism of the centre. -/
def proj : Y ⟶ pt Y v w hvw hcomm :=
  homMk w fun X => whiskerRight_comp_braidingHom Y v w hvw hcomm X

/-- The underlying morphism of the inclusion of a retract. -/
@[simp]
theorem forget_map_incl : (forget C).map (incl Y v w hvw hcomm) = v :=
  rfl

/-- The underlying morphism of the projection to a retract. -/
@[simp]
theorem forget_map_proj : (forget C).map (proj Y v w hvw hcomm) = w :=
  rfl

/-- The inclusion of a retract followed by the projection is the identity, in the centre. -/
theorem incl_proj : incl Y v w hvw hcomm ≫ proj Y v w hvw hcomm = 𝟙 _ :=
  hom_ext hvw

/-- An idempotent of the centre splits in the centre as soon as its underlying idempotent
splits in `C`. -/
theorem exists_splitting (p : Y ⟶ Y) (hsplit : ∃ (U : C) (v : U ⟶ (forget C).obj Y)
    (w : (forget C).obj Y ⟶ U), v ≫ w = 𝟙 U ∧ w ≫ v = (forget C).map p) :
    ∃ (Z : DrinfeldCenter C) (i : Z ⟶ Y) (e : Y ⟶ Z), i ≫ e = 𝟙 Z ∧ e ≫ i = p := by
  obtain ⟨U, v, w, hvw, hwv⟩ := hsplit
  have hcomm : ∀ X : C, (w ≫ v) ▷ X ≫ (halfBraiding Y X).hom =
      (halfBraiding Y X).hom ≫ X ◁ (w ≫ v) := by
    intro X
    rw [hwv]
    exact halfBraiding_comm p X
  exact ⟨pt Y v w hvw hcomm, incl Y v w hvw hcomm, proj Y v w hvw hcomm,
    incl_proj Y v w hvw hcomm, hom_ext hwv⟩

/-- The Drinfeld centre of an idempotent complete monoidal category is idempotent complete. -/
theorem isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (DrinfeldCenter C) :=
  ⟨fun Y p hp => exists_splitting Y p <|
    IsIdempotentComplete.idempotents_split ((forget C).obj Y) ((forget C).map p)
      (by rw [← Functor.map_comp, hp])⟩

end CenterRetract
