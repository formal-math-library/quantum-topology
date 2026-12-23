import Canon.CategoryTheory.Monoidal.Traced.Cartesian
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.TracedCartesianSanity

open Limits MonoidalCategory CartesianMonoidalCategory

universe v u

section Cartesian

/-- `Set` with the cartesian product and the one-point set is a finite product category.
The chosen product of `X` and `Y` is `X × Y` with the two coordinate projections, the unit is
`PUnit`, and the copy map `lift (𝟙 X) (𝟙 X)` is the diagonal `x ↦ (x, x)`.
Catalogue: qt-def-cartesian-category. -/
theorem types_cartesian (X Y : Type u) :
    (X ⊗ Y) = (X × Y) ∧ 𝟙_ (Type u) = PUnit ∧
      (∀ (x : X) (y : Y), fst X Y (x, y) = x ∧ snd X Y (x, y) = y) ∧
        ∀ x : X, (lift (𝟙 X) (𝟙 X) x : X × X) = (x, x) :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

end Cartesian

section DaggerBiproducts

variable {C : Type u} [Category.{v} C] [DaggerCategory C] [HasZeroMorphisms C]
  (D : DaggerBiproducts C)

/-- The injections of a dagger biproduct are orthogonal isometries: `ι₁† ∘ ι₁ = id`,
`ι₂† ∘ ι₂ = id`, `ι₂† ∘ ι₁ = 0` and `ι₁† ∘ ι₂ = 0`.
Catalogue: qt-def-dagger-biproduct-category. -/
theorem injections_orthogonal_isometries (X Y : C) :
    (D.biprod X Y).bicone.inl ≫ (D.biprod X Y).bicone.inl† = 𝟙 X ∧
      (D.biprod X Y).bicone.inr ≫ (D.biprod X Y).bicone.inr† = 𝟙 Y ∧
        (D.biprod X Y).bicone.inl ≫ (D.biprod X Y).bicone.inr† = 0 ∧
          (D.biprod X Y).bicone.inr ≫ (D.biprod X Y).bicone.inl† = 0 := by
  have h₁ : (D.biprod X Y).bicone.inl† = (D.biprod X Y).bicone.fst := by
    rw [← D.dagger_fst, DaggerCategory.dagger_dagger]
  have h₂ : (D.biprod X Y).bicone.inr† = (D.biprod X Y).bicone.snd := by
    rw [← D.dagger_snd, DaggerCategory.dagger_dagger]
  rw [h₁, h₂]
  exact ⟨BinaryBicone.inl_fst _, BinaryBicone.inr_snd _, BinaryBicone.inl_snd _,
    BinaryBicone.inr_fst _⟩

/-- Selinger's second form of the definition, on the diagonal: the adjoint of the copy map
`Δ_X = ⟨id, id⟩ : X ⟶ X ⊕ X` is the merge map `∇_X = [id, id] : X ⊕ X ⟶ X`, i.e. `Δ_X†` restricts
to the identity along both injections.
Catalogue: qt-def-dagger-biproduct-category. -/
theorem dagger_diag (X : C) (Δ : X ⟶ (D.biprod X X).bicone.pt)
    (h₁ : Δ ≫ (D.biprod X X).bicone.fst = 𝟙 X) (h₂ : Δ ≫ (D.biprod X X).bicone.snd = 𝟙 X) :
    (D.biprod X X).bicone.inl ≫ Δ† = 𝟙 X ∧ (D.biprod X X).bicone.inr ≫ Δ† = 𝟙 X := by
  constructor
  · rw [← D.dagger_fst, ← DaggerCategory.dagger_comp, h₁, DaggerCategory.dagger_id]
  · rw [← D.dagger_snd, ← DaggerCategory.dagger_comp, h₂, DaggerCategory.dagger_id]

end DaggerBiproducts

section DaggerTraced

variable {C : Type u} [Category.{v} C] [DaggerCategory C] [HasZeroMorphisms C]
  [HasFiniteCoproducts C] (T : DaggerTracedBiproducts C)

/-- The dagger trace axiom read backwards: `(Tr^U (g†))† = Tr^U g` for `g : A ⊕ U ⟶ B ⊕ U` on the
chosen dagger biproducts.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
theorem dagger_biprodTrace_dagger {A B U : C} (g : (T.toDaggerBiproducts.biprod A U).bicone.pt ⟶
    (T.toDaggerBiproducts.biprod B U).bicone.pt) :
    (T.toDaggerBiproducts.biprodTrace T.toCoproductTrace g†)† =
      T.toDaggerBiproducts.biprodTrace T.toCoproductTrace g := by
  rw [T.dagger_biprodTrace, DaggerCategory.dagger_dagger]

/-- The trace of a self-adjoint endomorphism of `A ⊕ U` is self-adjoint.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
theorem isSelfAdjointHom_biprodTrace {A U : C} (g : (T.toDaggerBiproducts.biprod A U).bicone.pt ⟶
    (T.toDaggerBiproducts.biprod A U).bicone.pt) (hg : IsSelfAdjointHom g) :
    IsSelfAdjointHom (T.toDaggerBiproducts.biprodTrace T.toCoproductTrace g) := by
  unfold IsSelfAdjointHom at hg ⊢
  rw [T.dagger_biprodTrace, hg]

end DaggerTraced

section PUnitModel

/-- The unique morphism between two objects of the one-object category `PUnit`. -/
def punitHom (X Y : PUnit.{1}) : X ⟶ Y := homOfLE (le_of_eq (Subsingleton.elim _ _))

/-- The dagger on `PUnit` (every hom-set is a singleton). -/
instance : DaggerCategory PUnit.{1} where
  dagger {X Y} _ := punitHom Y X
  dagger_id _ := Subsingleton.elim _ _
  dagger_comp _ _ := Subsingleton.elim _ _
  dagger_dagger _ := Subsingleton.elim _ _

/-- The zero morphisms of `PUnit`. -/
instance : HasZeroMorphisms PUnit.{1} where
  zero X Y := ⟨punitHom X Y⟩
  comp_zero := by intros; exact Subsingleton.elim _ _
  zero_comp := by intros; exact Subsingleton.elim _ _

/-- The biproduct of two objects of `PUnit`. -/
def punitBiprod (X Y : PUnit.{1}) : BinaryBiproductData X Y where
  bicone :=
    { pt := PUnit.unit
      fst := punitHom _ _
      snd := punitHom _ _
      inl := punitHom _ _
      inr := punitHom _ _
      inl_fst := Subsingleton.elim _ _
      inl_snd := Subsingleton.elim _ _
      inr_fst := Subsingleton.elim _ _
      inr_snd := Subsingleton.elim _ _ }
  isBilimit :=
    { isLimit :=
        { lift := fun _ => punitHom _ _
          fac := fun _ _ => Subsingleton.elim _ _
          uniq := fun _ _ _ => Subsingleton.elim _ _ }
      isColimit :=
        { desc := fun _ => punitHom _ _
          fac := fun _ _ => Subsingleton.elim _ _
          uniq := fun _ _ _ => Subsingleton.elim _ _ } }

/-- The dagger biproduct structure on `PUnit`. -/
def punitDaggerBiproducts : DaggerBiproducts PUnit.{1} where
  zero := PUnit.unit
  isZero_zero :=
    ⟨fun _ => ⟨⟨⟨punitHom _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩,
      fun _ => ⟨⟨⟨punitHom _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩
  biprod := punitBiprod
  dagger_fst := by intros; exact Subsingleton.elim _ _
  dagger_snd := by intros; exact Subsingleton.elim _ _

/-- Degenerate case: the one-object category is a dagger biproduct category (the axioms are
consistent, and a zero object is its own biproduct with itself).
Catalogue: qt-def-dagger-biproduct-category. -/
theorem daggerBiproducts_punit_nonempty : Nonempty (DaggerBiproducts PUnit.{1}) :=
  ⟨punitDaggerBiproducts⟩

def punitDaggerTracedBiproducts : DaggerTracedBiproducts PUnit.{1} where
  toDaggerBiproducts := punitDaggerBiproducts
  toCoproductTrace :=
    { trace := fun _ => punitHom _ _
      naturality := by intros; exact Subsingleton.elim _ _
      dinaturality := by intros; exact Subsingleton.elim _ _
      superposing := by intros; exact Subsingleton.elim _ _
      vanishing_unit := by intros; exact Subsingleton.elim _ _
      vanishing_tensor := by intros; exact Subsingleton.elim _ _
      yanking := by intros; exact Subsingleton.elim _ _ }
  dagger_biprodTrace := by intros; exact Subsingleton.elim _ _

/-- Degenerate case: the one-object category is a dagger traced biproduct category.
Catalogue: qt-def-dagger-traced-biproduct-category. -/
theorem daggerTracedBiproducts_punit_nonempty : Nonempty (DaggerTracedBiproducts PUnit.{1}) :=
  ⟨punitDaggerTracedBiproducts⟩

end PUnitModel

end CategoryTheory.TracedCartesianSanity
