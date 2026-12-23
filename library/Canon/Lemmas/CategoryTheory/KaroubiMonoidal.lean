import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The Karoubi envelope of a monoidal category

The Karoubi envelope `Karoubi C` of a monoidal category `C` is monoidal: the tensor product of
`(X, p)` and `(Y, q)` is `(X ⊗ Y, p ⊗ q)`, the unit is the unit of `C` with its identity, and the
associator and the unitors are those of `C` cut down by the idempotents.

## Main definitions and results

* `CategoryTheory.Idempotents.Karoubi.monoidalCategory`: the monoidal structure. It is a
  definition, made an instance by `attribute [local instance]` in the files that use it, so that
  importing this file does not change what Mathlib's `Karoubi C` carries.
* `CategoryTheory.Idempotents.Karoubi.toKaroubiMonoidalB`: the embedding `toKaroubi C` is
  monoidal, with identities as structure morphisms.
* `CategoryTheory.Idempotents.Karoubi.monoidalPreadditiveB`,
  `CategoryTheory.Idempotents.Karoubi.monoidalLinear`: the tensor product of the envelope is
  additive, and linear, in each variable when that of `C` is.
* `CategoryTheory.Idempotents.Karoubi.centerObj`: an object of the Drinfeld centre of `C` gives an
  object of the Drinfeld centre of the envelope.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of two objects of the Karoubi envelope: the tensor product of the
underlying objects with the tensor product of the idempotents. -/
@[simps]
def tensorObj (P Q : Karoubi C) : Karoubi C where
  X := P.X ⊗ Q.X
  p := P.p ⊗ₘ Q.p
  idem := by rw [tensorHom_comp_tensorHom, P.idem, Q.idem]

/-- The tensor product of two morphisms of the Karoubi envelope. -/
@[simps]
def tensorHom {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorObj P Q ⟶ tensorObj P' Q' where
  f := f.f ⊗ₘ g.f
  comm := by
    change (P.p ⊗ₘ Q.p) ≫ (f.f ⊗ₘ g.f) ≫ (P'.p ⊗ₘ Q'.p) = f.f ⊗ₘ g.f
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.comm, g.comm]

/-- The associator of the Karoubi envelope. -/
@[simps]
def associator (P Q R : Karoubi C) :
    tensorObj (tensorObj P Q) R ≅ tensorObj P (tensorObj Q R) where
  hom :=
    { f := ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom
      comm := by
        change ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) ≫
          (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) = ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom
        simp only [Category.assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, idem] }
  inv :=
    { f := (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv
      comm := by
        change (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ ((P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv) ≫
          ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) = (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv
        simp only [Category.assoc, ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, idem] }
  hom_inv_id := by
    apply Hom.ext
    change (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) ≫
      (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv = (P.p ⊗ₘ Q.p) ⊗ₘ R.p
    simp only [Category.assoc, ← associator_naturality_assoc, tensorHom_comp_tensorHom, idem,
      Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply Hom.ext
    change ((P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv) ≫
      ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom = P.p ⊗ₘ (Q.p ⊗ₘ R.p)
    simp only [Category.assoc, ← associator_inv_naturality_assoc, tensorHom_comp_tensorHom, idem,
      Iso.inv_hom_id, Category.comp_id]

/-- The left unitor of the Karoubi envelope. -/
@[simps]
def leftUnitor (P : Karoubi C) : tensorObj ((toKaroubi C).obj (𝟙_ C)) P ≅ P where
  hom :=
    { f := (𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom
      comm := by
        change (𝟙 (𝟙_ C) ⊗ₘ P.p) ≫ ((𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom) ≫ P.p =
          (𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom
        simp }
  inv :=
    { f := P.p ≫ (λ_ P.X).inv
      comm := by
        change P.p ≫ (P.p ≫ (λ_ P.X).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ P.p) = P.p ≫ (λ_ P.X).inv
        simp }
  hom_inv_id := by
    apply Hom.ext
    change ((𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom) ≫ P.p ≫ (λ_ P.X).inv = 𝟙 (𝟙_ C) ⊗ₘ P.p
    simp
  inv_hom_id := by
    apply Hom.ext
    change (P.p ≫ (λ_ P.X).inv) ≫ (𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom = P.p
    simp

/-- The right unitor of the Karoubi envelope. -/
@[simps]
def rightUnitor (P : Karoubi C) : tensorObj P ((toKaroubi C).obj (𝟙_ C)) ≅ P where
  hom :=
    { f := (P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom
      comm := by
        change (P.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom) ≫ P.p =
          (P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom
        simp }
  inv :=
    { f := P.p ≫ (ρ_ P.X).inv
      comm := by
        change P.p ≫ (P.p ≫ (ρ_ P.X).inv) ≫ (P.p ⊗ₘ 𝟙 (𝟙_ C)) = P.p ≫ (ρ_ P.X).inv
        simp }
  hom_inv_id := by
    apply Hom.ext
    change ((P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom) ≫ P.p ≫ (ρ_ P.X).inv = P.p ⊗ₘ 𝟙 (𝟙_ C)
    simp
  inv_hom_id := by
    apply Hom.ext
    change (P.p ≫ (ρ_ P.X).inv) ≫ (P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom = P.p
    simp

/-- The tensor product, the unit object and the structure isomorphisms of the Karoubi
envelope of a monoidal category. It is a definition and not an instance, as `Karoubi.linear`:
a file that works in the envelope declares the instance for itself. -/
@[instance_reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct (Karoubi C) where
  tensorObj := tensorObj
  whiskerLeft P _ _ f := tensorHom (𝟙 P) f
  whiskerRight f Q := tensorHom f (𝟙 Q)
  tensorHom := tensorHom
  tensorUnit := (toKaroubi C).obj (𝟙_ C)
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

attribute [local instance] monoidalCategoryStruct

@[simp] theorem tensorObj_X' (P Q : Karoubi C) : (P ⊗ Q).X = P.X ⊗ Q.X := rfl
@[simp] theorem tensorObj_p' (P Q : Karoubi C) : (P ⊗ Q).p = P.p ⊗ₘ Q.p := rfl
@[simp] theorem tensorHom_f' {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f := rfl
@[simp] theorem whiskerLeft_f (P : Karoubi C) {Q Q' : Karoubi C} (g : Q ⟶ Q') :
    (P ◁ g).f = P.p ⊗ₘ g.f := rfl
@[simp] theorem whiskerRight_f {P P' : Karoubi C} (f : P ⟶ P') (Q : Karoubi C) :
    (f ▷ Q).f = f.f ⊗ₘ Q.p := rfl
@[simp] theorem tensorUnit_X : (𝟙_ (Karoubi C)).X = 𝟙_ C := rfl
@[simp] theorem tensorUnit_p : (𝟙_ (Karoubi C)).p = 𝟙 (𝟙_ C) := rfl
@[simp] theorem associator_hom_f' (P Q R : Karoubi C) :
    (α_ P Q R).hom.f = ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom := rfl
@[simp] theorem associator_inv_f' (P Q R : Karoubi C) :
    (α_ P Q R).inv.f = (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv := rfl
@[simp] theorem leftUnitor_hom_f' (P : Karoubi C) :
    (λ_ P).hom.f = (𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom := rfl
@[simp] theorem leftUnitor_inv_f' (P : Karoubi C) :
    (λ_ P).inv.f = P.p ≫ (λ_ P.X).inv := rfl
@[simp] theorem rightUnitor_hom_f' (P : Karoubi C) :
    (ρ_ P).hom.f = (P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom := rfl
@[simp] theorem rightUnitor_inv_f' (P : Karoubi C) :
    (ρ_ P).inv.f = P.p ≫ (ρ_ P.X).inv := rfl

/-- The Karoubi envelope of a monoidal category is a monoidal category. It is a definition and
not an instance, as `monoidalCategoryStruct`. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory (Karoubi C) where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    apply Hom.ext
    change f.f ⊗ₘ g.f = (f.f ⊗ₘ X₂.p) ≫ (Y₁.p ⊗ₘ g.f)
    rw [tensorHom_comp_tensorHom, comp_p, p_comp]
  id_tensorHom_id X₁ X₂ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := rfl
  id_whiskerRight X Y := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply Hom.ext
    change ((f₁.f ⊗ₘ f₂.f) ⊗ₘ f₃.f) ≫ ((Y₁.p ⊗ₘ Y₂.p) ⊗ₘ Y₃.p) ≫ (α_ Y₁.X Y₂.X Y₃.X).hom =
      (((X₁.p ⊗ₘ X₂.p) ⊗ₘ X₃.p) ≫ (α_ X₁.X X₂.X X₃.X).hom) ≫ (f₁.f ⊗ₘ (f₂.f ⊗ₘ f₃.f))
    simp only [Category.assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, comp_p, p_comp]
  leftUnitor_naturality {X Y} f := by
    apply Hom.ext
    change (𝟙 (𝟙_ C) ⊗ₘ f.f) ≫ (𝟙_ C ◁ Y.p) ≫ (λ_ Y.X).hom =
      ((𝟙_ C ◁ X.p) ≫ (λ_ X.X).hom) ≫ f.f
    simp
  rightUnitor_naturality {X Y} f := by
    apply Hom.ext
    change (f.f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (Y.p ▷ 𝟙_ C) ≫ (ρ_ Y.X).hom =
      ((X.p ▷ 𝟙_ C) ≫ (ρ_ X.X).hom) ≫ f.f
    simp
  pentagon W X Y Z := by
    apply Hom.ext
    change ((((W.p ⊗ₘ X.p) ⊗ₘ Y.p) ≫ (α_ W.X X.X Y.X).hom) ⊗ₘ Z.p) ≫
        (((W.p ⊗ₘ (X.p ⊗ₘ Y.p)) ⊗ₘ Z.p) ≫ (α_ W.X (X.X ⊗ Y.X) Z.X).hom) ≫
          (W.p ⊗ₘ (((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ X.X Y.X Z.X).hom)) =
      ((((W.p ⊗ₘ X.p) ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ (W.X ⊗ X.X) Y.X Z.X).hom) ≫
        (((W.p ⊗ₘ X.p) ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (α_ W.X X.X (Y.X ⊗ Z.X)).hom)
    rw [← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc, ← associator_naturality, ← associator_naturality_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, idem]
    rw [← tensorHom_comp_whiskerRight, Category.assoc, pentagon]
  triangle X Y := by
    apply Hom.ext
    change (((X.p ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ Y.p) ≫ (α_ X.X (𝟙_ C) Y.X).hom) ≫
        (X.p ⊗ₘ ((𝟙_ C ◁ Y.p) ≫ (λ_ Y.X).hom)) =
      ((X.p ▷ 𝟙_ C) ≫ (ρ_ X.X).hom) ⊗ₘ Y.p
    rw [← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight, ← id_tensorHom (𝟙_ C) Y.p,
      ← tensorHom_id X.p (𝟙_ C)]
    simp only [Category.assoc, ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, idem, Category.comp_id]
    rw [triangle]

attribute [local instance] monoidalCategory

/-- The embedding into the Karoubi envelope is monoidal, with identity structure morphisms. -/
instance toKaroubiMonoidalB : (toKaroubi C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y =>
        { hom := ⟨𝟙 (X ⊗ Y), by
            change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)
            simp⟩
          inv := ⟨𝟙 (X ⊗ Y), by
            change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y)
            simp⟩
          hom_inv_id := by
            apply Hom.ext
            change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 X ⊗ₘ 𝟙 Y
            simp
          inv_hom_id := by
            apply Hom.ext
            change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)
            simp }
      μIso_hom_natural_left := fun {X Y} f X' => by
        apply Hom.ext
        change (f ⊗ₘ 𝟙 X') ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ (f ▷ X')
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        apply Hom.ext
        change (𝟙 X' ⊗ₘ f) ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ (X' ◁ f)
        simp
      associativity := fun X Y Z => by
        apply Hom.ext
        change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ X Y Z).hom) ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ 𝟙 (X ⊗ (Y ⊗ Z))
        simp
      left_unitality := fun X => by
        apply Hom.ext
        change (𝟙_ C ◁ 𝟙 X) ≫ (λ_ X).hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        apply Hom.ext
        change (𝟙 X ▷ 𝟙_ C) ≫ (ρ_ X).hom = (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
        simp }

/-- The tensorator of the embedding into the Karoubi envelope is the identity. -/
theorem toKaroubi_μ_f (X Y : C) : (Functor.LaxMonoidal.μ (toKaroubi C) X Y).f = 𝟙 (X ⊗ Y) :=
  rfl

/-- The unit morphism of the embedding into the Karoubi envelope is the identity. -/
theorem toKaroubi_ε_f : (Functor.LaxMonoidal.ε (toKaroubi C)).f = 𝟙 (𝟙_ C) :=
  rfl

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The tensor product of the Karoubi envelope is additive in each variable when that of the
category is. -/
instance monoidalPreadditiveB : MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero {X Y Z} := by
    apply Hom.ext
    change X.p ⊗ₘ (0 : Y.X ⟶ Z.X) = 0
    exact MonoidalPreadditive.tensor_zero _
  zero_whiskerRight {X Y Z} := by
    apply Hom.ext
    change (0 : Y.X ⟶ Z.X) ⊗ₘ X.p = 0
    exact MonoidalPreadditive.zero_tensor _
  whiskerLeft_add {X Y Z} f g := by
    apply Hom.ext
    change X.p ⊗ₘ (f.f + g.f) = X.p ⊗ₘ f.f + X.p ⊗ₘ g.f
    exact MonoidalPreadditive.tensor_add _ _ _
  add_whiskerRight {X Y Z} f g := by
    apply Hom.ext
    change (f.f + g.f) ⊗ₘ X.p = f.f ⊗ₘ X.p + g.f ⊗ₘ X.p
    exact MonoidalPreadditive.add_tensor _ _ _

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The tensor product of the Karoubi envelope is linear in each variable when that of the
category is, for the linear structure `Karoubi.linear`. -/
theorem monoidalLinear :
    letI : Linear k (Karoubi C) := Karoubi.linear k
    MonoidalLinear k (Karoubi C) :=
  letI : Linear k (Karoubi C) := Karoubi.linear k
  { whiskerLeft_smul := fun X {Y Z} r f => by
      apply Hom.ext
      change X.p ⊗ₘ (r • f.f) = r • (X.p ⊗ₘ f.f)
      simp [tensorHom_def]
    smul_whiskerRight := fun r {Y Z} f X => by
      apply Hom.ext
      change (r • f.f) ⊗ₘ X.p = r • (f.f ⊗ₘ X.p)
      simp [tensorHom_def] }

end Linear

/-- The inverses of the components of a half-braiding are natural. -/
theorem _root_.CategoryTheory.HalfBraiding.inv_naturality {X : C} (b : HalfBraiding X)
    {U U' : C} (f : U ⟶ U') : (b.β U).inv ≫ (X ◁ f) = (f ▷ X) ≫ (b.β U').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, b.naturality]

/-- The object of the centre of the Karoubi envelope given by an object of the centre:
the half-braiding at `(W, p)` is the half-braiding at `W` cut down by `p`. -/
def centerObj (T : Center C) : Center (Karoubi C) :=
  ⟨(toKaroubi C).obj T.1,
    { β := fun P =>
        { hom := ⟨(T.1 ◁ P.p) ≫ (T.2.β P.X).hom, by
            change (𝟙 T.1 ⊗ₘ P.p) ≫ ((T.1 ◁ P.p) ≫ (T.2.β P.X).hom) ≫ (P.p ⊗ₘ 𝟙 T.1) =
              (T.1 ◁ P.p) ≫ (T.2.β P.X).hom
            rw [id_tensorHom, tensorHom_id, Category.assoc, ← T.2.naturality,
              ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, idem, idem]⟩
          inv := ⟨(P.p ▷ T.1) ≫ (T.2.β P.X).inv, by
            change (P.p ⊗ₘ 𝟙 T.1) ≫ ((P.p ▷ T.1) ≫ (T.2.β P.X).inv) ≫ (𝟙 T.1 ⊗ₘ P.p) =
              (P.p ▷ T.1) ≫ (T.2.β P.X).inv
            rw [id_tensorHom, tensorHom_id, Category.assoc, T.2.inv_naturality,
              ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, idem, idem]⟩
          hom_inv_id := by
            apply Hom.ext
            change ((T.1 ◁ P.p) ≫ (T.2.β P.X).hom) ≫ (P.p ▷ T.1) ≫ (T.2.β P.X).inv =
              𝟙 T.1 ⊗ₘ P.p
            rw [id_tensorHom, Category.assoc, ← T.2.naturality_assoc, Iso.hom_inv_id,
              Category.comp_id, ← whiskerLeft_comp, idem]
          inv_hom_id := by
            apply Hom.ext
            change ((P.p ▷ T.1) ≫ (T.2.β P.X).inv) ≫ (T.1 ◁ P.p) ≫ (T.2.β P.X).hom =
              P.p ⊗ₘ 𝟙 T.1
            rw [tensorHom_id, Category.assoc, T.2.naturality, Iso.inv_hom_id_assoc,
              ← comp_whiskerRight, idem] }
      monoidal := fun U U' => by
        apply Hom.ext
        change (T.1 ◁ (U.p ⊗ₘ U'.p)) ≫ (T.2.β (U.X ⊗ U'.X)).hom =
          ((𝟙 T.1 ⊗ₘ (U.p ⊗ₘ U'.p)) ≫ (α_ T.1 U.X U'.X).inv) ≫
            (((T.1 ◁ U.p) ≫ (T.2.β U.X).hom) ⊗ₘ U'.p) ≫
              (((U.p ⊗ₘ 𝟙 T.1) ⊗ₘ U'.p) ≫ (α_ U.X T.1 U'.X).hom) ≫
                (U.p ⊗ₘ ((T.1 ◁ U'.p) ≫ (T.2.β U'.X).hom)) ≫
                  ((U.p ⊗ₘ (U'.p ⊗ₘ 𝟙 T.1)) ≫ (α_ U.X U'.X T.1).inv)
        have h₁ : ((T.2.β U.X).hom ▷ U'.X) ≫ ((U.p ⊗ₘ 𝟙 T.1) ⊗ₘ U'.p) =
            ((𝟙 T.1 ⊗ₘ U.p) ⊗ₘ U'.p) ≫ ((T.2.β U.X).hom ▷ U'.X) := by
          rw [whiskerRight_comp_tensorHom, tensorHom_id, ← T.2.naturality, ← id_tensorHom,
            ← tensorHom_comp_whiskerRight]
        have h₂ : (U.X ◁ (T.2.β U'.X).hom) ≫ (U.p ⊗ₘ (U'.p ⊗ₘ 𝟙 T.1)) =
            (U.p ⊗ₘ (𝟙 T.1 ⊗ₘ U'.p)) ≫ (U.X ◁ (T.2.β U'.X).hom) := by
          rw [whiskerLeft_comp_tensorHom, tensorHom_id, ← T.2.naturality, ← id_tensorHom,
            ← tensorHom_comp_whiskerLeft]
        rw [T.2.monoidal, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft,
          ← id_tensorHom T.1 U.p, ← id_tensorHom T.1 U'.p, ← id_tensorHom T.1 (U.p ⊗ₘ U'.p)]
        simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, ← associator_naturality_assoc,
          ← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, idem, Category.comp_id]
      naturality := fun {U U'} f => by
        apply Hom.ext
        change (𝟙 T.1 ⊗ₘ f.f) ≫ ((T.1 ◁ U'.p) ≫ (T.2.β U'.X).hom) =
          ((T.1 ◁ U.p) ≫ (T.2.β U.X).hom) ≫ (f.f ⊗ₘ 𝟙 T.1)
        rw [id_tensorHom, tensorHom_id, ← whiskerLeft_comp_assoc, comp_p, Category.assoc,
          ← T.2.naturality, ← whiskerLeft_comp_assoc, p_comp] }⟩

@[simp] theorem centerObj_fst (T : Center C) : (centerObj T).1 = (toKaroubi C).obj T.1 := rfl

theorem centerObj_β_hom_f (T : Center C) (P : Karoubi C) :
    ((centerObj T).2.β P).hom.f = (T.1 ◁ P.p) ≫ (T.2.β P.X).hom := rfl

end CategoryTheory.Idempotents.Karoubi
