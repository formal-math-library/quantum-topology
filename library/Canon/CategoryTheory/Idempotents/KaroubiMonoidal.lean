import Canon.CategoryTheory.Bicategory.Linear.Completion
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

universe v u

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory.Idempotents

namespace Karoubi

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- The tensor structure on the Karoubi envelope of a monoidal category `M`:
`(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`, unit `(𝟙_ M, 𝟙)`, whiskers `p ⊗ ψ` and `φ ⊗ q`, and the
associator and unitors of `M` composed with the idempotents. It is obtained as the endomorphism
monoidal category of the single object of the local Karoubi envelope of `M`.

This is an instance in this file only (`attribute [local instance]` elsewhere). `Karoubi M` is
Mathlib's type, and Mathlib declares no tensor structure on it.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
noncomputable local instance monoidalCategory : MonoidalCategory (Karoubi M) :=
  inferInstanceAs (MonoidalCategory
    (EndMonoidal (show LocalIdempotentCompletion (MonoidalSingleObj M) from MonoidalSingleObj.star M)))

variable {M}

/-- The object of `P ⊗ Q` is `P.X ⊗ Q.X`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem tensorObj_X (P Q : Karoubi M) : (P ⊗ Q).X = P.X ⊗ Q.X := rfl

/-- The idempotent of `P ⊗ Q` is `P.p ⊗ Q.p`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem tensorObj_p (P Q : Karoubi M) : (P ⊗ Q).p = P.p ⊗ₘ Q.p :=
  (MonoidalCategory.tensorHom_def _ _).symm

/-- The unit of `Karoubi M` is `(𝟙_ M, 𝟙)`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
theorem tensorUnit_eq : 𝟙_ (Karoubi M) = (toKaroubi M).obj (𝟙_ M) := rfl

/-- The component of the left whiskering `P ◁ ψ` is `P.p ⊗ ψ.f`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem whiskerLeft_f (P : Karoubi M) {Q Q' : Karoubi M} (ψ : Q ⟶ Q') :
    (P ◁ ψ).f = P.p ⊗ₘ ψ.f := (MonoidalCategory.tensorHom_def _ _).symm

/-- The component of the right whiskering `φ ▷ Q` is `φ.f ⊗ Q.p`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem whiskerRight_f {P P' : Karoubi M} (φ : P ⟶ P') (Q : Karoubi M) :
    (φ ▷ Q).f = φ.f ⊗ₘ Q.p := (MonoidalCategory.tensorHom_def _ _).symm

/-- The component of the associator of `Karoubi M`: the associator of `M` after `(p ⊗ q) ⊗ r`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
theorem associator_hom_f (P Q R : Karoubi M) :
    (α_ P Q R).hom.f = ((P ⊗ Q).p ▷ R.X ≫ (P.X ⊗ Q.X) ◁ R.p) ≫ (α_ P.X Q.X R.X).hom := rfl

/-- The component of the inverse associator of `Karoubi M`: the inverse associator of `M` after
`p ⊗ (q ⊗ r)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
theorem associator_inv_f (P Q R : Karoubi M) :
    (α_ P Q R).inv.f = (P.p ▷ (Q.X ⊗ R.X) ≫ P.X ◁ (Q ⊗ R).p) ≫ (α_ P.X Q.X R.X).inv := rfl

/-- The component of the left unitor of `Karoubi M`: the left unitor of `M` followed by `p`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem leftUnitor_hom_f (P : Karoubi M) : (λ_ P).hom.f = (λ_ P.X).hom ≫ P.p := rfl

/-- The component of the right unitor of `Karoubi M`: the right unitor of `M` followed by `p`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
@[simp]
theorem rightUnitor_hom_f (P : Karoubi M) : (ρ_ P).hom.f = (ρ_ P.X).hom ≫ P.p := rfl

variable (M)

/-- The tensor product of the Karoubi envelope of a monoidal preadditive category is additive in
each variable: `P ◁ (f + g) = P ◁ f + P ◁ g` and `(f + g) ▷ Q = f ▷ Q + g ▷ Q`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
instance monoidalPreadditive [Preadditive M] [MonoidalPreadditive M] :
    MonoidalPreadditive (Karoubi M) where
  whiskerLeft_zero := by
    intros; ext; exact hcomp₂_zero (B := MonoidalSingleObj M) _
  zero_whiskerRight := by
    intros; ext; exact zero_hcomp₂ (B := MonoidalSingleObj M) _
  whiskerLeft_add {P Q _} f g := by
    ext
    change P.p ▷ Q.X ≫ P.X ◁ (f.f + g.f) = P.p ▷ Q.X ≫ P.X ◁ f.f + P.p ▷ Q.X ≫ P.X ◁ g.f
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  add_whiskerRight {Q _ P'} f g := by
    ext
    change (f.f + g.f) ▷ Q.X ≫ P'.X ◁ Q.p = f.f ▷ Q.X ≫ P'.X ◁ Q.p + g.f ▷ Q.X ≫ P'.X ◁ Q.p
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

/-- The Karoubi envelope of an `R`-linear category is `R`-linear hom-wise: `r • f` has component
`r • f.f`. Mathlib has no such instance; it carries the same data as the scoped instances of
other modules of this library. Scoped (`open scoped CategoryTheory.Idempotents.Karoubi`): at
`R = ℤ` and `R = ℕ` it is not definitionally equal to Mathlib's global
`Linear.preadditiveIntLinear` / `Linear.preadditiveNatLinear` on `Karoubi M`, so it must not be
global; do not open the scope at those rings.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, unnumbered (the category only; the linear structure is
unsourced).
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
scoped instance linearHomwise (R : Type*) [Semiring R] [Preadditive M] [Linear R M] :
    Linear R (Karoubi M) where
  homModule P Q :=
    letI : SMul R (P ⟶ Q) := ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul,
      f.comm]⟩⟩
    Function.Injective.module R (Karoubi.inclusionHom P Q) (fun f g h => Karoubi.hom_ext _ _ h)
      fun _ _ => rfl
  smul_comp _ _ _ r f g := Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Karoubi.hom_ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

/-- The tensor product of the Karoubi envelope of a monoidal `R`-linear category with
`R`-bilinear tensor product is `R`-bilinear, for the scoped hom-wise linear structure
`linearHomwise`; scoped with it.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
scoped instance monoidalLinear (R : Type*) [Semiring R] [Preadditive M] [Linear R M]
    [MonoidalPreadditive M] [MonoidalLinear R M] : MonoidalLinear R (Karoubi M) where
  whiskerLeft_smul P Q _ r ψ := by
    ext
    change P.p ▷ Q.X ≫ P.X ◁ (r • ψ.f) = r • (P.p ▷ Q.X ≫ P.X ◁ ψ.f)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  smul_whiskerRight r P _ φ Q := by
    ext
    change (r • φ.f) ▷ Q.X ≫ _ ◁ Q.p = r • (φ.f ▷ Q.X ≫ _ ◁ Q.p)
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The embedding `toKaroubi M : M ⥤ Karoubi M`, `X ↦ (X, 𝟙)`, is strong monoidal: the unit map
`𝟙_ (Karoubi M) ≅ [𝟙_ M]` and the tensorator `[X] ⊗ [Y] ≅ [X ⊗ Y]` have identity components.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2.
Catalogue: qt-con-tensor-structure-on-the-karoubi-envelope. -/
noncomputable instance toKaroubiMonoidal : (toKaroubi M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso X Y :=
      { hom := ⟨𝟙 (X ⊗ Y), by
          change (𝟙 X ▷ Y ≫ X ◁ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)
          simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
            Category.comp_id]⟩
        inv := ⟨𝟙 (X ⊗ Y), by
          change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ≫ (𝟙 X ▷ Y ≫ X ◁ 𝟙 Y) = 𝟙 (X ⊗ Y)
          simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
            Category.comp_id]⟩
        hom_inv_id := by
          ext; change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 X ▷ Y ≫ X ◁ 𝟙 Y
          simp only [Category.comp_id, MonoidalCategory.id_whiskerRight,
            MonoidalCategory.whiskerLeft_id]
        inv_hom_id := by ext; exact Category.comp_id _ }
    μIso_hom_natural_left {X Y} f X' := by
      ext; change (f ▷ X' ≫ Y ◁ 𝟙 X') ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X'
      simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    μIso_hom_natural_right {X Y} X' f := by
      ext; change (𝟙 X' ▷ X ≫ X' ◁ f) ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f
      simp only [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
    associativity X Y Z := by
      ext
      change ((𝟙 (X ⊗ Y) ▷ Z ≫ (X ⊗ Y) ◁ 𝟙 Z) ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom) =
        (((𝟙 X ▷ Y ≫ X ◁ 𝟙 Y) ▷ Z ≫ (X ⊗ Y) ◁ 𝟙 Z) ≫ (α_ X Y Z).hom) ≫
          (𝟙 X ▷ (Y ⊗ Z) ≫ X ◁ 𝟙 (Y ⊗ Z)) ≫ 𝟙 (X ⊗ Y ⊗ Z)
      simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.comp_id, Category.id_comp, MonoidalCategory.whiskerRight_tensor, Iso.inv_hom_id]
    left_unitality X := by
      ext
      change (λ_ X).hom ≫ 𝟙 X =
        (𝟙 (𝟙_ M) ▷ X ≫ 𝟙_ M ◁ 𝟙 X) ≫ 𝟙 (𝟙_ M ⊗ X) ≫ (λ_ X).hom
      simp only [Category.comp_id, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    right_unitality X := by
      ext
      change (ρ_ X).hom ≫ 𝟙 X =
        (𝟙 X ▷ 𝟙_ M ≫ X ◁ 𝟙 (𝟙_ M)) ≫ 𝟙 (X ⊗ 𝟙_ M) ≫ (ρ_ X).hom
      simp only [Category.comp_id, MonoidalCategory.whiskerRight_id, Category.id_comp,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id] }

end Karoubi

end CategoryTheory.Idempotents
