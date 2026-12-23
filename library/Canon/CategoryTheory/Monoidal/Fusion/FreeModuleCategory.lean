import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.CategoryTheory.Idempotents.KaroubiMonoidal

noncomputable section

universe v₁ u₁ w

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory

variable (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]

/-- A commutative algebra `A` of the Drinfeld centre `Z(D)`: an object of `Z(D)` (half-braiding
`β_U : A ⊗ U ≅ U ⊗ A`) with an algebra structure whose product and unit are morphisms of `Z(D)`,
and which is commutative for the braiding `(β_A)⁻¹` of `Z(D)`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
structure CentralCommAlgebra where
  /-- The object `A` of `Z(D)`. -/
  obj : Center D
  /-- The algebra structure of `A` in `D`. -/
  [monObj : MonObj obj.1]
  /-- The product `μ` is a morphism of `Z(D)`. -/
  mul_central : ∀ U : D, μ[obj.1] ▷ U ≫ (obj.2.β U).hom = (α_ _ _ _).hom ≫
    obj.1 ◁ (obj.2.β U).hom ≫ (α_ _ _ _).inv ≫ (obj.2.β U).hom ▷ obj.1 ≫ (α_ _ _ _).hom ≫
      U ◁ μ[obj.1]
  /-- The unit `η` is a morphism of `Z(D)`. -/
  one_central : ∀ U : D, η[obj.1] ▷ U ≫ (obj.2.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η[obj.1]
  /-- Commutativity for the braiding of `Z(D)`. -/
  mul_comm : (obj.2.β obj.1).inv ≫ μ[obj.1] = μ[obj.1]

attribute [instance] CentralCommAlgebra.monObj

variable {D}

/-- The free `A`-modules over a commutative algebra `A` of `Z(D)`: an object `X` of `D` stands
for the free module `A ⊗ X`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
structure FreeModules (𝔸 : CentralCommAlgebra D) where
  /-- The object `X` of `D`, standing for `A ⊗ X`. -/
  obj : D

namespace FreeModules

variable {𝔸 : CentralCommAlgebra D}

/-- A morphism of free modules `A ⊗ X → A ⊗ Y` is a morphism `X ⟶ A ⊗ Y` of `D`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[ext]
structure Hom (X Y : FreeModules 𝔸) where
  /-- The underlying morphism `X ⟶ A ⊗ Y` of `D`. -/
  hom : X.obj ⟶ 𝔸.obj.1 ⊗ Y.obj

/-- Free modules form a category: identity `X ≅ 𝟙 ⊗ X → A ⊗ X`, composite of `f` and `g`
the composite `X → A ⊗ Y → A ⊗ A ⊗ Z → A ⊗ Z`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance category : Category (FreeModules 𝔸) where
  Hom := Hom
  id X := ⟨(λ_ X.obj).inv ≫ η[𝔸.obj.1] ▷ X.obj⟩
  comp {_ _ Z} f g := ⟨f.hom ≫ 𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Z.obj⟩
  id_comp f := Hom.ext (by
    dsimp only
    rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal)
  comp_id f := Hom.ext (by
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, MonObj.mul_one]
    monoidal)
  assoc f g h := Hom.ext (by
    dsimp only
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.mul_assoc]
    monoidal)

/-- The identity of `X` is `X ≅ 𝟙 ⊗ X → A ⊗ X`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma id_hom (X : FreeModules 𝔸) :
    (𝟙 X : X ⟶ X).hom = (λ_ X.obj).inv ≫ η[𝔸.obj.1] ▷ X.obj := rfl

/-- Composition multiplies the two coefficients in `A`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma comp_hom {X Y Z : FreeModules 𝔸} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ 𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Z.obj := rfl

variable (𝔸) in
/-- The functor `D ⥤ FreeModules 𝔸`, `X ↦ A ⊗ X`, `f ↦ η ⊗ f`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
abbrev pure : D ⥤ FreeModules 𝔸 where
  obj X := ⟨X⟩
  map {_ Y} f := ⟨f ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y⟩
  map_id X := Hom.ext (by simp only [id_hom, Category.id_comp])
  map_comp f g := Hom.ext (by
    simp only [comp_hom, Category.assoc]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal)

/-- The tensor data: `X ⊗ Y` as in `D`; `f ▷ Z` is `f ▷ Z` followed by `α`; `Z ◁ f` moves the
coefficient of `f` past `Z` by the inverse half-braiding; `α, λ, ρ` are images of `D`'s.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (FreeModules 𝔸) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft Z {_ Y} f := ⟨Z.obj ◁ f.hom ≫ (α_ _ _ _).inv ≫ (𝔸.obj.2.β Z.obj).inv ▷ Y.obj ≫
    (α_ _ _ _).hom⟩
  whiskerRight f Z := ⟨f.hom ▷ Z.obj ≫ (α_ _ _ _).hom⟩
  tensorUnit := ⟨𝟙_ D⟩
  associator X Y Z := (pure 𝔸).mapIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (pure 𝔸).mapIso (λ_ X.obj)
  rightUnitor X := (pure 𝔸).mapIso (ρ_ X.obj)

/-- `pure X` is `X`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma pure_obj_obj (X : D) : ((pure 𝔸).obj X).obj = X := rfl

/-- `pure f` is `f ≫ η ⊗ 𝟙`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma pure_map_hom {X Y : D} (f : X ⟶ Y) :
    ((pure 𝔸).map f).hom = f ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y := rfl

/-- `X ⊗ Y` is `X ⊗ Y` of `D`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma tensorObj_obj (X Y : FreeModules 𝔸) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

/-- The unit is `𝟙_ D`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma tensorUnit_obj : (𝟙_ (FreeModules 𝔸)).obj = 𝟙_ D := rfl

/-- Left whiskering. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma whiskerLeft_hom (Z : FreeModules 𝔸) {X Y : FreeModules 𝔸} (f : X ⟶ Y) :
    (Z ◁ f).hom = Z.obj ◁ f.hom ≫ (α_ _ _ _).inv ≫ (𝔸.obj.2.β Z.obj).inv ▷ Y.obj ≫
      (α_ _ _ _).hom := rfl

/-- Right whiskering. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma whiskerRight_hom {X Y : FreeModules 𝔸} (f : X ⟶ Y) (Z : FreeModules 𝔸) :
    (f ▷ Z).hom = f.hom ▷ Z.obj ≫ (α_ _ _ _).hom := rfl

/-- `f ⊗ g = f ▷ _ ≫ _ ◁ g`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma tensorHom_eq {X₁ Y₁ X₂ Y₂ : FreeModules 𝔸} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g := rfl

/-- `α` is `pure α`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma associator_hom_hom (X Y Z : FreeModules 𝔸) : (α_ X Y Z).hom.hom =
    (α_ X.obj Y.obj Z.obj).hom ≫ (λ_ _).inv ≫ η[𝔸.obj.1] ▷ (X.obj ⊗ Y.obj ⊗ Z.obj) := rfl

/-- `λ` is `pure λ`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma leftUnitor_hom_hom (X : FreeModules 𝔸) :
    (λ_ X).hom.hom = (λ_ X.obj).hom ≫ (λ_ X.obj).inv ≫ η[𝔸.obj.1] ▷ X.obj := rfl

/-- `ρ` is `pure ρ`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma rightUnitor_hom_hom (X : FreeModules 𝔸) :
    (ρ_ X).hom.hom = (ρ_ X.obj).hom ≫ (λ_ X.obj).inv ≫ η[𝔸.obj.1] ▷ X.obj := rfl

/-- Free modules over a commutative algebra of `Z(D)` form a monoidal category (interchange is
commutativity of `A`; left whiskering is functorial because `μ` is central).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance monoidalCategory : MonoidalCategory (FreeModules 𝔸) :=
  haveI C1 : ∀ U : D, U ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β U).inv =
      (ρ_ U).hom ≫ (λ_ U).inv ≫ η[𝔸.obj.1] ▷ U := fun U => by
    rw [Iso.comp_inv_eq]; simp only [Category.assoc]; rw [𝔸.one_central]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  haveI C2 : ∀ U : D, U ◁ μ[𝔸.obj.1] ≫ (𝔸.obj.2.β U).inv = (α_ _ _ _).inv ≫
      (𝔸.obj.2.β U).inv ▷ 𝔸.obj.1 ≫ (α_ _ _ _).hom ≫ 𝔸.obj.1 ◁ (𝔸.obj.2.β U).inv ≫
        (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ U := fun U => by
    rw [Iso.comp_inv_eq]; simp only [Category.assoc]; rw [𝔸.mul_central]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
      inv_hom_whiskerRight_assoc]
  haveI C3 : (𝔸.obj.2.β (𝟙_ D)).inv = (λ_ 𝔸.obj.1).hom ≫ (ρ_ 𝔸.obj.1).inv := by
    have h : (𝔸.obj.2.β (𝟙_ D)).hom = (ρ_ 𝔸.obj.1).hom ≫ (λ_ 𝔸.obj.1).inv := by
      have h0 := congrArg Center.Hom.f (braiding_tensorUnit_right 𝔸.obj)
      simp only [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h0
      exact h0
    exact Iso.inv_ext (by rw [h]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])
  haveI C4 : ∀ X Y : D, (𝔸.obj.2.β (X ⊗ Y)).inv = (α_ _ _ _).hom ≫ X ◁ (𝔸.obj.2.β Y).inv ≫
      (α_ _ _ _).inv ≫ (𝔸.obj.2.β X).inv ▷ Y ≫ (α_ _ _ _).hom := fun X Y => Iso.inv_ext (by
    simp only [HalfBraiding.monoidal, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id])
  haveI C5 : ∀ {U U' : D} (g : U ⟶ U'), g ▷ 𝔸.obj.1 ≫ (𝔸.obj.2.β U').inv =
      (𝔸.obj.2.β U).inv ≫ 𝔸.obj.1 ◁ g := fun g => by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  haveI PL : ∀ {X Y W : D} (a : X ⟶ Y) (g : Y ⟶ 𝔸.obj.1 ⊗ W), (a ≫ (λ_ Y).inv ≫
      η[𝔸.obj.1] ▷ Y) ≫ 𝔸.obj.1 ◁ g ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ W = a ≫ g := fun a g => by
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  haveI PR : ∀ {X Y W : D} (g : X ⟶ 𝔸.obj.1 ⊗ Y) (a : Y ⟶ W), g ≫ 𝔸.obj.1 ◁ (a ≫ (λ_ W).inv ≫
      η[𝔸.obj.1] ▷ W) ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ W = g ≫ 𝔸.obj.1 ◁ a := fun g a => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  haveI WR : ∀ X Y : FreeModules 𝔸, 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := fun X Y => Hom.ext (by
    simp only [whiskerRight_hom, id_hom, tensorObj_obj]; monoidal)
  haveI WL : ∀ X Y : FreeModules 𝔸, X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := fun X Y => Hom.ext (by
    simp only [whiskerLeft_hom, id_hom, tensorObj_obj, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, C1]; monoidal)
  haveI PW1 : ∀ {X Y : D} (a : X ⟶ Y) (Z : D), (a ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y) ▷ Z ≫
      (α_ _ _ _).hom = a ▷ Z ≫ (λ_ (Y ⊗ Z)).inv ≫ η[𝔸.obj.1] ▷ (Y ⊗ Z) := fun a Z => by monoidal
  haveI PW2 : ∀ {X Y : D} (a : X ⟶ Y) (Z : D), Z ◁ (a ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y) ≫
      (α_ _ _ _).inv ≫ (𝔸.obj.2.β Z).inv ▷ Y ≫ (α_ _ _ _).hom =
        Z ◁ a ≫ (λ_ (Z ⊗ Y)).inv ≫ η[𝔸.obj.1] ▷ (Z ⊗ Y) := fun a Z => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, C1]; monoidal
  haveI W1 : ∀ {X Y W : FreeModules 𝔸} (f : X ⟶ Y) (g : Y ⟶ W) (Z : FreeModules 𝔸),
      (f ≫ g) ▷ Z = f ▷ Z ≫ g ▷ Z := fun f g Z => Hom.ext (by
    simp only [comp_hom, whiskerRight_hom, tensorObj_obj]; monoidal)
  haveI W2 : ∀ (Z : FreeModules 𝔸) {X Y W : FreeModules 𝔸} (f : X ⟶ Y) (g : Y ⟶ W),
      Z ◁ (f ≫ g) = Z ◁ f ≫ Z ◁ g := fun Z {_ _ _} f g => Hom.ext (by
    simp only [comp_hom, whiskerLeft_hom, tensorObj_obj, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, C2,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    monoidal)
  haveI W3 : ∀ {X₂ Y₂ Y₁ Z₁ : FreeModules 𝔸} (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁),
      Y₁ ◁ f₂ ≫ g₁ ▷ Y₂ = g₁ ▷ X₂ ≫ Z₁ ◁ f₂ := fun f₂ g₁ => Hom.ext (by
    simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, tensorObj_obj,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← C5, C4]
    conv_rhs => rw [← 𝔸.mul_comm, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    monoidal)
  haveI N1 : ∀ {X Y : FreeModules 𝔸} (f : X ⟶ Y) (Z W : FreeModules 𝔸),
      (f ▷ Z) ▷ W ≫ (α_ Y Z W).hom = (α_ X Z W).hom ≫ f ▷ (Z ⊗ W) := fun f Z W => Hom.ext (by
    simp only [comp_hom, whiskerRight_hom, associator_hom_hom, tensorObj_obj, PL, PR]
    monoidal)
  haveI N2 : ∀ (X : FreeModules 𝔸) {Y Y' : FreeModules 𝔸} (f : Y ⟶ Y') (Z : FreeModules 𝔸),
      (X ◁ f) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ (f ▷ Z) := fun X {_ _} f Z => Hom.ext (by
    simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, associator_hom_hom,
      tensorObj_obj, PL, PR]
    monoidal)
  haveI N3 : ∀ (X Y : FreeModules 𝔸) {Z Z' : FreeModules 𝔸} (f : Z ⟶ Z'),
      (X ⊗ Y) ◁ f ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ Y ◁ f := fun X Y {_ _} f => Hom.ext (by
    simp only [comp_hom, whiskerLeft_hom, associator_hom_hom, tensorObj_obj, PL, PR,
      C4]
    monoidal)
  { toMonoidalCategoryStruct := monoidalCategoryStruct
    tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun X₁ X₂ => by simp only [tensorHom_eq, WR, WL, Category.id_comp]
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      simp only [tensorHom_eq, W1, W2, Category.assoc, reassoc_of% (W3 f₂ g₁)]
    whiskerLeft_id := WL
    id_whiskerRight := WR
    associator_naturality := fun f₁ f₂ f₃ => by
      simp only [tensorHom_eq, W1, W2, Category.assoc]
      rw [N3, reassoc_of% N2, reassoc_of% N1]
    leftUnitor_naturality := fun f => Hom.ext (by
      simp only [comp_hom, whiskerLeft_hom, leftUnitor_hom_hom, tensorUnit_obj,
        tensorObj_obj, PL, PR]
      rw [C3]; monoidal)
    rightUnitor_naturality := fun f => Hom.ext (by
      simp only [comp_hom, whiskerRight_hom, rightUnitor_hom_hom, tensorUnit_obj,
        tensorObj_obj, PL, PR]
      monoidal)
    pentagon := fun W X Y Z => Hom.ext (by
      simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, associator_hom_hom, tensorObj_obj,
        PW1, PW2, PL]
      monoidal)
    triangle := fun X Y => Hom.ext (by
      simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, associator_hom_hom,
        leftUnitor_hom_hom, rightUnitor_hom_hom, tensorObj_obj, tensorUnit_obj, PW1, PW2, PL]
      monoidal) }

section Linear

variable [Preadditive D] [MonoidalPreadditive D]

/-- When `D` is preadditive with additive whiskering, so are free modules: morphisms
`X ⟶ A ⊗ Y` are added in `D`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance preadditive : Preadditive (FreeModules 𝔸) where
  homGroup X Y := Equiv.addCommGroup ⟨Hom.hom, Hom.mk, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ Z f f' g := Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom _)
  comp_add _ _ Z f g g' := Hom.ext (by
    change f.hom ≫ 𝔸.obj.1 ◁ (g.hom + g'.hom) ≫ _ = f.hom ≫ _ + f.hom ≫ _
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add])

/-- Sums are taken in `D`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma hom_add {X Y : FreeModules 𝔸} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- Zero is that of `D`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma hom_zero (X Y : FreeModules 𝔸) : (0 : X ⟶ Y).hom = 0 := rfl

/-- Whiskering of free modules is additive.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance monoidalPreadditive : MonoidalPreadditive (FreeModules 𝔸) where
  whiskerLeft_zero := Hom.ext (by
    rw [whiskerLeft_hom, hom_zero, hom_zero, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp])
  zero_whiskerRight := Hom.ext (by
    rw [whiskerRight_hom, hom_zero, hom_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp])
  whiskerLeft_add _ _ := Hom.ext (by
    rw [whiskerLeft_hom, hom_add, hom_add, whiskerLeft_hom, whiskerLeft_hom,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp])
  add_whiskerRight _ _ := Hom.ext (by
    rw [whiskerRight_hom, hom_add, hom_add, whiskerRight_hom, whiskerRight_hom,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp])

variable (k : Type w) [Semiring k] [Linear k D] [MonoidalLinear k D]

/-- When `D` is `k`-linear with linear whiskering, so are free modules.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance linear : Linear k (FreeModules 𝔸) where
  homModule X Y := Equiv.module k ⟨Hom.hom, Hom.mk, fun _ => rfl, fun _ => rfl⟩
  smul_comp _ _ Z r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom _)
  comp_smul _ _ Z f r g := Hom.ext (by
    change f.hom ≫ 𝔸.obj.1 ◁ (r • g.hom) ≫ _ = r • (f.hom ≫ _)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])

/-- Scalars act in `D`. See more: DGNO, On braided fusion categories I, §4.2.4, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
@[simp] lemma hom_smul {X Y : FreeModules 𝔸} (r : k) (f : X ⟶ Y) : (r • f).hom = r • f.hom :=
  rfl

/-- Whiskering of free modules is `k`-linear: with `preadditive` and `linear`, free modules form
a `k`-linear monoidal (tensor) category when `D` is one.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
instance monoidalLinear : MonoidalLinear k (FreeModules 𝔸) where
  whiskerLeft_smul _ _ _ r f := Hom.ext (by
    rw [whiskerLeft_hom, hom_smul, hom_smul, whiskerLeft_hom, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp])
  smul_whiskerRight := fun r {_ _} f _ => Hom.ext (by
    rw [whiskerRight_hom, hom_smul, hom_smul, whiskerRight_hom,
      MonoidalLinear.smul_whiskerRight (R := k), Linear.smul_comp])

end Linear

variable (𝔸) in
/-- The comparison functor `FreeModules 𝔸 ⥤ Mod_D(A)`, `X ↦ A ⊗ X` with action
`A ⊗ (A ⊗ X) ≅ (A ⊗ A) ⊗ X → A ⊗ X` by `μ`, and `f : X ⟶ A ⊗ Y` to `A ⊗ X → A ⊗ A ⊗ Y → A ⊗ Y`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68).
Catalogue: qt-con-category-of-free-modules-over-a-central-commutative-algebra. -/
def toMod : FreeModules 𝔸 ⥤ Mod D 𝔸.obj.1 where
  obj X := letI : ModObj 𝔸.obj.1 (𝔸.obj.1 ⊗ X.obj) :=
    { smul := (α_ _ _ _).inv ≫ μ ▷ X.obj
      one_smul := by
        change η ▷ (𝔸.obj.1 ⊗ X.obj) ≫ (α_ _ _ _).inv ≫ μ ▷ X.obj = (λ_ _).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change μ ▷ (𝔸.obj.1 ⊗ X.obj) ≫ (α_ _ _ _).inv ≫ μ ▷ X.obj = (α_ _ _ _).hom ≫
          𝔸.obj.1 ◁ ((α_ _ _ _).inv ≫ μ ▷ X.obj) ≫ (α_ _ _ _).inv ≫ μ ▷ X.obj
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }
    ⟨𝔸.obj.1 ⊗ X.obj⟩
  map {X Y} f := Mod.Hom.mk' (𝔸.obj.1 ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ ▷ Y.obj) (by
    change ((α_ _ _ _).inv ≫ μ ▷ X.obj) ≫ _ = 𝔸.obj.1 ◁ _ ≫ (α_ _ _ _).inv ≫ μ ▷ Y.obj
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.mul_assoc]
    monoidal)
  map_id X := Mod.hom_ext _ _ (by
    change 𝔸.obj.1 ◁ ((λ_ X.obj).inv ≫ η ▷ X.obj) ≫ (α_ _ _ _).inv ≫ μ ▷ X.obj = 𝟙 _
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, MonObj.mul_one]
    monoidal)
  map_comp {X Y Z} f g := Mod.hom_ext _ _ (by
    change 𝔸.obj.1 ◁ (f.hom ≫ 𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ ▷ Z.obj) ≫
      (α_ _ _ _).inv ≫ μ ▷ Z.obj = (𝔸.obj.1 ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ ▷ Y.obj) ≫
        𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ ▷ Z.obj
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.mul_assoc]
    monoidal)

/-- The tensor structure on the idempotent completion of the free modules, that of the Karoubi
envelope of a monoidal category: `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`. -/
instance karoubiMonoidalCategory : MonoidalCategory (Idempotents.Karoubi (FreeModules 𝔸)) :=
  Idempotents.Karoubi.monoidalCategory (FreeModules 𝔸)

end FreeModules

end CategoryTheory
