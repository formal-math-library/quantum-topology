import Canon.AlgebraicTopology.Spectrum.Diagram.ContinuousOnHoms
import Canon.AlgebraicTopology.Spectrum.Diagram.DayConvolution
import Canon.CategoryTheory.Monoidal.AlgObj
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.CommMon_

universe v₁ v₂ v u₁ u₂ u

open CategoryTheory MonoidalCategory Limits Opposite MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Bimod

/-- The module function object `F_R(Y, Z)` of right `R`-modules `Y`, `Z` (in `DT`: a `D`-space):
the equalizer of `μ* = F(μ, id) : F(Y, Z) ⟶ F(Y ∧ R, Z)` and the map `ω` adjoint to
`(Y ∧ R) ∧ F(Y, Z) ≅ (Y ∧ F(Y, Z)) ∧ R --ε ∧ id--> Z ∧ R --ν--> Z` (`ε` the evaluation, `ν` the
action on `Z`, the middle isomorphism through the symmetry).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §22, unnumbered
(eq. 22.3).
Catalogue: ht-con-module-function-d-space-of-modules-over-a-monoid-of-d-spaces. -/
noncomputable def rightModIhom [SymmetricCategory C] [MonoidalClosed C] [HasEqualizers C]
    {R : Mon C} (Y Z : Bimod (Mon.trivial C) R) : C :=
  equalizer ((MonoidalClosed.pre Y.actRight).app Z.X)
    (MonoidalClosed.curry ((α_ Y.X R.X _).hom ≫ Y.X ◁ (β_ R.X (Y.X ⟶[C] Z.X)).hom ≫
      (α_ Y.X _ R.X).inv ≫ (ihom.ev Y.X).app Z.X ▷ R.X ≫ Z.actRight))

/-- The free right `R`-module `X ∧ R` on an object `X`, with action `(X ∧ R) ∧ R ≅ X ∧ (R ∧ R)
--id ∧ μ--> X ∧ R`, functorial in `X` through `f ↦ f ∧ R`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Construction 2.1.
Catalogue: ht-con-the-category-dr-and-the-functor-d-dr. -/
@[simps]
def freeRight (R : Mon C) : C ⥤ Bimod (Mon.trivial C) R where
  obj X :=
    { X := X ⊗ R.X
      actLeft := (λ_ _).hom
      actRight := (α_ X R.X R.X).hom ≫ X ◁ μ
      one_actLeft := by
        change 𝟙 (𝟙_ C) ▷ _ ≫ _ = _
        simp only [whiskerRight_tensor, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      left_assoc := by
        simp only [Mon.trivial, Mon.trivial_mon_mul, whiskerRight_tensor,
          leftUnitor_whiskerRight, comp_whiskerRight, Category.assoc,
          pentagon_inv_hom_hom_hom_inv_assoc, id_whiskerLeft, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id]
      actRight_one := by
        simp only [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
          MonObj.mul_one]
        simp only [whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc]
      right_assoc := by
        simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
          whisker_assoc, pentagon_inv_hom_hom_hom_inv_assoc, Iso.cancel_iso_hom_left]
        simp only [← MonoidalCategory.whiskerLeft_comp]
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
      middle_assoc := by
        simp only [Mon.trivial, leftUnitor_whiskerRight, Category.assoc,
          MonoidalCategory.whiskerLeft_comp, id_whiskerLeft, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Category.comp_id] }
  map f :=
    { hom := f ▷ R.X
      left_act_hom := (leftUnitor_naturality (f ▷ R.X)).symm
      right_act_hom := by
        dsimp
        simp only [Category.assoc]
        rw [whisker_exchange, ← associator_naturality_left_assoc] }

end Bimod

/-- The category `D_R` for a monoid `R` and the represented objects `y d = d*`: its objects are
those of `D`, and `D_R(d, e) = DS_R(e* ∧ R, d* ∧ R)`, the maps of right `R`-modules between the
free modules, composed as in `DS_R`; i.e. the full subcategory of `DS_Rᵒᵖ` on the `d* ∧ R`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Construction 2.1.
Catalogue: ht-con-the-category-dr-and-the-functor-d-dr. -/
abbrev FreeModOpCategory {D : Type u₁} [Category.{v₁} D] (y : Dᵒᵖ ⥤ C) (R : Mon C) :=
  InducedCategory (Bimod (Mon.trivial C) R)ᵒᵖ
    fun d : D => op ((Bimod.freeRight R).obj (y.obj (op d)))

/-- The functor `δ : D ⟶ D_R`, the identity on objects, sending `f : d ⟶ e` to
`y(f) ∧ R : e* ∧ R ⟶ d* ∧ R`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Construction 2.1.
Catalogue: ht-con-the-category-dr-and-the-functor-d-dr. -/
@[simps obj]
def FreeModOpCategory.δ {D : Type u₁} [Category.{v₁} D] (y : Dᵒᵖ ⥤ C) (R : Mon C) :
    D ⥤ FreeModOpCategory y R where
  obj d := d
  map f := InducedCategory.homMk ((Bimod.freeRight R).map (y.map f.op)).op
  map_id d := by
    ext1
    simp only [op_id, Functor.map_id, InducedCategory.homMk_hom, InducedCategory.id_hom]
  map_comp f g := by
    ext1
    simp only [op_comp, Functor.map_comp, InducedCategory.homMk_hom, InducedCategory.comp_hom]

section FSP

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [SymmetricCategory D]
  {V : Type u₂} [Category.{v₂} V] [MonoidalCategory V] [SymmetricCategory V]

/-- A `D`-FSP over `R` (`R : D ⥤ V` lax monoidal, `φ = μ R`, `λ = ε R`): a functor `X : D ⥤ V`, a
unit `η : R ⟶ X` and a product `μ : X(d) ⊗ X(e) ⟶ X(d ⊗ e)` natural in `d, e`, with
`X(d) ≅ X(d) ⊗ 𝟙 → X(d) ⊗ R(u) → X(d) ⊗ X(u) → X(d ⊗ u) ≅ X(d)` the identity,
`η ∘ φ = μ ∘ (η ⊗ η)`, `μ` associative, and the unit central: `μ ∘ (η ⊗ id)` equals
`X(τ) ∘ μ ∘ (id ⊗ η) ∘ τ` from `R(d) ⊗ X(e)` to `X(d ⊗ e)`.
Here `D` has no topology, so this is the notion of the source if the sets of morphisms of `D` are
discrete, as for symmetric spectra. Where they are spaces, as for inner product spaces and their
isometries, the source also asks `X` to be continuous: `ContinuousFunctorWithSmashProduct`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 22.5.
Catalogue: ht-def-functor-with-smash-product-fsp-3. -/
structure FunctorWithSmashProduct (R : D ⥤ V) [R.LaxMonoidal] where
  /-- The underlying `D`-space. -/
  X : D ⥤ V
  /-- The unit `η : R ⟶ X`. -/
  unit : R ⟶ X
  /-- The product `μ : X(d) ⊗ X(e) ⟶ X(d ⊗ e)`. -/
  mul : ∀ d e : D, X.obj d ⊗ X.obj e ⟶ X.obj (d ⊗ e)
  mul_naturality_left : ∀ {d d' : D} (f : d ⟶ d') (e : D),
    X.map f ▷ X.obj e ≫ mul d' e = mul d e ≫ X.map (f ▷ e)
  mul_naturality_right : ∀ (d : D) {e e' : D} (g : e ⟶ e'),
    X.obj d ◁ X.map g ≫ mul d e' = mul d e ≫ X.map (d ◁ g)
  mul_one : ∀ d : D, X.obj d ◁ Functor.LaxMonoidal.ε R ≫ X.obj d ◁ unit.app (𝟙_ D) ≫ mul d (𝟙_ D) ≫
    X.map (ρ_ d).hom = (ρ_ (X.obj d)).hom
  unit_tensor : ∀ d e : D,
    Functor.LaxMonoidal.μ R d e ≫ unit.app (d ⊗ e) = (unit.app d ⊗ₘ unit.app e) ≫ mul d e
  mul_assoc : ∀ d e f : D, mul d e ▷ X.obj f ≫ mul (d ⊗ e) f ≫ X.map (α_ d e f).hom =
    (α_ (X.obj d) (X.obj e) (X.obj f)).hom ≫ X.obj d ◁ mul e f ≫ mul d (e ⊗ f)
  unit_central : ∀ d e : D, unit.app d ▷ X.obj e ≫ mul d e =
    (β_ (R.obj d) (X.obj e)).hom ≫ X.obj e ◁ unit.app d ≫ mul e d ≫ X.map (β_ e d).hom

namespace FunctorWithSmashProduct

variable {R : D ⥤ V} [R.LaxMonoidal]

/-- A `D`-FSP is commutative if `μ ∘ τ = X(τ) ∘ μ` as maps `X(d) ⊗ X(e) ⟶ X(e ⊗ d)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 22.5.
Catalogue: ht-def-functor-with-smash-product-fsp-3. -/
def IsCommutative (A : FunctorWithSmashProduct R) : Prop :=
  ∀ d e : D, (β_ (A.X.obj d) (A.X.obj e)).hom ≫ A.mul e d = A.mul d e ≫ A.X.map (β_ d e).hom

/-- The underlying `D`-spectrum over `R` of a `D`-FSP `A`, with structure map
`σ = μ ∘ (id ⊗ η) : X(d) ⊗ R(e) ⟶ X(d) ⊗ X(e) ⟶ X(d ⊗ e)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §22, unnumbered (remark
after Definition 22.5).
Catalogue: ht-con-underlying-d-spectrum-of-a-d-fsp. -/
def toDiagramSpectrum (A : FunctorWithSmashProduct R) : DiagramSpectrum R where
  X := A.X
  σ d e := A.X.obj d ◁ A.unit.app e ≫ A.mul d e
  σ_naturality_left := by
    intro d d' f e
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, A.mul_naturality_left]
  σ_naturality_right := by
    intro d e e' g
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, A.unit.naturality,
      MonoidalCategory.whiskerLeft_comp_assoc, A.mul_naturality_right]
  unit d := by simpa only [Category.assoc] using A.mul_one d
  assoc d e f := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, A.mul_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      A.unit_tensor, tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right_assoc, associator_naturality_middle_assoc]

end FunctorWithSmashProduct

/-- A `D`-FSP over `R`, for a category `D` whose sets of morphisms are spaces: the functor `X` is
continuous. (The unit and the product are then continuous transformations, as all natural
transformations are.)
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 22.5.
Catalogue: ht-def-functor-with-smash-product-fsp-3. -/
structure ContinuousFunctorWithSmashProduct [∀ d e : D, TopologicalSpace (d ⟶ e)]
    [∀ a b : V, TopologicalSpace (a ⟶ b)] (R : D ⥤ V) [R.LaxMonoidal] extends
    FunctorWithSmashProduct R where
  /-- The functor `X` is continuous. -/
  continuousOnHoms : X.ContinuousOnHoms

end FSP

end CategoryTheory
