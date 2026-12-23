import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Topology.Algebra.Ring.Real

universe v u

open CategoryTheory MonoidalCategory Limits Opposite MonoidalOpposite ZeroObject

namespace Aliases.CategoryE

/-- Mathlib's `MonoidalCategory` is the source's sextuple: a bifunctor `C × C ⥤ C`, natural
isomorphisms `a`, `l`, `r` (as natural isomorphisms of functors), pentagon and triangle.
The statement identifies the bifunctor `tensor C` with `⊗` on objects and `⊗ₘ` on arrows, and the
components of the natural isomorphisms with Mathlib's associator and unitors.
Catalogue: qt-def-monoidal-category-2. -/
theorem monoidalCategory_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (∀ X Y : C, (tensor C).obj (X, Y) = X ⊗ Y) ∧
    (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (tensor C).map ((f, g) : (X, Y) ⟶ (X', Y')) = f ⊗ₘ g) ∧
    (∀ X Y Z : C, (associatorNatIso C).hom.app (X, Y, Z) = (α_ X Y Z).hom) ∧
    (∀ X : C, (leftUnitorNatIso C).hom.app X = (λ_ X).hom) ∧
    (∀ X : C, (rightUnitorNatIso C).hom.app X = (ρ_ X).hom) ∧
    (∀ W X Y Z : C, ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫
        (𝟙 W ⊗ₘ (α_ X Y Z).hom) = (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) ∧
    (∀ X Y : C, (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ => by simp, fun _ _ => by simp⟩

/-- Textbook value: in `Type` with the cartesian product, `X ⊗ Y = X × Y`, the unit is a point
and the associator sends `((x, y), z)` to `(x, (y, z))`.
This is compared with the source's example of a monoidal category.
Catalogue: qt-def-monoidal-category-2. -/
theorem monoidalCategory_value (X Y Z : Type u) (x : X) (y : Y) (z : Z) :
    (X ⊗ Y : Type u) = (X × Y) ∧ (𝟙_ (Type u)) = PUnit ∧
      (α_ X Y Z).hom ((x, y), z) = (x, (y, z)) :=
  ⟨rfl, rfl, rfl⟩

/-- For a symmetric monoidal category, Mathlib's `MonoidalClosed` (right adjoints to `v ⊗ -`)
holds iff each functor `- ⊗ v` admits a right adjoint, the source's hypothesis.
The source calls a symmetric monoidal category with this property closed symmetric monoidal.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem monoidalClosed_iff_tensorRight_isLeftAdjoint (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    Nonempty (MonoidalClosed V) ↔ ∀ v : V, (tensorRight v).IsLeftAdjoint := by
  constructor
  · rintro ⟨_⟩ v
    have : (tensorLeft v).IsLeftAdjoint := ⟨_, ⟨ihom.adjunction v⟩⟩
    exact Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight v)
  · intro h
    exact ⟨{ closed := fun v =>
      { rightAdj := (tensorRight v).rightAdjoint
        adj := (Adjunction.ofIsLeftAdjoint (tensorRight v)).ofNatIsoLeft
          (BraidedCategory.tensorLeftIsoTensorRight v).symm } }⟩

/-- Textbook value: `Type` is closed symmetric monoidal, its internal hom bifunctor
`MonoidalClosed.internalHom` sends `(X, Y)` to the functions `X ⟶ Y`, and Mathlib's bijection,
with `u = X`, `v = Y`, `w = Z`, is `V(u ⊗ v, w) ≅ V(v, V(u, w))`, since `ihom` is right adjoint
to `tensorLeft`: for `g : Y ⟶ (ihom X).obj Z`, `uncurry g : X ⊗ Y ⟶ Z` sends `(x, y)` to
`g y x`. It takes the form `V(u ⊗ v, w) ≅ V(u, V(v, w))` only after composing with the symmetry.
The source's statement describes the internal hom of a closed symmetric monoidal category and
the corresponding hom bijection.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem monoidalClosed_value (X Y Z : Type u) (g : Y ⟶ (ihom X).obj Z) (x : X) (y : Y) :
    Nonempty (SymmetricCategory (Type u)) ∧ Nonempty (MonoidalClosed (Type u)) ∧
      (MonoidalClosed.internalHom.obj (op X)).obj Z = (X ⟶ Z) ∧
      MonoidalClosed.uncurry g (x, y) = ConcreteCategory.hom (show X ⟶ Z from g y) x :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, rfl, rfl⟩

/-- Mathlib's three opposites are the source's: `Cᵒᵖ` (`monoidalCategoryOp`) reverses
composition and keeps the tensor order, `Cᴹᵒᵖ` (`monoidalCategoryMop`) keeps composition and
reverses the tensor order, and `Cᴹᵒᵖᵒᵖ` reverses both.
The source defines these three opposite monoidal categories of a monoidal category.
Catalogue: qt-def-opposite-monoidal-category-2. -/
theorem three_opposites_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g).op = g.op ≫ f.op ∧
      @MonoidalCategoryStruct.tensorObj Cᵒᵖ _ monoidalCategoryOp.toMonoidalCategoryStruct
        (op X) (op Y) = op (X ⊗ Y)) ∧
    ((f ≫ g).mop = f.mop ≫ g.mop ∧
      @MonoidalCategoryStruct.tensorObj Cᴹᵒᵖ _ monoidalCategoryMop.toMonoidalCategoryStruct
        (mop X) (mop Y) = mop (Y ⊗ X)) ∧
    ((f ≫ g).mop.op = g.mop.op ≫ f.mop.op ∧
      (op (mop X) ⊗ op (mop Y) : Cᴹᵒᵖᵒᵖ) = op (mop (Y ⊗ X))) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Mathlib's `MonoidalOpposite` is `C` itself through `mopEquiv` (same objects, morphisms,
composition and identities), with reversed tensor product and inverse associativity constraint.
The source defines the opposite monoidal category in the same way: the underlying category is
unchanged, the tensor product is reversed, and the associativity constraint is inverted.
Catalogue: qt-def-opposite-monoidal-category. -/
theorem monoidalOpposite_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X Y Z : C) :
    ((mopEquiv C).functor.obj X = mop X ∧
      ∀ {X' Y' : C} (f : X' ⟶ Y'), (mopEquiv C).functor.map f = f.mop) ∧
    (∀ {X' Y' Z' : C} (f : X' ⟶ Y') (g : Y' ⟶ Z'), (f ≫ g).mop = f.mop ≫ g.mop) ∧
    (∀ X' : C, (𝟙 X').mop = 𝟙 (mop X')) ∧
    mop X ⊗ mop Y = mop (Y ⊗ X) ∧
    (∀ {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), f.mop ⊗ₘ g.mop = (g ⊗ₘ f).mop) ∧
    (α_ (mop X) (mop Y) (mop Z)).hom = (α_ Z Y X).inv.mop :=
  ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, rfl⟩

/-- Mathlib's unitors are the unique solutions of EGNO's defining equations
`L_1(l_X) = (ι ⊗ id) ∘ a⁻¹_{1,1,X}` and `R_1(r_X) = (id ⊗ ι) ∘ a_{X,1,1}`, with `ι = λ_ 1`.
The source defines the left and right unit constraints as the morphisms satisfying these
equations.
Catalogue: qt-def-unit-constraints-left-and-right-unitors. -/
theorem unitConstraints_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    (∀ f : 𝟙_ C ⊗ X ⟶ X, 𝟙_ C ◁ f = (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X ↔
      f = (MonoidalCategoryStruct.leftUnitor X).hom) ∧
    (∀ f : X ⊗ 𝟙_ C ⟶ X, f ▷ 𝟙_ C = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom ↔
      f = (MonoidalCategoryStruct.rightUnitor X).hom) := by
  have hl : 𝟙_ C ◁ (λ_ X).hom = (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by
    rw [← leftUnitor_tensor_hom, id_whiskerLeft, Iso.hom_inv_id, Category.comp_id]
  have hr : (ρ_ X).hom ▷ 𝟙_ C = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom :=
    (triangle X _).symm
  refine ⟨fun f => ⟨fun h => ?_, fun h => by rw [h]; exact hl⟩,
    fun f => ⟨fun h => ?_, fun h => by rw [h]; exact hr⟩⟩
  · have h' := h.trans hl.symm
    rw [id_whiskerLeft, id_whiskerLeft] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · have h' := h.trans hr.symm
    rw [whiskerRight_id, whiskerRight_id] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h')

/-- EGNO's unit object `(1, ι)` is Mathlib's `tensorUnit` with `ι = λ_ 1`: `ι : 1 ⊗ 1 ≅ 1`
equals `ρ_ 1`, and `L_1 = 1 ⊗ -`, `R_1 = - ⊗ 1` are autoequivalences, as Definition 2.1.1
requires of the unit.
The source defines the unit object as a pair `(1, ι)` of an object and an isomorphism
`ι : 1 ⊗ 1 ≅ 1`.
Catalogue: qt-def-unit-object-of-a-monoidal-category. -/
theorem unitObject_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (MonoidalCategoryStruct.leftUnitor (MonoidalCategoryStruct.tensorUnit C)).hom =
      (ρ_ (MonoidalCategoryStruct.tensorUnit C)).hom ∧
    (tensorLeft (MonoidalCategoryStruct.tensorUnit C)).IsEquivalence ∧
    (tensorRight (MonoidalCategoryStruct.tensorUnit C)).IsEquivalence :=
  ⟨unitors_equal, Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm,
    Functor.isEquivalence_of_iso (rightUnitorNatIso C).symm⟩

/-- In `Top^I` for `I` the walking arrow, a map of the diagram `x ↦ -x : ℝ → ℝ` to itself with
both components `x ↦ a x + b` exists exactly when `b = 0`: the objectwise family `x ↦ x + 1`,
homotopic to a natural one, is not a `NatTrans`.
The source defines a natural transformation as a family of components making the naturality
squares commute.
Catalogue: ht-def-natural-transformation. -/
theorem natTrans_value (a b : ℝ) :
    (∃ η : NatTrans (ComposableArrows.mk₁ (TopCat.ofHom ⟨fun x : ℝ => -x, continuous_neg⟩))
        (ComposableArrows.mk₁ (TopCat.ofHom ⟨fun x : ℝ => -x, continuous_neg⟩)),
      η.app 0 = TopCat.ofHom ⟨fun x : ℝ => a * x + b, by fun_prop⟩ ∧
      η.app 1 = TopCat.ofHom ⟨fun x : ℝ => a * x + b, by fun_prop⟩) ↔ b = 0 := by
  constructor
  · rintro ⟨η, h0, h1⟩
    have h := η.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    rw [h0, h1] at h
    have h' : a * -(0 : ℝ) + b = -(a * 0 + b) := ConcreteCategory.congr_hom h (0 : ℝ)
    linarith
  · rintro rfl
    refine ⟨ComposableArrows.homMk₁ (TopCat.ofHom ⟨fun x : ℝ => a * x + 0, by fun_prop⟩)
      (TopCat.ofHom ⟨fun x : ℝ => a * x + 0, by fun_prop⟩) ?_, rfl, rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun (x : ℝ) => ?_
    show a * -x + 0 = -(a * x + 0)
    ring

/-- Mathlib's `NatTrans.IsMonoidal h` holds exactly when the source's two conditions hold: the
square `Φ_{X,Y} ∘ (h_X ⊗ h_Y) = h_{X⊗Y} ∘ Γ_{X,Y}` commutes for all `X, Y`, and `h_1 ∘ γ = φ`.
The source defines a monoidal natural transformation between monoidal functors by these two
conditions.
Catalogue: qt-def-monoidal-natural-transformation. -/
theorem natTrans_isMonoidal_iff {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] {G H : C ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal] (h : G ⟶ H) :
    NatTrans.IsMonoidal h ↔
      (∀ X Y : C, Functor.LaxMonoidal.μ G X Y ≫ h.app (X ⊗ Y) =
        (h.app X ⊗ₘ h.app Y) ≫ Functor.LaxMonoidal.μ H X Y) ∧
      Functor.LaxMonoidal.ε G ≫ h.app (𝟙_ C) = Functor.LaxMonoidal.ε H :=
  ⟨fun _ => ⟨NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.unit⟩,
    fun ⟨ht, hu⟩ => ⟨hu, ht⟩⟩

/-- On the identity functor of `ℤ`-modules, the natural transformation `r • 𝟙` (natural for
every `r`) is monoidal exactly when `r = 1`: the unit condition `h_1 ∘ γ = φ` rejects `r ≠ 1`.
This checks the definition of a monoidal natural transformation on a concrete
family.
Catalogue: qt-def-monoidal-natural-transformation. -/
theorem natTrans_isMonoidal_value (r : ℤ) :
    NatTrans.IsMonoidal (r • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ↔ r = 1 := by
  constructor
  · intro h
    have h' := ConcreteCategory.congr_hom h.unit (1 : ℤ)
    simpa [NatTrans.app_zsmul] using h'
  · rintro rfl
    rw [one_smul]
    infer_instance

/-- Mathlib's `IsSerreClass` is EGNO's condition `Y ∈ S ↔ X ∈ S ∧ Z ∈ S` along every short
exact `0 → X → Y → Z → 0`, for a nonempty `S` (Mathlib, like Stacks, excludes the empty one).
The statement compares this with the definition of a Serre subcategory.
Catalogue: qt-def-serre-subcategory. -/
theorem isSerreClass_iff {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) :
    P.IsSerreClass ↔
      (∃ X, P X) ∧ ∀ S : ShortComplex C, S.ShortExact → (P S.X₂ ↔ P S.X₁ ∧ P S.X₃) := by
  constructor
  · intro _
    obtain ⟨Z, -, hZ⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨Z, hZ⟩, fun S hS => P.prop_iff_of_shortExact hS⟩
  · rintro ⟨⟨X₀, hX₀⟩, h⟩
    have sub : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], P Y → P X := fun f _ hY =>
      ((h (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }).1 hY).1
    have quot : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y := fun f _ hX =>
      ((h (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }).1 hX).2
    have : Mono (0 : (0 : C) ⟶ X₀) := mono_of_source_iso_zero _ (Iso.refl _)
    exact
      { exists_zero := ⟨0, isZero_zero C, sub (0 : (0 : C) ⟶ X₀) hX₀⟩
        prop_of_mono := fun f _ hY => sub f hY
        prop_of_epi := fun f _ hX => quot f hX
        prop_X₂_of_shortExact := fun hS h₁ h₃ => (h _ hS).2 ⟨h₁, h₃⟩ }

end Aliases.CategoryE
