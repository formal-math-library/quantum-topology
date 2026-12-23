import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Relative cell complexes as a class of morphisms

A morphism carries a relative cell complex structure for a family of cells if and only if it is a
transfinite composition of pushouts of coproducts of cells, and this class of morphisms is carried
along functors that preserve colimits.
-/

universe w v v' u u' t t'

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} (g : ∀ a, A a ⟶ B a)

/-- A morphism has a relative cell complex structure of a given shape for a constant family of
cells exactly when it is a transfinite composition, of that shape, of pushouts of coproducts of
cells. -/
theorem nonempty_relativeCellComplex_iff (J : Type w) [LinearOrder J] [OrderBot J]
    [SuccOrder J] [WellFoundedLT J] {X Y : C} (f : X ⟶ Y) :
    Nonempty (RelativeCellComplex.{w} (fun _ : J => g) f) ↔
      (coproducts.{w} (ofHoms g)).pushouts.transfiniteCompositionsOfShape J f :=
  ⟨fun ⟨c⟩ => ⟨c.transfiniteCompositionOfShape g⟩, fun ⟨t⟩ =>
    ⟨{ toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
       attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }⟩⟩

/-- A morphism has a relative cell complex structure of some well-ordered shape exactly when it
is a transfinite composition of pushouts of coproducts of cells. -/
theorem exists_relativeCellComplex_iff {X Y : C} (f : X ⟶ Y) :
    (∃ (J : Type w) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J)
      (_ : WellFoundedLT J), Nonempty (RelativeCellComplex.{w} (fun _ : J => g) f)) ↔
      (coproducts.{w} (ofHoms g)).pushouts.transfiniteCompositions.{w} f := by
  rw [transfiniteCompositions_iff]
  constructor
  · rintro ⟨J, i₁, i₂, i₃, i₄, h⟩
    exact ⟨J, i₁, i₃, i₂, i₄, (nonempty_relativeCellComplex_iff g J f).1 h⟩
  · rintro ⟨J, i₁, i₃, i₂, i₄, h⟩
    exact ⟨J, i₁, i₂, i₃, i₄, (nonempty_relativeCellComplex_iff g J f).2 h⟩

variable {D : Type u'} [Category.{v'} D] {α' : Type t'} {A' B' : α' → D}
  (g' : ∀ a, A' a ⟶ B' a)

/-- Attachments of cells are carried along a functor that preserves coproducts and pushouts. -/
noncomputable def AttachCells.map {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f)
    (Φ : C ⥤ D) [PreservesColimitsOfShape (Discrete c.ι) Φ]
    [PreservesColimitsOfShape WalkingSpan Φ] :
    AttachCells.{w} (fun a => Φ.map (g a)) (Φ.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (Φ.obj c.cofan₁.pt) fun i => Φ.map (c.cofan₁.inj i)
  cofan₂ := Cofan.mk (Φ.obj c.cofan₂.pt) fun i => Φ.map (c.cofan₂.inj i)
  isColimit₁ := isColimitCofanMkObjOfIsColimit Φ _ _
    (IsColimit.ofIsoColimit c.isColimit₁ (Cofan.ext (Iso.refl _) (by simp)))
  isColimit₂ := isColimitCofanMkObjOfIsColimit Φ _ _
    (IsColimit.ofIsoColimit c.isColimit₂ (Cofan.ext (Iso.refl _) (by simp)))
  m := Φ.map c.m
  hm i := by simp [← Functor.map_comp]
  g₁ := Φ.map c.g₁
  g₂ := Φ.map c.g₂
  isPushout := c.isPushout.map Φ

/-- Transfinite compositions of pushouts of coproducts of cells are carried along a functor that
preserves colimits, to transfinite compositions of pushouts of coproducts of any cells to which
the images of the given cells are isomorphic. -/
theorem transfiniteCompositions_pushouts_coproducts_map (Φ : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} Φ] (a : α → α')
    (ha : ∀ i, Arrow.mk (Φ.map (g i)) ≅ Arrow.mk (g' (a i))) {X Y : C} (f : X ⟶ Y)
    (hf : (coproducts.{w} (ofHoms g)).pushouts.transfiniteCompositions.{w} f) :
    (coproducts.{w} (ofHoms g')).pushouts.transfiniteCompositions.{w} (Φ.map f) := by
  rw [transfiniteCompositions_iff] at hf ⊢
  obtain ⟨J, _, _, _, _, hf⟩ := hf
  refine ⟨J, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have : PreservesColimitsOfSize.{0, 0} Φ := preservesColimitsOfSize_shrink.{0, w, 0, w} Φ
  have : PreservesWellOrderContinuousOfShape J Φ := ⟨fun j hj => inferInstance⟩
  refine transfiniteCompositionsOfShape_map_of_preserves J Φ f
    (transfiniteCompositionsOfShape_monotone J ?_ _ hf)
  intro X₁ X₂ q hq
  obtain ⟨c⟩ := (nonempty_attachCells_iff _ _).2 hq
  exact ((c.map g Φ).reindexCellTypes g' a ha).pushouts_coproducts

/-- A transfinite composition of pushouts of coproducts of cells has the left lifting property
against every morphism against which all the cells have it. -/
theorem hasLiftingProperty_of_transfiniteCompositions {X Y Z W : C} {f : X ⟶ Y}
    (hf : (coproducts.{w} (ofHoms g)).pushouts.transfiniteCompositions.{w} f) (p : Z ⟶ W)
    (hp : ∀ a, HasLiftingProperty (g a) p) : HasLiftingProperty f p :=
  transfiniteCompositions_pushouts_coproducts_le_llp_rlp (ofHoms g) _ hf p
    (by rintro _ _ _ ⟨a⟩; exact hp a)

/-- A morphism isomorphic, as an arrow, to a transfinite composition of a class of morphisms is
one. -/
theorem transfiniteCompositions_of_arrow_iso (W : MorphismProperty C) {X Y X' Y' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (e : Arrow.mk f ≅ Arrow.mk f')
    (hf : W.transfiniteCompositions.{w} f) : W.transfiniteCompositions.{w} f' := by
  rw [transfiniteCompositions_iff] at hf ⊢
  obtain ⟨J, i₁, i₂, i₃, i₄, hf⟩ := hf
  exact ⟨J, i₁, i₂, i₃, i₄, (arrow_mk_iso_iff _ e).1 hf⟩

/-- Every identity is a transfinite composition of any class of morphisms. -/
theorem transfiniteCompositions_id (W : MorphismProperty C) (X : C) :
    W.transfiniteCompositions.{w} (𝟙 X) :=
  transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _
    (MorphismProperty.TransfiniteCompositionOfShape.ofOrderIso (.id W X)
      (orderIsoShrink.{w} (Fin 1)).symm).mem

/-- Every cell is a transfinite composition of pushouts of coproducts of cells. -/
theorem transfiniteCompositions_pushouts_coproducts_cell (a : α) :
    (coproducts.{w} (ofHoms g)).pushouts.transfiniteCompositions.{w} (g a) :=
  le_transfiniteCompositions _ _ (le_pushouts _ _ (le_coproducts _ _ (ofHoms.mk a)))

end HomotopicalAlgebra
