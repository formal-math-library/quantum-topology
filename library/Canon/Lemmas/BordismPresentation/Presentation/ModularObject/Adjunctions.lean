/-
Semisimple categories and adjunctions in any universes.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Objects

/-!
# Semisimplicity and adjunctions with morphisms in any universe

* `ModularObjectOfCategory.isFiniteAbelian_and_isSemisimple_carrier`: the objects of `LinCat^ss_k`
  are finite abelian and semisimple, in any universes.
* `ModularObjectOfCategory.bicategoryAdjunction`: an adjunction of functors as one of 1-cells.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

namespace BordismPresentation.ModularObjectOfCategory

open FinSemisimpleLinCat

variable {k : Type w} [Field k] {C D : FinSemisimpleLinCat.{w, v, u} k}

/-- A finite semisimple category is finite abelian and semisimple. -/
theorem isFiniteAbelian_and_isSemisimple_carrier [IsAlgClosed k]
    (C : FinSemisimpleLinCat.{w, v, u} k) :
    TensorCat.IsFiniteAbelian k C.carrier ∧ TensorCat.IsSemisimple C.carrier := by
  obtain ⟨I, _, X, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  have hreg : ∀ {A B : C.carrier} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f :=
    fun f => IsFiniteSemisimpleCategory.exists_regular k f
  have hfin : ∀ A B : C.carrier, Module.Finite k (A ⟶ B) :=
    IsFiniteSemisimpleCategory.finiteDimensional_hom
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin X fun A hA => ?_,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun A => hfin A A⟩
  obtain ⟨d⟩ := hd A
  by_contra! h
  exact hA (d.total.symm.trans (Finset.sum_eq_zero fun a _ => by
    rw [h (d.idx a) (d.ι a), comp_zero]))

/-- An adjunction of functors as an adjunction of 1-morphisms. -/
def bicategoryAdjunction {F : C ⟶ D} {G : D ⟶ C} (adj : F.functor ⊣ G.functor) :
    Bicategory.Adjunction F G where
  unit := ofNatTrans (F := 𝟙 C) (G := F ≫ G) adj.unit
  counit := ofNatTrans (F := G ≫ F) (G := 𝟙 D) adj.counit
  left_triangle := by
    rw [leftZigzag_eq]
    refine hom₂_ext fun X => ?_
    change F.functor.map (adj.unit.app X) ≫ 𝟙 _ ≫ adj.counit.app (F.functor.obj X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    exact adj.left_triangle_components X
  right_triangle := by
    rw [rightZigzag_eq]
    refine hom₂_ext fun X => ?_
    change adj.unit.app (G.functor.obj X) ≫ 𝟙 _ ≫ G.functor.map (adj.counit.app X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    exact adj.right_triangle_components X

end BordismPresentation.ModularObjectOfCategory
