/-
Every symmetric monoidal bicategory is presented by its own cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.Bicategory.FreeSymmetric.CellPresentation

/-!
# The presentation of a symmetric monoidal bicategory by its cells

The model of the presentation of a symmetric monoidal bicategory `M` by all its objects, all its
1-cells and all its 2-cells, with the equations that hold in `M` for relations, satisfies the
biequivalence criterion.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymMonBicat

/-- The model of the presentation of `M` by all its cells satisfies the biequivalence
criterion: every object is the value of a generating object, every 1-cell between values of
binary words the value of a generating 1-morphism, every 2-cell between values of binary
sentences the value of a generating 2-morphism, and the relations are the equations that hold
in `M`. -/
theorem fullModel_isBiequivalence (M : SymMonBicat.{u, u, u}) :
    (M.fullModel id).IsBiequivalence :=
  ⟨fun c => ⟨.of c, ⟨Bicategory.Equivalence.id c⟩⟩,
    fun _ _ h => ⟨.word (.gen h), ⟨Iso.refl _⟩⟩,
    fun _ _ θ => ⟨.single (.word (.gen θ)), rfl⟩,
    fun p q => M.cellModel_paragraph_eq_iff _ _ _ p q⟩

end SymMonBicat

end CategoryTheory.Bicategory
