import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

namespace CoherenceBasicWrongReadings

/-- The objects `(x, y)`, `x y : Fin 2`, as the vertices of a quiver of generators. -/
def Sq : Type := Fin 2 × Fin 2

/-- The generators of the product: `f × y : (0, y) ⟶ (1, y)` and `x × g : (x, 0) ⟶ (x, 1)`. -/
inductive Gen : Sq → Sq → Type
  | left (y : Fin 2) : Gen (0, y) (1, y)
  | right (x : Fin 2) : Gen (x, 0) (x, 1)

instance : Quiver Sq := ⟨Gen⟩

/-- Under the disjoint-union reading the discrete categories on two and on three objects do not give
six objects (they give five: so the proof counts; the statement denies six only). -/
theorem disjoint_union_not_six :
    ¬ Nonempty (CategoryTheory.Discrete (Fin 2) ⊕ CategoryTheory.Discrete (Fin 3) ≃ Fin 6) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr
    ((Equiv.sumCongr CategoryTheory.discreteEquiv CategoryTheory.discreteEquiv).symm.trans e)
  simp at h

/-- Without the commuting square there are two distinct paths of generators from `(0, 0)` to
`(1, 1)`: the paths `(0, 0) ⟶ (1, 1)` in the free category on the generators do not form a
subsingleton. -/
theorem generators_without_square_two_paths :
    ¬ Subsingleton (Quiver.Path (V := Sq) (0, 0) (1, 1)) := by
  intro h
  have e := h.elim
    (@Quiver.Path.cons Sq _ (0, 0) (1, 0) (1, 1)
      (@Quiver.Path.cons Sq _ (0, 0) (0, 0) (1, 0) Quiver.Path.nil (Gen.left 0)) (Gen.right 1))
    (@Quiver.Path.cons Sq _ (0, 0) (0, 1) (1, 1)
      (@Quiver.Path.cons Sq _ (0, 0) (0, 0) (0, 1) Quiver.Path.nil (Gen.right 0)) (Gen.left 1))
  have hv := Quiver.Path.obj_eq_of_cons_eq_cons e
  have h1 : (1 : Fin 2) = 0 := congrArg Prod.fst (hv : ((1, 0) : Fin 2 × Fin 2) = (0, 1))
  exact absurd h1 (by decide)

/-- Under a reading whose morphisms `(x, y) ⟶ (x', y')` are a morphism of either factor (a sum
in place of a product), there is a morphism `(0, false) ⟶ (1, true)` of `Fin 2` and
`Discrete Bool`: the arrow `0 ⟶ 1` of `Fin 2`. -/
theorem sum_reading_hom_nonempty :
    Nonempty (((0 : Fin 2) ⟶ 1) ⊕
      ((⟨false⟩ : CategoryTheory.Discrete Bool) ⟶ ⟨true⟩)) :=
  ⟨Sum.inl (CategoryTheory.homOfLE (by decide))⟩

end CoherenceBasicWrongReadings
