/-
Repeated unions in a differential graded symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.HomotopyEquivalence

/-!
# Repeated unions

For objects `c` and `X` of a differential graded symmetric monoidal category, `power c n X` is the
union of `n` copies of `c` and `X`.

## Main definitions

* `CategoryTheory.DGSymmetricMonoidalCategory.ClosedIso`: objects joined by a closed isomorphism.
* `CategoryTheory.DGSymmetricMonoidalCategory.power`

## Main results

* `CategoryTheory.DGSymmetricMonoidalCategory.ClosedIso.power_power`
-/

universe w v u

namespace CategoryTheory.DGSymmetricMonoidalCategory

open ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- Two objects are joined by a closed isomorphism of degree `0`. -/
def ClosedIso (X Y : C) : Prop := ∃ e : X ≅ Y, closedDegZero C e.hom

namespace ClosedIso

variable {X X' Y Y' Z : C}

theorem refl (X : C) : ClosedIso X X := ⟨Iso.refl X, (closedDegZero C).id_mem X⟩

theorem symm (h : ClosedIso X Y) : ClosedIso Y X := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, closedDegZero_iso_inv e he⟩

theorem trans (h : ClosedIso X Y) (h' : ClosedIso Y Z) : ClosedIso X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e ≪≫ e', (closedDegZero C).comp_mem _ _ he he'⟩

variable [DGSymmetricMonoidalCategory R C]

theorem tensor (h : ClosedIso X X') (h' : ClosedIso Y Y') :
    ClosedIso (tensorObj X Y) (tensorObj X' Y') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have := isIso_tensorHom he he'
  exact ⟨asIso (tensorHom e.hom e'.hom), closedDegZero_tensorHom he he'⟩

theorem assoc (X Y Z : C) :
    ClosedIso (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z)) :=
  ⟨associator X Y Z, associator_mem X Y Z⟩

theorem braid (X Y : C) : ClosedIso (tensorObj X Y) (tensorObj Y X) :=
  ⟨braiding X Y, braiding_mem X Y⟩

end ClosedIso

variable [DGSymmetricMonoidalCategory R C]

/-- The union of `n` copies of `c` and `X`. -/
def power (c : C) : ℕ → C → C
  | 0, X => X
  | n + 1, X => tensorObj c (power c n X)

theorem ClosedIso.power {X Y : C} (c : C) (h : ClosedIso X Y) :
    ∀ n, ClosedIso (power c n X) (power c n Y)
  | 0 => h
  | n + 1 => (refl c).tensor (h.power c n)

theorem ClosedIso.tensor_power (c X Y : C) :
    ∀ n, ClosedIso (tensorObj X (DGSymmetricMonoidalCategory.power c n Y))
      (DGSymmetricMonoidalCategory.power c n (tensorObj X Y))
  | 0 => refl _
  | n + 1 => ((assoc _ _ _).symm.trans ((braid X c).tensor (refl _))).trans
      ((assoc _ _ _).trans ((refl c).tensor (tensor_power c X Y n)))

theorem ClosedIso.power_power (c X Y : C) (m : ℕ) :
    ∀ n, ClosedIso (tensorObj (DGSymmetricMonoidalCategory.power c n X)
      (DGSymmetricMonoidalCategory.power c m Y))
        (DGSymmetricMonoidalCategory.power c (n + m) (tensorObj X Y))
  | 0 => by
    rw [zero_add]
    exact tensor_power c X Y m
  | n + 1 => by
    rw [Nat.add_right_comm]
    exact (assoc _ _ _).trans ((refl c).tensor (power_power c X Y m n))

end CategoryTheory.DGSymmetricMonoidalCategory
