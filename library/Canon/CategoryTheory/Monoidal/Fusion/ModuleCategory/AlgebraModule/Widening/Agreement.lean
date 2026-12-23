import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.AlgebraModule

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction _root_.CategoryTheory.Limits

universe w w' v₁ u₁ v u

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [HasZeroMorphisms M] [MonoidalLeftAction C M]

/-- For an idempotent `e = π ≫ ι` of `𝟙` split through `𝟙_e` (`ι ≫ π = 𝟙`), `e` acts on `m` by
zero iff `𝟙_e ⊙ m` is a zero object. No additivity or exactness of the action is used.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.12.9. -/
theorem actionHomLeft_eq_zero_iff_isZero_of_split {E : C} (π : 𝟙_ C ⟶ E) (ι : E ⟶ 𝟙_ C)
    (h : ι ≫ π = 𝟙 E) (m : M) : (π ≫ ι) ⊵ₗ m = 0 ↔ IsZero (E ⊙ₗ m) := by
  constructor
  · intro h0
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (E ⊙ₗ m) = (ι ≫ (π ≫ ι) ≫ π) ⊵ₗ m := by
          rw [Category.assoc, reassoc_of% h, h, id_actionHomLeft]
      _ = ι ⊵ₗ m ≫ (π ≫ ι) ⊵ₗ m ≫ π ⊵ₗ m := by
          rw [comp_actionHomLeft, comp_actionHomLeft]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  · intro hz
    rw [comp_actionHomLeft, hz.eq_of_tgt (π ⊵ₗ m) 0, zero_comp]

/-- If `e ≫ e' = e'` (for idempotents: the summand cut out by `e'` lies in the one cut out by
`e`) and `e'` acts on `m` by a nonzero morphism, then so does `e`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.12.9. -/
theorem actionHomLeft_ne_zero_of_comp_eq {e e' : 𝟙_ C ⟶ 𝟙_ C} (h : e ≫ e' = e') {m : M}
    (h' : e' ⊵ₗ m ≠ 0) : e ⊵ₗ m ≠ 0 := by
  intro h0
  apply h'
  rw [← h, comp_actionHomLeft, h0, zero_comp]

end CategoryTheory.MonoidalCategory
