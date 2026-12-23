import Canon.CategoryTheory.Monoidal.Symmetric.LieObject

universe v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]

/-- A morphism `q : V^{⊗n} ⟶ W` factors through the quotient map `V^{⊗n} ⟶ ∧ⁿV` iff
`sᵢ ≫ q = -q` for every adjacent transposition `sᵢ`, `i < n - 1`: the quotient map is initial
among the maps out of `V^{⊗n}` on which the adjacent transpositions, which generate `Sₙ`, act by
the sign. Module: `Canon.CategoryTheory.Monoidal.Symmetric.LieObject`.
See more: EGNO, Tensor categories, Definition 9.9.5, Remark 9.9.6.
Catalogue: qt-def-exterior-power. -/
theorem MonoidalCategory.exteriorPower_factors_iff [HasFiniteCoproducts C] [HasCokernels C]
    (V : C) (n : ℕ) {W : C} (q : tensorPow V n ⟶ W) :
    (∃ q' : exteriorPower V n ⟶ W,
      cokernel.π (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i) ≫
        q' = q) ↔
      ∀ i : Fin (n - 1), tensorPowSwap V n i ≫ q = -q := by
  have key : (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i) ≫ q =
      0 ↔ ∀ i : Fin (n - 1), tensorPowSwap V n i ≫ q = -q := by
    constructor
    · intro h i
      have hi := Sigma.ι _ i ≫= h
      rw [Sigma.ι_desc_assoc, comp_zero, Preadditive.add_comp, Category.id_comp] at hi
      exact eq_neg_of_add_eq_zero_right hi
    · intro h
      refine Sigma.hom_ext _ _ fun i => ?_
      rw [Sigma.ι_desc_assoc, comp_zero, Preadditive.add_comp, Category.id_comp, h i,
        add_neg_cancel]
  rw [← key]
  constructor
  · rintro ⟨q', rfl⟩
    exact (cokernel.condition_assoc _ q').trans zero_comp
  · intro h
    exact ⟨cokernel.desc _ q h, cokernel.π_desc _ _ _⟩

end CategoryTheory
