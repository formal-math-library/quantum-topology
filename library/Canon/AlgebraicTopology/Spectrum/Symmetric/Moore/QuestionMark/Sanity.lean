import Canon.AlgebraicTopology.Spectrum.Symmetric.Moore.QuestionMark
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.FieldSimp

universe v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Pretriangulated.Sanity

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [MonoidalCategory C]

section QuestionMark

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {η : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C} {C₂ : MooreSpectrum C 2 1}

/-- Characterisation: a question mark complex exists only if `2η = 0`, since `η⟦1⟧` factors
through the top-cell map `∂ : C2 → 𝕊⟦1⟧`, and `2∂ = 0`. -/
theorem two_smul_eta (Q : QuestionMarkComplex η C₂) : (2 : ℤ) • η = 0 := by
  have hbd : ((2 : ℤ) • C₂.bdry) = 0 := by
    have := comp_distTriang_mor_zero₃₁ _ C₂.distinguished
    change C₂.bdry ≫ ((((2 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ C))⟦(1 : ℤ)⟧' = 0 at this
    rw [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul, Category.comp_id] at this
    simpa using this
  have h : (shiftFunctorAdd' C 1 1 2 (by omega)).hom.app (𝟙_ C) ≫
      ((2 : ℤ) • η)⟦(1 : ℤ)⟧' = 0 := by
    rw [Functor.map_zsmul, Preadditive.comp_zsmul, ← Q.lift_bdry, ← Preadditive.comp_zsmul, hbd,
      comp_zero]
  have h' := (cancel_epi _).1 (h.trans comp_zero.symm)
  exact (shiftFunctor C (1 : ℤ)).map_injective (by rw [h', Functor.map_zero])

/-- Non-instance: if `η ≠ 0`, the attaching map `η̃` is essential, so `Q` is not `C2 ∨ S³`. -/
theorem lift_ne_zero (hη : η ≠ 0) (Q : QuestionMarkComplex η C₂) : Q.lift ≠ 0 := by
  intro h
  have h' := Q.lift_bdry
  rw [h, zero_comp] at h'
  have h'' := (cancel_epi _).1 (h'.symm.trans comp_zero.symm)
  exact hη ((shiftFunctor C (1 : ℤ)).map_injective (by rw [h'', Functor.map_zero]))

/-- Agreement: maps `X → F(Q, S³)` are maps `Q ∧ X → S³`, the defining property of the
Spanier–Whitehead dual `F(Q, S³)`. -/
theorem dual_homEquiv [MonoidalClosed C] (Q : QuestionMarkComplex η C₂) (X : C) :
    Nonempty ((X ⟶ Q.dual) ≃ (Q.obj ⊗ X ⟶ (𝟙_ C)⟦(3 : ℤ)⟧)) :=
  ⟨((ihom.adjunction Q.obj).homEquiv _ _).symm⟩

/-- Non-instance: the top cell of a question mark complex is attached essentially, `η̃ ≠ 0`, so
`Q` is never the split complex `C2 ∨ S³`. -/
theorem hopf_lift_ne_zero (Q : HopfQuestionMarkComplex η C₂) : Q.lift ≠ 0 :=
  lift_ne_zero Q.eta_ne_zero Q.toQuestionMarkComplex

/-- Characterisation: over a question mark complex, `π_1 𝕊 = {0, η}`: every map `𝕊⟦1⟧ → 𝕊` is
`0` or `η`. -/
theorem hopf_hom_eq_zero_or_eq (Q : HopfQuestionMarkComplex η C₂)
    (f : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C) : f = 0 ∨ f = η := by
  obtain ⟨n, rfl⟩ := Q.eta_generates f
  have h2 := two_smul_eta Q.toQuestionMarkComplex
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left
    rw [mul_comm, mul_smul, h2, smul_zero]
  · right
    rw [add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]

end QuestionMark

end CategoryTheory.Pretriangulated.Sanity
