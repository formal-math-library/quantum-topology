import Canon.Lemmas.ComplementaryLemmas.DualHopf.Transpose
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# The dual of a Hopf monoid

The dual `A'` of a comonoid `A` is a monoid, the dual of a monoid is a comonoid and, in a symmetric
monoidal category, the dual of a Hopf monoid is a Hopf monoid. Each structure map of `A'` is the
transpose of the dual structure map of `A`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj

noncomputable section

namespace ComplementaryLemmas.DualHopf

variable {C : Type*} [Category* C] [MonoidalCategory C] (A A' : C) [ExactPairing A A']

/-- The dual of a comonoid is a monoid. -/
abbrev dualMonObj [ComonObj A] : MonObj A' where
  one := transpose (Y' := 𝟙_ C) ε[A]
  mul := transpose (Y' := A' ⊗ A') Δ[A]
  one_mul := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have h := hΔ.comp ((isTranspose_transpose (X' := A') (Y' := 𝟙_ C) ε[A]).whiskerLeft A A')
    rw [comul_counit] at h
    exact h.eq (isTranspose_rightUnitor.inv (g := (λ_ A').symm))
  mul_one := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have h := hΔ.comp ((isTranspose_transpose (X' := A') (Y' := 𝟙_ C) ε[A]).whiskerRight A A')
    rw [counit_comul] at h
    exact h.eq (isTranspose_leftUnitor.inv (g := (ρ_ A').symm))
  mul_assoc := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have h := hΔ.comp (hΔ.whiskerLeft A A')
    rw [comul_assoc, ← Category.assoc] at h
    exact h.eq ((hΔ.comp (hΔ.whiskerRight A A')).comp isTranspose_associator)

/-- The dual of a monoid is a comonoid. -/
abbrev dualComonObj [MonObj A] : ComonObj A' where
  counit := transpose (X' := 𝟙_ C) η[A]
  comul := transpose (X' := A' ⊗ A') μ[A]
  counit_comul := by
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := ((isTranspose_transpose (X' := 𝟙_ C) η[A]).whiskerLeft A A').comp hμ
    rw [mul_one] at h
    exact h.eq isTranspose_rightUnitor
  comul_counit := by
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := ((isTranspose_transpose (X' := 𝟙_ C) η[A]).whiskerRight A A').comp hμ
    rw [one_mul] at h
    exact h.eq isTranspose_leftUnitor
  comul_assoc := by
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := (hμ.whiskerRight A A').comp hμ
    rw [MonObj.mul_assoc, ← Category.assoc] at h
    exact h.eq ((isTranspose_associator.comp (hμ.whiskerLeft A A')).comp hμ)

/-- The dual of a Hopf monoid is a Hopf monoid. -/
abbrev dualHopfObj {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] (A A' : C)
    [ExactPairing A A'] [HopfObj A] : HopfObj A' where
  __ := dualMonObj A A'
  __ := dualComonObj A A'
  mul_comul := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := hμ.comp hΔ
    rw [BimonObj.mul_comul, ← Category.assoc] at h
    exact h.eq (((hΔ.tensorHom hΔ).comp isTranspose_tensorμ).comp (hμ.tensorHom hμ))
  one_comul := by
    have hε := isTranspose_transpose (X' := A') (Y' := 𝟙_ C) ε[A]
    have h := (isTranspose_transpose (X' := A' ⊗ A') μ[A]).comp hε
    rw [BimonObj.mul_counit] at h
    refine (h.eq ((hε.tensorHom hε).comp isTranspose_leftUnitor)).trans ?_
    rw [← unitors_inv_equal]
    rfl
  mul_counit := by
    have hη := isTranspose_transpose (X' := 𝟙_ C) (Y' := A') η[A]
    have h := hη.comp (isTranspose_transpose (Y' := A' ⊗ A') Δ[A])
    rw [BimonObj.one_comul] at h
    refine (h.eq ((isTranspose_leftUnitor.inv (g := (ρ_ (𝟙_ C)).symm)).comp
      (hη.tensorHom hη))).trans ?_
    change _ ≫ (ρ_ (𝟙_ C)).hom = _
    rw [← unitors_equal]
    rfl
  one_counit := by
    have h := (isTranspose_transpose (X' := 𝟙_ C) (Y' := A') η[A]).comp
      (isTranspose_transpose (Y' := 𝟙_ C) ε[A])
    rw [BimonObj.one_counit] at h
    exact h.eq isTranspose_id
  antipode := transpose 𝒮[A]
  antipode_left := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := (hΔ.comp ((isTranspose_transpose 𝒮[A]).whiskerLeft A A')).comp hμ
    rw [Category.assoc, antipode_right] at h
    exact h.eq ((isTranspose_transpose (Y' := 𝟙_ C) ε[A]).comp (isTranspose_transpose η[A]))
  antipode_right := by
    have hΔ := isTranspose_transpose (X' := A') (Y' := A' ⊗ A') Δ[A]
    have hμ := isTranspose_transpose (X' := A' ⊗ A') (Y' := A') μ[A]
    have h := (hΔ.comp ((isTranspose_transpose 𝒮[A]).whiskerRight A A')).comp hμ
    rw [Category.assoc, antipode_left] at h
    exact h.eq ((isTranspose_transpose (Y' := 𝟙_ C) ε[A]).comp (isTranspose_transpose η[A]))

/-- A Hopf monoid structure is determined by its five structure maps. -/
theorem hopfObj_ext {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    {H K : HopfObj X} (mul : H.mul = K.mul) (one : H.one = K.one) (comul : H.comul = K.comul)
    (counit : H.counit = K.counit) (antipode : H.antipode = K.antipode) : H = K := by
  obtain @⟨@⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _, _, _⟩, _, _, _⟩ := H
  obtain @⟨@⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _, _, _⟩, _, _, _⟩ := K
  subst mul one comul counit antipode
  rfl

end ComplementaryLemmas.DualHopf
