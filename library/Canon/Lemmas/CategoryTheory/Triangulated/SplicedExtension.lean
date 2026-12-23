import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentCone
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Two spliced extensions whose composite vanishes

Splice short exact sequences `0 → X → Y₀ → X₁ → 0` and `0 → X₁ → Y₁ → X₂ → 0`. If `X₂` has
projective dimension at most one, the composite class in `Ext² X₂ X` vanishes, so `X` lies in
every thick subcategory of the derived category containing `Y₀` and `Y₁`.
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated Abelian DerivedCategory

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S S' : ShortComplex C}

/-- The connecting map of a short exact sequence has its cone in any shift-stable class containing
the middle object. -/
theorem trW_singleδ (hS : S.ShortExact) (P : ObjectProperty (DerivedCategory C))
    [P.IsStableUnderShift ℤ] [P.IsClosedUnderIsomorphisms]
    (h : P ((singleFunctor C 0).obj S.X₂)) :
    P.trW hS.singleδ :=
  ObjectProperty.trW.mk _ (rot_of_distTriang _ (rot_of_distTriang _ hS.singleTriangle_distinguished))
    ((P.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).2 h)

/-- If `X → Y₀ → X₁` and `X₁ → Y₁ → X₂` are short exact and `X₂` has projective dimension at
most one, then `X` lies in every thick subcategory containing `Y₀` and `Y₁`. -/
theorem prop_X₁_of_splice (hS : S.ShortExact) (hS' : S'.ShortExact) (e : S'.X₁ ≅ S.X₃)
    [HasProjectiveDimensionLE S'.X₃ 1] (P : ObjectProperty (DerivedCategory C))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h : P ((singleFunctor C 0).obj S.X₂)) (h' : P ((singleFunctor C 0).obj S'.X₂)) :
    P ((singleFunctor C 0).obj S.X₁) := by
  let := HasExt.standard C
  let α : Ext S'.X₃ S.X₃ 1 := hS'.extClass.comp (Ext.mk₀ e.hom) (add_zero 1)
  have hα : P.trW α.hom := by
    rw [Ext.comp_hom, extClass_hom]
    exact P.trW_shiftedHom_comp (hS'.trW_singleδ P h') (by
      rw [Ext.mk₀_hom, ShiftedHom.mk₀]; exact P.trW_of_isIso _) _
  have hβ : P.trW hS.extClass.hom := by rw [extClass_hom]; exact hS.trW_singleδ P h
  have h₀ : α.comp hS.extClass (rfl : 1 + 1 = 2) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl
  have h₁ : P.trW (α.comp hS.extClass (rfl : 1 + 1 = 2)).hom := by
    rw [Ext.comp_hom]; exact P.trW_shiftedHom_comp hα hβ _
  rw [h₀, Ext.zero_hom] at h₁
  exact (P.prop_shift_iff_of_isStableUnderShift _ ((2 : ℕ) : ℤ)).1 (P.prop_target_of_trW_zero h₁)

end CategoryTheory.ShortComplex.ShortExact
