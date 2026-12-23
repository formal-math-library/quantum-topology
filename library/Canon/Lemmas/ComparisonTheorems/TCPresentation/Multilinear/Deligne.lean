/-
Deligne tensor products of finite categories are universal for functors of several variables.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FiniteTargets
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Binary

/-!
# Deligne tensor products as universal functors

The Deligne tensor product of two finite linear abelian categories is universal among the functors
of two variables to essentially small linear categories with finite colimits, so it gives a
universal functor of a family of two categories.
-/

universe w

open CategoryTheory CategoryTheory.Limits TensorCat
open scoped ZeroObject

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {I : Type} [DecidableEq I] {C : I → Type (w + 1)}
  [∀ i, Category.{w} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {a b : I}
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The Deligne tensor product of two finite linear abelian categories is a universal functor of the
family of these categories. -/
theorem isUniversalMultilinear_of_isDeligneTensorProduct (hab : a ≠ b) (h : ∀ i, i = a ∨ i = b)
    [IsFiniteAbelian k (C a)] [IsFiniteAbelian k (C b)] {T : C a ⥤ C b ⥤ P}
    (hT : IsDeligneTensorProduct k T) :
    IsUniversalMultilinear k (evalPair C a b ⋙ Functor.uncurry.obj T) := by
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := C a)
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := C b)
  have : Nonempty (C a) := ⟨0⟩
  have : Nonempty (C b) := ⟨0⟩
  exact isUniversalMultilinear_evalPair_comp hab h hT.isRightExactBilinear fun E =>
    isEquivalence_postcompBilinear hT E

end ComparisonTheorems.TCPresentation
