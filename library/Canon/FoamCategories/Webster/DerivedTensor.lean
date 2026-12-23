import Canon.FoamCategories.Webster.DerivedCategory
import Canon.FoamCategories.Webster.TensorFunctor

/-!
# Derived tensor products with bimodules over tensor product algebras

A finite-dimensional graded bimodule `P` over two blocks of tensor product algebras gives the
functor `M ↦ M ⊗ P` of finite-dimensional graded right modules. The left modules of this library
are read as right modules through the reflection of diagrams. The derived tensor product with `P`
is the left derived functor of that functor on the complexes of `C↑`.

## Main definitions

* `FoamCat.Webster.tensorWith`: the functor `M ↦ M ⊗ P` of a bimodule `P`.
* `FoamCat.Webster.IsDerivedTensor`: a functor is the derived tensor product with a bimodule.
-/

universe u v

open CategoryTheory MulOpposite

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- The degrees of the diagrams of a block, in units of `1 / D`. -/
noncomputable abbrev grading (ls : Fin l → I → ℕ) (ν : Multiset I) :
    ℤ → Submodule k (TensorProductAlgebra Q ls ν) :=
  TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν

/-- The pairing in units of `1 / D` is symmetric. -/
theorem form_comm (i j : I) : form C D i j = form C D j i := by
  simp only [form, CartanDatum.pairing, C.symm i j]

/-- The reflection of diagrams keeps the degree. -/
theorem unop_flipHom_mem (n : ℤ) (a : TensorProductAlgebra Q ls ν)
    (ha : a ∈ grading C Q D ls ν n) :
    unop (TensorProductAlgebra.flipHom Q ls a) ∈ grading C Q D ls ν n :=
  TensorProductAlgebra.flip_mem_grading Q ls (form C D) (symmetrizer C D) (form_comm C D) ha

variable [Fact (IsParameterPolynomials C Q)]

variable {C Q D} in
/-- The functor `M ↦ M ⊗ P` of a finite-dimensional graded bimodule on finite-dimensional graded
modules, read as right modules through the reflection of diagrams. It is not derived: its left
derived functor is the one of `IsDerivedTensor`.

See more: webster-knot-invariants-higher-rep p.64
Convention: the underived functor under the one of Definition 6.6, on modules; the tensor product over the algebra of the first block, with the sum of the degrees; left modules are right modules through the reflection of diagrams; any finite-dimensional graded bimodule between two blocks. -/
noncomputable abbrev tensorWith
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)] :
    Mod C Q D ls ν ⥤ Mod C Q D ls' ν' :=
  finiteBimoduleFunctor (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P

/-- The tensor product with a finite-dimensional bimodule has bounded degrees. -/
theorem isDegreeBounded_tensorWith
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)] :
    IsDegreeBounded C Q D (tensorWith P) := by
  obtain ⟨r, hr⟩ := exists_deg_eq_bot (TensorProductAlgebra.flipHom Q ls')
    (unop_flipHom_mem C Q D) P
  refine ⟨-r, fun M j h => tensorDeg_eq_bot P _ j fun a b hab => ?_⟩
  by_cases hb : b < r
  · exact Or.inr (hr b hb)
  · exact Or.inl (h a (by omega))

variable {C Q D} in
/-- The functor `K` between two blocks of derived categories is the derived tensor product
`- ⊗^L P` with the graded bimodule `P`: the bimodule has finite dimension and `K` is the left
derived functor of tensoring with it termwise on the complexes of `C↑`. As a left derived functor
it is unique up to a unique isomorphism compatible with the transformation to `- ⊗ P`. Webster's
functor `B_w` is the case in which `P` is the graded bimodule `B_w`; his functors of cups and caps
are other cases.

See more: standard textbooks
See more: webster-knot-invariants-higher-rep p.64
See more: webster-knot-invariants-higher-rep p.72
Convention: the derived tensor product with any finite-dimensional graded bimodule, a generalisation of Definition 6.6, whose case is P = B_w; D only fixes the unit 1/D of the degrees, the determinant in the source, 0 unused; right modules are left ones through the reflection of diagrams; derived on C↑. -/
def IsDerivedTensor
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    (K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν') : Prop :=
  ∃ _h : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier),
    IsLeftDerived (tensorWith P) (isDegreeBounded_tensorWith C Q D P) K

end FoamCat.Webster
