import Canon.Algebra.Homology.DerivedCategory.Complex.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory Limits

namespace DerivedCategory.Minus

/-- Placed in degree `1`, the vector space `ℚ` has nonzero cohomology in degree `1` and zero
cohomology in degree `0`: a zero functor, or one that always places its object in degree `0`,
would fail one of the two clauses.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0-sanity-4. -/
theorem homology_singleFunctor_one_rat :
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    ¬ IsZero ((homologyFunctor _ 1).obj (Minus.ι.obj
        ((singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)))) ∧
      IsZero ((homologyFunctor _ 0).obj (Minus.ι.obj
        ((singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)))) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : IsZero (ModuleCat.of ℚ ℚ) :=
      h.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 1).app _).symm
    have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 h'
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  · change IsZero ((homologyFunctor _ 0).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)))
    exact DerivedCategory.isZero_of_isGE _ 1 0 (by norm_num)

end DerivedCategory.Minus

