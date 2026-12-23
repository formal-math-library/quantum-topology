import Canon.Algebra.Homology.DerivedCategory.Complex
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace SingleFunctorDegreeOneWidening

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

/-- The image of the module `ℤ` under `Minus.singleFunctor` in degree `1` has first cohomology
isomorphic to `ℤ`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 38, prose
before Cor. 1.9.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0. -/
theorem nonempty_homology_one_singleFunctor_one :
    Nonempty ((homologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (Minus.ι.obj ((Minus.singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ))) ≅
        ModuleCat.of ℤ ℤ) :=
  ⟨(singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ) 1).app _⟩

/-- The image of the module `ℤ` under `Minus.singleFunctor` in degree `1` is not concentrated in
degree `0`: its first cohomology is nonzero. This negates, at this
instance, the source's standing choice of degree `0`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 38, prose
before Cor. 1.9.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0. -/
theorem not_concentrated_in_degree_zero_singleFunctor_one :
    (1 : ℤ) ≠ 0 ∧ ¬ IsZero ((homologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (Minus.ι.obj ((Minus.singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)))) := by
  refine ⟨one_ne_zero, fun h => ?_⟩
  obtain ⟨e⟩ := nonempty_homology_one_singleFunctor_one
  have hz : IsZero (ModuleCat.of ℤ ℤ) := h.of_iso e.symm
  have hs : Subsingleton ℤ := (ModuleCat.isZero_iff_subsingleton).1 hz
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- A check of the source's case: in degree `0` the image of
`ℤ` has zero first cohomology.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 38, prose
before Cor. 1.9.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0. -/
theorem isZero_homology_one_singleFunctor_zero :
    IsZero ((homologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (Minus.ι.obj ((Minus.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)))) :=
  DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ))
    0 1 (by norm_num)

end SingleFunctorDegreeOneWidening
