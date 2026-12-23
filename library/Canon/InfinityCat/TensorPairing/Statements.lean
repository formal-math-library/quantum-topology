import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.TensorPairing

/-!
# Tensoring with a category of modules

Over a presentably symmetric monoidal infinity-category, the tensor product of the left modules
over an algebra with a presentable module is the infinity-category of left modules in it.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Tensoring with a category of modules.  Let `C` be a presentably symmetric monoidal
infinity-category, `(s, r)` a `C`-module `M` in presentable infinity-categories and `A` an
associative algebra in `C`.  The pairing `(N, m) ↦ N ⊗ m`, `A` acting through `N`, exists as a
functor from pairs of a left `A`-module in `C` and an object of `M` to `LMod_A(M)`, and every
such pairing exhibits `LMod_A(M)`, with its structure of a `C`-module, as the tensor product
`LMod_A(C) ⊗_C M` in presentable infinity-categories: the functor that it induces on the tensor
product is an equivalence of `C`-modules.

Catalogue: qt-thm-w-gl-modules-as-relative-tensor-product
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry.
See more: lurie-ha p.737
Convention: the tensor product over `C` is given by its universal property for bilinear functors, so the induced functor is an equivalence exactly if the pairing is universal; the algebra acts from the left where the source writes right modules; small means `w`-small, the infinity-categories are large. -/
theorem leftModules_moduleTensorProduct
    (C : SymmetricMonoidalInfinityCategory.{w + 1})
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {M : SSet.{w + 1}}
    (s : M ⟶ NMarked.{w + 1} Unit) (r : M ⟶ C.total)
    (hM : IsPresentableCommutativeModule.{w} C.proj s r)
    (A : (algebraObjects (associativeMonoidal C.proj)) _⦋0⦌) :
    Nonempty (TensorPairing C.proj s r A) ∧
      ∀ P : TensorPairing C.proj s r A,
        IsModuleTensorProduct.{w} C.proj
          (leftModuleFamily.toBase C.proj (selfModule.toBase C.proj)
            (selfModule.toAlgebra C.proj) A)
          (leftModuleFamily.toAlgebra C.proj (selfModule.toBase C.proj)
            (selfModule.toAlgebra C.proj) A)
          s r
          (leftModuleFamily.toBase C.proj s r A) (leftModuleFamily.toAlgebra C.proj s r A)
          P.map :=
  sorry

end InfinityCat
