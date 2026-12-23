/-
Statement: finite-dimensional vector spaces are a unit for the Deligne tensor product.
-/
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.FiniteCopower

/-!
# Vector spaces as a unit for the Deligne tensor product

A copower of a linear abelian category by finite-dimensional vector spaces exhibits the category
as the Deligne tensor product of vector spaces with it.
-/

open CategoryTheory Limits

namespace Export

universe w

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]

/-- Let `act` be a copower of `C` by finite-dimensional vector spaces.  Then `act` is right exact
in each variable and exhibits `C` as the Deligne tensor product of vector spaces with `C`, so every
such product is equivalent to `C`, compatibly with the two bifunctors.

Catalogue: qt-thm-w-export-unitvect-copower-isdeligneproduct
Convention: the bifunctor is given in curried form, and `C` and the targets of the universal property lie in the universes of the category of finite-dimensional vector spaces over `k`. -/
theorem copower_isDeligneTensorProduct (act : FGModuleCat.{w} k ⥤ C ⥤ C)
    (hact : TensorCat.IsFiniteCopower k act) :
    TensorCat.IsRightExactBilinear k act ∧ TensorCat.IsDeligneTensorProduct k act ∧
      ∀ (P : Type (w + 1)) [Category.{w} P] [Abelian P] [Linear k P]
        (T : FGModuleCat.{w} k ⥤ C ⥤ P), TensorCat.IsDeligneTensorProduct k T →
        ∃ e : C ≌ P, e.functor.Additive ∧ e.functor.Linear k ∧
          Nonempty (act ⋙ (Functor.whiskeringRight C C P).obj e.functor ≅ T) :=
  sorry

end Export
