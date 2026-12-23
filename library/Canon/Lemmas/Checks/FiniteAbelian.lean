/-
Finite linear abelian categories are the categories of modules over finite-dimensional algebras.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple

/-!
# Finite linear abelian categories

`TensorCat.IsFiniteAbelian` lists intrinsic properties of a linear category. It holds for the
module categories of finite-dimensional algebras and, up to linear equivalence, for no others,
which is the other usual definition.

## Main statements

* `Checks.isFiniteAbelian_iff_exists_equivalence`: the two definitions of finiteness agree.
-/

open CategoryTheory Limits TensorCat

namespace Checks

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A linear category has the intrinsic properties (abelian, spaces of morphisms of finite
dimension, objects of finite length, enough projectives, finitely many simple objects) exactly when
some finite-dimensional algebra `A` and a linear equivalence identify it with the category of
finitely generated `A`-modules. -/
theorem isFiniteAbelian_iff_exists_equivalence :
    IsFiniteAbelian k C ↔
      ∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (e : C ≌ FGModuleCat.{v} A), e.functor.Additive ∧ e.functor.Linear k := by
  refine ⟨fun _ => IsFiniteAbelian.exists_equivalence_fgModuleCat k C, ?_⟩
  rintro ⟨A, _, _, _, e, _, _⟩
  exact (isFiniteAbelian_congr k e).2 (FiniteModules.isFiniteAbelian k A)

end Checks
