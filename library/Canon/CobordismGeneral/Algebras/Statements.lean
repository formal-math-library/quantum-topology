import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismGeneral.Algebras
import Canon.Frobenius.Separable
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.ZeroTruncated
import Canon.Morita.Bicategory
import Canon.TensorCat.TC.Presentation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Framed two-dimensional field theories with values in algebras

Over a field `k` the algebras of at most countable dimension, their bimodules of at most countable
dimension and the maps of bimodules are modelled by a small symmetric monoidal `(∞, 2)`-category,
in the sense of the framed cobordism hypothesis in dimension two.  Its fully dualizable objects are
the finite-dimensional separable algebras up to Morita equivalence, and these classify the framed
two-dimensional field theories with values in it.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open scoped TensorProduct Cardinal

namespace CobordismGeneral

open Morita

/-- **Framed two-dimensional theories with values in algebras are separable algebras.** Let `k` be
a field. There are a small symmetric monoidal `(∞, 2)`-category `C` and an assignment `A ↦ [A]` of
an object of `C` to each `k`-algebra, used only for the algebras of at most countable dimension,
with the following properties, in which algebras and bimodules have at most countable dimension.

1. Every object of `C` is equivalent to some `[A]`.
2. The morphism `(∞, 1)`-category from `[A]` to `[B]` has discrete mapping spaces, and there are
   equivalences of its homotopy category with the category of `(A, B)`-bimodules under which an
   identity goes to the regular bimodule and a composite to the relative tensor product, up to
   isomorphism.
3. `[k]` is a unit object and `[A ⊗[k] B]` is a monoidal product of `[A]` and `[B]`.
4. `[A]` is fully dualizable exactly when `A` is Morita equivalent to a finite-dimensional
   separable algebra.
5. Evaluation at the framed point is a bijection from the components of the space of framed
   field theories with values in `C` onto the Morita classes of finite-dimensional separable
   algebras: a theory goes to the class of `B` exactly when its value at the point is equivalent
   to `[B]`.

In particular `[k × k]` is the value at the point of a field theory, and `[k[x]]` and
`[k[x]/(x²)]` are not, the latter algebra being that of dual numbers.

Morita equivalence is equivalence in the bicategory of algebras, bimodules and bimodule maps.

Catalogue: qt-thm-w-framed-2d-theories-in-algebras-are-separable-algebras

See more: schommer-pries-thesis-2d-extended-tqft p.264
Convention: a morphism from A to B is an (A,B)-bimodule composed in the order of travel, as in the library's bicategory of algebras, the thesis using the opposite of the two possible orders; C lies in the lowest universe, as in the framed statement at n = 2, so k does too; the values of the assignment on algebras of larger dimension are arbitrary and unused; separable means having a separability idempotent, equivalent to projectivity as a bimodule. -/
theorem exists_algebras_framedTheories_equiv_separable (k : Type) [Field k] :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      IsSymmetricMonoidalComplete C ∧
      ∃ obj : Alg2.{0} k → (C.obj (1 : ℕ)).Obj,
        (∀ x : (C.obj (1 : ℕ)).Obj, ∃ A : Alg2.{0} k,
          Module.rank k A.carrier ≤ ℵ₀ ∧ IsEquivalentObj (C.obj (1 : ℕ)) x (obj A)) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          ∀ f g : ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj,
            IsHomotopicallyDiscrete
              (((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace f g).core) ∧
        (∃ Φ : ∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
            (hoCat ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)) ≌
              ObjectProperty.FullSubcategory (C := A ⟶ B)
                (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀)),
          (∀ A (hA : Module.rank k A.carrier ≤ ℵ₀) a,
            IsIdentityArrow (C.obj (1 : ℕ)) a →
              Nonempty (((Φ A A hA hA).functor.obj a).obj ≅ 𝟙 A)) ∧
          ∀ A B D (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀)
            (hD : Module.rank k D.carrier ≤ ℵ₀) a b c,
            IsCompositeArrow (C.obj (1 : ℕ)) a b c →
              Nonempty (((Φ A D hA hD).functor.obj c).obj ≅
                ((Φ A B hA hB).functor.obj a).obj ≫ ((Φ B D hB hD).functor.obj b).obj)) ∧
        TensorCat.IsUnitObj C (m := (1 : ℕ)) (obj ⟨k⟩) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          TensorCat.IsTensorObj C (obj A) (obj B) (obj ⟨A.carrier ⊗[k] B.carrier⟩)) ∧
        (∀ A : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ →
          (IsFullyDualizable C (obj A) ↔ ∃ B : Alg2.{0} k,
            Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
              Nonempty (Bicategory.Equivalence A B))) ∧
        (∃ e : SSet.π₀ (symmMonoidalFun (PBordFrGamma 2 2) C).core ≃
            Quot fun B B' : {B : Alg2.{0} k //
                Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier} =>
              Nonempty (Bicategory.Equivalence B.1 B'.1),
          ∀ Z B, e (SSet.π₀.mk Z) = Quot.mk _ B ↔
            IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj B.1)) ∧
        (∃ Z, IsEquivalentObj (C.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨k × k⟩)) ∧
        ∀ Z,
          ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨Polynomial k⟩) ∧
            ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨DualNumber k⟩) :=
  sorry

end CobordismGeneral
