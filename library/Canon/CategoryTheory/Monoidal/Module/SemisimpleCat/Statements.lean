import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.CategoryTheory.Monoidal.Module.LeftModules
import Canon.CategoryTheory.Monoidal.Module.RelativeTensor
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement: the idempotent completion of a delooped multifusion category is `Mod(A)`
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory

namespace CategoryTheory.SemisimpleModuleCat

/-- Let `A` be a multifusion category over an algebraically closed field `k` of characteristic
zero, and let the idempotent completion of its delooping be taken, whose objects are the
separable algebras in `A`, whose 1-morphisms `R ⟶ S` are the `S`-`R`-bimodules and whose
composition is the relative tensor product. There is a pseudofunctor from it to the bicategory
`Mod(A)` of finite semisimple right `A`-module categories which is an equivalence of
bicategories and such that: the image of `R` is equivalent in `Mod(A)` to the module category
`SemisimpleModuleCat.leftModules k R` of left `R`-modules, by some 1-morphism `e R`, which is
`k`-linear for the sums and multiples of maps of `A`; under these
equivalences the image of a bimodule `N` is the module functor `N ⊗_R -`; and the image of a
bimodule map `η` is the module transformation that `η ⊗ -` induces.

Catalogue: qt-thm-w-condensation-completion-of-a-one-object-deloopin
First proved or stated (we believe): Ostrik (2003), Module categories, weak Hopf algebras and modular invariants; Douglas, Schommer-Pries, Snyder (2020), Dualizable tensor categories; Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds.
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
theorem exists_isEquivalence_idempotentCompletion_deloop (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsMultifusion k A] :
    haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k A
    ∃ (F : SeparableMonad (MonoidalDelooping A) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k A)
      (e : ∀ P : SeparableMonad (MonoidalDelooping A),
        leftModules k P.algebra P.isSeparableAlgebra_algebra ⟶ F.obj P)
      (G : ∀ {P Q : SeparableMonad (MonoidalDelooping A)}, (P ⟶ Q) →
        (leftModules k P.algebra P.isSeparableAlgebra_algebra ⟶
          leftModules k Q.algebra Q.isSeparableAlgebra_algebra))
      (T : ∀ {P Q : SeparableMonad (MonoidalDelooping A)} (M : P ⟶ Q),
        Bimod.TensorFunctorData (SeparableMonad.bimod M) (G M).functor)
      (θ : ∀ {P Q : SeparableMonad (MonoidalDelooping A)} (M : P ⟶ Q),
        G M ≫ e Q ≅ e P ≫ F.map M),
      F.IsEquivalence ∧ (∀ P, (e P).functor.IsEquivalence) ∧
        (∀ P, ∀ {X Y : Mod A P.algebra.X} (f g h : X ⟶ Y) (c : k),
          h.hom = f.hom + c • g.hom →
            (e P).functor.map h = (e P).functor.map f + c • (e P).functor.map g) ∧
        ∀ {P Q : SeparableMonad (MonoidalDelooping A)} {M N : P ⟶ Q} (η : M ⟶ N),
          ∃ a : G M ⟶ G N,
            (∀ X : Mod A P.algebra.X, (T M).π X ≫ (a.1.app X).hom =
                Quiver.Hom.unmop (C := A) η.hom ▷ X.X ≫ (T N).π X) ∧
              (θ M).hom ≫ e P ◁ F.map₂ η = a ▷ e Q ≫ (θ N).hom := sorry

end CategoryTheory.SemisimpleModuleCat
