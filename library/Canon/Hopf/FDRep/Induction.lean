/-
The adjunction of induction and restriction of finite-dimensional representations
and the monad of a morphism of Hopf algebras.
-/
import Canon.Hopf.FDRep.Induce
import Canon.Hopf.FDRep.Restrict
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Induction of finite-dimensional representations

For a morphism `φ : A → B` of algebras over a field, with `B` finite-dimensional, induction
`X ↦ B ⊗_A X` is left adjoint to restriction along `φ`; when `φ` is a morphism of bialgebras the
adjunction gives the monad `X ↦ B ⊗_A X` of the representations of `A`.

## Main definitions

* `Hopf.FDRep.induceAdjunction φ`: the adjunction between them.
* `Hopf.FDRep.inductionMonad φ`: the monad `X ↦ B ⊗_A X` on representations of `A`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct

namespace FDRep

section Induce

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

omit [FiniteDimensional k B] in
/-- `b φ(a) ⊗ x = b ⊗ a x` in `B ⊗_A X`. -/
theorem inducedMk_mul (X : FDRep k A) (b : B) (a : A) (x : X.V) :
    inducedMk φ X (b * φ a) x = inducedMk φ X b (X.ρ a x) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(b, a, x), rfl⟩)

/-- The bijection between morphisms `f` out of `B ⊗_A X` and homomorphisms `g` to restrictions:
`g(x) = f(1 ⊗ x)` and `f(b ⊗ x) = b g(x)`. -/
noncomputable def inducedHomEquiv (X : FDRep k A) (M : FDRep k B) :
    (inducedObj φ X ⟶ M) ≃ (X ⟶ (restrict φ).obj M) where
  toFun f := ⟨f.1 ∘ₗ inducedMk φ X 1, fun a => LinearMap.ext fun x => by
    change f.1 (inducedMk φ X 1 (X.ρ a x)) = M.ρ (φ a) (f.1 (inducedMk φ X 1 x))
    rw [← IsRepHom.apply f.2, inducedObj_ρ_inducedMk, mul_one, ← inducedMk_mul, one_mul]⟩
  invFun g := ⟨(inducedRelations φ X).liftQ (TensorProduct.lift (M.ρ.toLinearMap.compl₂ g.1)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      have h := IsRepHom.apply g.2 p.2.1 p.2.2
      simp_all),
    fun b => inducedSpace_ext φ fun c x => by
      change M.ρ (b * c) (g.1 x) = M.ρ b (M.ρ c (g.1 x))
      rw [map_mul]; rfl⟩
  left_inv f := hom_ext (inducedSpace_ext φ fun b x => by
    change M.ρ b (f.1 (inducedMk φ X 1 x)) = _
    rw [← IsRepHom.apply f.2, inducedObj_ρ_inducedMk, mul_one])
  right_inv g := hom_ext (LinearMap.ext fun x => by
    change M.ρ 1 (g.1 x) = g.1 x
    rw [map_one]; rfl)

/-- The adjunction between induction and restriction in the setting of finite-dimensional
representations: the functor `X ↦ B ⊗_A X` is left adjoint to restriction, a morphism `f` out of
`B ⊗_A X` corresponding to `x ↦ f(1 ⊗ x)` and a morphism `g` to `b ⊗ x ↦ b g(x)`, naturally in
both variables.

See more: webb-finite-group-rep-theory p.65
Convention: the special setting of representations over a field k: the categories are those of finite-dimensional modules over k-algebras, and B is finite-dimensional so that B ⊗_A − is a functor between them (`FDRep.induce`); the isomorphism of Hom sets is given as an adjunction of functors. -/
noncomputable def induceAdjunction : induce φ ⊣ restrict φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := inducedHomEquiv φ
      homEquiv_naturality_left_symm := fun _ _ => hom_ext (inducedSpace_ext φ fun _ _ => rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

end Induce

section Bialgebra

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] (φ : A →ₐc[k] B)

variable [FiniteDimensional k B]

/-- The monad `T = B ⊗_A -` on finite-dimensional representations of `A` of a morphism of
bialgebras `φ : A → B`: its functor is restriction after induction, its multiplication and unit
come from those of `B`.

See more: standard textbooks
Convention: the setting is the one of Hopf monads, φ a morphism of bialgebras; the monad uses only its algebra map, and its opmonoidal structure is given separately. As for the adjunction, k is a field and B and all representations are finite-dimensional. -/
noncomputable def inductionMonad : Monad (FDRep k A) :=
  (induceAdjunction (φ : A →ₐ[k] B)).toMonad

end Bialgebra

end FDRep

end Hopf
