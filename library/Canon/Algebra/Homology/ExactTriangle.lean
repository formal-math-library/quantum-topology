import Canon.Algebra.Module.GradedModule.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

universe v u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- An exact functor: a functor `F` that sends short exact sequences to short exact sequences.
For every short exact `0 → X₁ → X₂ → X₃ → 0`, the image pair `F X₁ → F X₂ → F X₃` composes to zero
and `0 → F X₁ → F X₂ → F X₃ → 0` is short exact. Davis–Kirk take `F : R-MOD → R-MOD`, which is the
case `C = D = ModuleCat R`. Additivity is not assumed.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.1.
See more: Sharifi, Homological Algebra, Lemma 2.5.2; Stacks Project, Tag 010N; Sharifi, Abstract
Algebra, Definition 12.5.1.
Catalogue: ht-def-exact-functor. -/
def PreservesShortExact (F : C ⥤ D) : Prop :=
  ∀ S : ShortComplex C, S.ShortExact →
    ∃ w : F.map S.f ≫ F.map S.g = 0, (ShortComplex.mk (F.map S.f) (F.map S.g) w).ShortExact

end CategoryTheory.Functor

namespace LinearMap

variable {R : Type u} [Ring R] {A B C : Type v} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [Module R A] [Module R B] [Module R C]

/-- An exact triangle of `R`-modules: `R`-linear maps `α : A → B`, `β : B → C`, `γ : C → A` with
`ker β = im α`, `ker γ = im β` and `ker α = im γ`. This is a three-term cyclic exact sequence
(Massey), not a distinguished triangle.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.30.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-def-exact-triangle. -/
def IsExactTriangle (α : A →ₗ[R] B) (β : B →ₗ[R] C) (γ : C →ₗ[R] A) : Prop :=
  Function.Exact α β ∧ Function.Exact β γ ∧ Function.Exact γ α

end LinearMap

namespace CategoryTheory.GradedModuleCat

variable {R : Type u} [Ring R] {A B C : GradedModuleCat.{u, v} R} {a b c : ℤ}

/-- An exact triangle of graded `R`-modules `A_*`, `B_*`, `C_*` with maps of specified degrees
`a`, `b`, `c`: families `α_q : A_q → B_{q+a}`, `β_q : B_q → C_{q+b}`, `γ_q : C_q → A_{q+c}` of
`R`-linear maps, so that `α(A_q) ⊆ B_{q+a}` and so on. In every degree, `ker β = im α` on
`B_{q+a}`, `ker γ = im β` on `C_{q+b}` and `ker α = im γ` on `A_{q+c}`. The long exact sequence
of a pair is the case `a = b = 0`, `c = -1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.30.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-def-exact-triangle. -/
def IsExactTriangle (α : ∀ q, A q ⟶ B (q + a)) (β : ∀ q, B q ⟶ C (q + b))
    (γ : ∀ q, C q ⟶ A (q + c)) : Prop :=
  (∀ q, Function.Exact (α q).hom (β (q + a)).hom) ∧
    (∀ q, Function.Exact (β q).hom (γ (q + b)).hom) ∧
    (∀ q, Function.Exact (γ q).hom (α (q + c)).hom)

end CategoryTheory.GradedModuleCat
