import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

section ExactSequence

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]

/-- The sequence `0 → A → B → X` given by `f : A ⟶ B` and `g : B ⟶ X` is left exact if for every
object `T` the sequence `0 → Hom(T,A) → Hom(T,B) → Hom(T,X)` is exact: composition with `f` is
injective, and `b : T ⟶ B` satisfies `b ≫ g = 0` exactly when it factors through `f`. When this
holds, `A` (with `f`) is a kernel of `g`. Stated in any category with zero morphisms, which is
wider than the usual additive category. Not assumed: `f ≫ g = 0` (it follows, taking `b = f`).
Not claimed: anything at `X` (`g` need not be an epimorphism), or that `C` has kernels.
Regime: the usual definition assumes `C` additive; here `C` need only have zero morphisms; recovered by
taking `C` additive, whose zero morphisms are `Preadditive.preadditiveHasZeroMorphisms`.
Original citation: Milne, Class Field Theory.
See more: Stacks Project, Tag 05AA.
Original citation: Milne, Lectures on Étale Cohomology, §7.
See more: Stacks Project, Tag 05AA.
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
def IsLeftExactSequence {A B X : C} (f : A ⟶ B) (g : B ⟶ X) : Prop :=
  ∀ T : C, Function.Injective (fun a : T ⟶ A => a ≫ f) ∧
    ∀ b : T ⟶ B, b ≫ g = 0 ↔ ∃ a : T ⟶ A, a ≫ f = b

/-- The sequence `A → B → X → 0` given by `f : A ⟶ B` and `g : B ⟶ X` is right exact if for every
object `T` the sequence `0 → Hom(X,T) → Hom(B,T) → Hom(A,T)` is exact: precomposition with `g` is
injective, and `b : B ⟶ T` satisfies `f ≫ b = 0` exactly when it factors through `g`. When this
holds, `X` (with `g`) is a cokernel of `f`. Stated in any category with zero morphisms, which is
wider than the usual additive category. Not assumed: `f ≫ g = 0` (it follows, taking `b = g`).
Not claimed: anything at `A` (`f` need not be a monomorphism), or that `C` has cokernels.
Regime: the usual definition assumes `C` additive; here `C` need only have zero morphisms; recovered by
taking `C` additive, whose zero morphisms are `Preadditive.preadditiveHasZeroMorphisms`.
Original citation: Milne, Class Field Theory.
See more: Stacks Project, Tag 05AA.
Original citation: Milne, Lectures on Étale Cohomology, §7.
See more: Stacks Project, Tag 05AA.
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
def IsRightExactSequence {A B X : C} (f : A ⟶ B) (g : B ⟶ X) : Prop :=
  ∀ T : C, Function.Injective (fun c : X ⟶ T => g ≫ c) ∧
    ∀ b : B ⟶ T, f ≫ b = 0 ↔ ∃ c : X ⟶ T, g ≫ c = b

end ExactSequence

section ExactFunctor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- An additive functor `F` is *exact* if it carries exact sequences to exact sequences: every
exact `0 → A → B → X` to an exact `0 → F(A) → F(B) → F(X)`, and every exact `A → B → X → 0` to an
exact `F(A) → F(B) → F(X) → 0` (in the Hom-wise sense of `IsLeftExactSequence` and
`IsRightExactSequence`). Stated for preadditive `C` and `D`, which is wider than the usual
additive categories. The instance `[F.Additive]` is the usual standing assumption on functors;
the body does not read it. Not claimed: that `F` preserves sequences `A → B → X` exact in the
middle, which is not part of the definition; between abelian categories it is equivalent
(`Functor.exact_tfae`).
Regime: the usual definition assumes `C` and `D` additive; here both need only be preadditive; recovered by
taking `C` and `D` additive, since an additive category is in particular preadditive.
Original citation: Milne, Class Field Theory.
See more: Stacks Project, Tag 010N; Sharifi, Homological Algebra, Definition 2.5.1; Sharifi, Abstract
Algebra, Definition 12.5.1.
Catalogue: nt-def-exact-functor. -/
@[nolint unusedArguments]
def Functor.IsExact (F : C ⥤ D) [F.Additive] : Prop :=
  (∀ {A B X : C} (f : A ⟶ B) (g : B ⟶ X),
      IsLeftExactSequence f g → IsLeftExactSequence (F.map f) (F.map g)) ∧
    ∀ {A B X : C} (f : A ⟶ B) (g : B ⟶ X),
      IsRightExactSequence f g → IsRightExactSequence (F.map f) (F.map g)

end ExactFunctor

end CategoryTheory
