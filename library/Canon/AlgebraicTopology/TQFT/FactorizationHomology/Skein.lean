/-
Locally constant factorization algebras with values in a symmetric monoidal category.
-/
import Mathlib.Topology.Sets.Opens
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Locally constant factorization algebras

A factorization algebra assigns an object of a symmetric monoidal category to every open subset of a
space, covariantly, and takes disjoint unions to tensor products.  Its value on an open set is glued
from the values on the subsets of the members of a Weiss cover.

## Main definitions

* `TopologicalSpace.Opens.IsWeissCover U V`: the open sets `V i` form a Weiss cover of `U`.
* `LocallyConstantFactorizationAlgebra X S`: locally constant factorization algebras on `X`.
-/

noncomputable section

open Set Topology CategoryTheory MonoidalCategory Limits TopologicalSpace

universe w u u₁

section FactorizationAlgebra

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.Opens

/-- An open subset is an **open disc** if it is homeomorphic to `ℝⁿ` for some `n`. -/
def IsOpenDisk (U : Opens X) : Prop := ∃ n : ℕ, Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- The open subsets `V i` of `U` form a **Weiss cover** of `U`: every finite set of points of `U`
lies in one of them.  Equivalently, for every `n` their `n`-th powers cover the `n`-th power of `U`:
`TopologicalSpace.Opens.isWeissCover_iff_iUnion_pi`. -/
def IsWeissCover (U : Opens X) {ι : Type u} (V : ι → Opens X) : Prop :=
  (∀ i, V i ≤ U) ∧ ∀ s : Finset X, (s : Set X) ⊆ U → ∃ i, (s : Set X) ⊆ V i

/-- The open set `U` as a cocone under the open sets that lie in a member of a family of open
subsets of `U`, ordered by inclusion. -/
def weissCocone (U : Opens X) {ι : Type u} (V : ι → Opens X) (hV : ∀ i, V i ≤ U) :
    Cocone (Monotone.functor (f := fun W : {W : Opens X // ∃ i, W ≤ V i} => W.1)
      fun _ _ h => h) where
  pt := U
  ι := { app := fun W => homOfLE (W.2.choose_spec.trans (hV _)) }

end TopologicalSpace.Opens

variable (X) in
/-- A **locally constant factorization algebra** on the space `X` with values in the symmetric
monoidal category `S`: a functor on the open subsets that takes the inclusions of open discs to
isomorphisms and disjoint unions to tensor products, coherently, and whose value on an open set is
the colimit of the values on the open sets that lie in a member of a given Weiss cover. -/
structure LocallyConstantFactorizationAlgebra (S : Type u₁) [Category.{w} S] [MonoidalCategory S]
    [SymmetricCategory S] where
  /-- The values on the open subsets and the maps of inclusions. -/
  toFunctor : Opens X ⥤ S
  locallyConstant {U V : Opens X} (h : U ≤ V) :
    U.IsOpenDisk → V.IsOpenDisk → IsIso (toFunctor.map (homOfLE h))
  /-- The product of two disjoint open subsets. -/
  mul (U V : Opens X) : Disjoint U V → (toFunctor.obj U ⊗ toFunctor.obj V ⟶ toFunctor.obj (U ⊔ V))
  isIso_mul (U V : Opens X) (h : Disjoint U V) : IsIso (mul U V h)
  /-- The unit. -/
  unit : 𝟙_ S ⟶ toFunctor.obj ⊥
  isIso_unit : IsIso unit
  mul_naturality {U U' V V' : Opens X} (hU : U ≤ U') (hV : V ≤ V') (h : Disjoint U' V') :
    (toFunctor.map (homOfLE hU) ⊗ₘ toFunctor.map (homOfLE hV)) ≫ mul U' V' h =
      mul U V (h.mono hU hV) ≫ toFunctor.map (homOfLE (sup_le_sup hU hV))
  mul_assoc (U V W : Opens X) (h₁ : Disjoint U V) (h₂ : Disjoint (U ⊔ V) W) (h₃ : Disjoint V W)
    (h₄ : Disjoint U (V ⊔ W)) :
    mul U V h₁ ▷ toFunctor.obj W ≫ mul _ W h₂ ≫ toFunctor.map (homOfLE (sup_assoc U V W).le) =
      (α_ _ _ _).hom ≫ toFunctor.obj U ◁ mul V W h₃ ≫ mul U _ h₄
  mul_comm (U V : Opens X) (h : Disjoint U V) :
    (β_ _ _).hom ≫ mul V U h.symm = mul U V h ≫ toFunctor.map (homOfLE (sup_comm U V).le)
  unit_mul (U : Opens X) :
    unit ▷ toFunctor.obj U ≫ mul ⊥ U disjoint_bot_left =
      (λ_ _).hom ≫ toFunctor.map (homOfLE le_sup_right)
  glue (U : Opens X) {ι : Type u} (V : ι → Opens X) (hV : U.IsWeissCover V) :
    Nonempty (IsColimit (toFunctor.mapCocone (U.weissCocone V hV.1)))

end FactorizationAlgebra
