/-
Strict models of symmetric monoidal functors.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Strict models

A symmetric monoidal functor between symmetric monoidal higher categories is a homotopy coherent map
of diagrams. After an equivalence of targets it is a strict one, which respects all faces on the
nose. Then cells with prescribed faces can be spoken of without paths.

## Main definition

* `AdditionalLemmas.CircleCore.IsStrictModel T j f`: the strict functor `f` is a model of `T`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {A D R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {T : (symmMonoidalFun A D).Obj}
  {j : D ⟶ R} {f : A ⟶ R}

variable (T j f) in
/-- The map `f`, together with the equivalence `j` from the target of `T`, is a strict model of the
symmetric monoidal functor `T`: its target is injectively fibrant with a point as value at `⟨0⟩`,
and `f` lies in the path component of `T` followed by `j`. -/
abbrev IsStrictModel : Prop :=
  Published3.IsInjectivelyFibrant (Functor.uncurry.obj R) ∧
    (∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) ∧
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        SSet.π₀.mk ((symmMonoidalFun.postcomp A j).app (op ⦋0⦌) T) =
          SSet.π₀.mk (symmMonoidalFun.ofNatTrans f)

namespace IsStrictModel

/-- The target is injectively fibrant. -/
theorem fibrant (h : IsStrictModel T j f) :
    Published3.IsInjectivelyFibrant (Functor.uncurry.obj R) :=
  h.1

/-- The value of the target at `⟨0⟩` is a point. -/
theorem point (h : IsStrictModel T j f) (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)) :=
  h.2.1 K L

/-- The target is equivalent to that of `T`. -/
theorem weakEquivalence (h : IsStrictModel T j f) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((j.app m).app K) :=
  h.2.2.1 m K

/-- The map is `T` up to homotopy. -/
theorem component (h : IsStrictModel T j f) :
    SSet.π₀.mk ((symmMonoidalFun.postcomp A j).app (op ⦋0⦌) T) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) :=
  h.2.2.2

end IsStrictModel

end AdditionalLemmas.CircleCore
