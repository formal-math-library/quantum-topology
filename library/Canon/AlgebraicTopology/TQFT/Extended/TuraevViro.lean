/-
Fully extended framed 3-dimensional field theories with values in fusion categories.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.MonoidalFun
import Canon.TensorCat.TC.Presentation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect

/-!
# Turaev–Viro theories

A Turaev–Viro theory is a symmetric monoidal functor from the 3-category of 3-framed bordisms
of dimensions `0` to `3` to the symmetric monoidal 3-category of fusion categories, finite
semisimple bimodule categories, bimodule functors and bimodule transformations.  By the
cobordism hypothesis it is determined up to equivalence by its value at the positively framed
point, and every fusion category occurs as that value.

The bordisms are the `Γ`-object `HigherBord.PBordFrGamma 3 3`, and a symmetric monoidal functor
is a homotopy coherent map of `Γ`-objects.  The 3-category of fusion categories is the
sub-3-category of the 3-category of finite tensor categories with all 2-morphisms and
3-morphisms between its 1-morphisms, so a functor to it is a functor to the ambient 3-category,
given by a presentation `TensorCat.TCPresentation`, whose values at objects and at 1-morphisms
lie in it.

## Main definitions

* `Bordism.TuraevViroTheory P Φ`: the Turaev–Viro theories of a fusion category `Φ`, with
  values in a presented 3-category of finite tensor categories.
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

noncomputable section

namespace Bordism

universe u w

/-- A bimodule category `M` between finite tensor categories `C` and `D` is a 1-morphism of
the 3-category of fusion categories: `C` and `D` are finite semisimple rigid tensor
categories, their units not necessarily simple, and the category underlying `M` is
semisimple.  It is finite, like every bimodule category considered here. -/
def TuraevViroTheory.IsFusionCell {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) : Prop :=
  IsMultifusion k C.carrier ∧ IsMultifusion k D.carrier ∧ IsSemisimple M.carrier

/-- A homotopy coherent map `Z` of `Γ`-objects from `F` to `A` sends the object `p` to `x`, up
to equivalence, its value at every object is equivalent to a member of the set `S` of objects,
and its value at every 1-morphism is equivalent, among all 1-morphisms, to a member of the set
`T` of 1-morphisms.  With `S` and `T` the cells of a sub-category that keeps all higher
morphisms, the last two conditions say that `Z` is a functor to that sub-category. -/
def TuraevViroTheory.IsTheoryOf {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : (symmMonoidalFun F A).Obj) (p : (F.obj (1 : ℕ)).Obj) (x : (A.obj (1 : ℕ)).Obj)
    (S : Set (A.obj (1 : ℕ)).Obj) (T : Set ((arrowsFunctor n).obj (A.obj (1 : ℕ))).Obj) : Prop :=
  IsEquivalentObj (A.obj (1 : ℕ)) ((symmMonoidalFun.evalObj A p).app (op ⦋0⦌) Z) x ∧
    (∀ c : (F.obj (1 : ℕ)).Obj, ∃ s ∈ S,
      IsEquivalentObj (A.obj (1 : ℕ)) ((symmMonoidalFun.evalObj A c).app (op ⦋0⦌) Z) s) ∧
    ∀ c : ((arrowsFunctor n).obj (F.obj (1 : ℕ))).Obj, ∃ t ∈ T,
      IsEquivalentObj ((arrowsFunctor n).obj (A.obj (1 : ℕ)))
        ((symmMonoidalFun.evalAt A _ c).app (op ⦋0⦌) Z) t

/-- A Turaev–Viro theory of the fusion category `Φ` over an algebraically closed field `k` of
characteristic zero, for a presentation `P` of `A` as the symmetric monoidal 3-category of
finite tensor categories over `k`.

It is a symmetric monoidal functor from the 3-framed bordisms to `A` with three properties
(`Bordism.TuraevViroTheory.IsTheoryOf`):

* its value at the positively framed point is equivalent to the object of `Φ`;
* its value at every object, a framed 0-manifold, is equivalent to the object of some fusion
  category;
* its value at every 1-morphism, a framed bordism of dimension 1, is equivalent, among all
  1-morphisms, to that of some semisimple bimodule category between fusion categories
  (`Bordism.TuraevViroTheory.IsFusionCell`).

The last two say that it takes values in the 3-category of fusion categories, which keeps all
2-morphisms and 3-morphisms between its 1-morphisms.  As in Freed and Teleman, a fusion
category is finite, semisimple and rigid, and its unit object need not be simple, so the class
used is `TensorCat.IsMultifusion`.

See more: freed-teleman-gapped-boundary-3d p.24
See more: freed-teleman-gapped-boundary-3d p.2
See more: freed-teleman-gapped-boundary-3d p.4

Convention: fusion categories may have non-simple unit (Freed–Teleman); k algebraically closed of char 0 for the source's ℂ; Fus sits in a presented TC by its values on objects and 1-morphisms; functors are homotopy coherent maps from uncompleted Calaque–Scheimbauer bordisms, the same into a complete target. -/
structure TuraevViroTheory {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    (Φ : FinTensorCat.{0, 0, 1} k) [IsMultifusion k Φ.carrier] where
  /-- The underlying fully extended framed field theory. -/
  toFieldTheory : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj
  /-- It sends the positively framed point to `Φ` and takes values in fusion categories,
  semisimple bimodule categories and all higher morphisms between them. -/
  isTheory : TuraevViroTheory.IsTheoryOf toFieldTheory (HigherBord.PBordFrGamma.point 3)
    (P.obj Φ) {x | ∃ C : FinTensorCat.{0, 0, 1} k, IsMultifusion k C.carrier ∧ x = P.obj C}
    {x | ∃ (C D : FinTensorCat.{0, 0, 1} k) (M : FinBimodCat k C D),
      TuraevViroTheory.IsFusionCell M ∧
        x = NUpleSimplicialSpace.objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M)}

end Bordism

end
