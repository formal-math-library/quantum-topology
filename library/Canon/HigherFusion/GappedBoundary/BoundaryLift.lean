/-
Boundary values in the fully dualizable part and regular boundary values.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.LoopValues

/-!
# The value of a boundary theory at the point, against `Fus`

## Main definitions

* `HigherFusion.FusEmbedding.IsPartBoundaryValue E Zb f`: a 1-morphism of the fully dualizable part
  is the value of a boundary theory at the point.
* `HigherFusion.FusEmbedding.IsRegularBoundaryValue E Zb Φ`: that value is the fusion category `Φ`
  as a module category over itself.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismProgram
  TensorCat

noncomputable section

namespace HigherFusion

/-- The 1-morphism `f` of `D` is, along `ι`, the value of the boundary theory `Zb` at the point:
its image is. -/
def IsBoundaryValueAlong {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) {a b : (D.obj (1 : ℕ)).Obj}
    (f : ((D.obj (1 : ℕ)).homSpace a b).Obj) : Prop :=
  IsBoundaryValue Zb (objMap (homSpaceMap (ι.app (1 : ℕ)) a b) f)

/-- The value of the boundary theory `Zb` at the point is, for a notion of the value of a bimodule
category, that of a regular module of `Φ`. -/
def IsRegularValue {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (ArrowValue : ∀ {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}, FinBimodCat ℂ Φ Ψ →
      ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj → Prop)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) (Φ : FinTensorCat.{0, 0, 1} ℂ) : Prop :=
  ∃ (x y : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj)
    (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ),
    IsBoundaryValue Zb f ∧ IsRegularModule M ∧
      ArrowValue M (objMap (TCPresentation.homSpaceArrow _ x y) f)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The 1-morphism `f` of the fully dualizable part is the value `β(+)` of the boundary theory `Zb`
at the point: its image in `C` is.

Convention: up to equivalence of 1-morphisms, both ends moving by equivalences, as `IsBoundaryValue`.

See more: freed-teleman-gapped-boundary-3d p.7 -/
def IsPartBoundaryValue (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    {a b : (E.part.obj (1 : ℕ)).Obj} (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) : Prop :=
  IsBoundaryValueAlong E.partι Zb f

/-- The value at the point of the boundary theory `Zb` is the finite tensor category `Φ`, a fusion
category in the source, as a module category over itself, seen in `C` as a 1-morphism from the unit
to `Φ`.

Convention: a 1-morphism `A ⟶ B` is an `A`–`B` bimodule, reverse to the source's `(B, A)`, so the regular left module `1 ⟶ Φ` is `Φ` as `Vect`–`Φ` bimodule; equality is up to equivalence of 1-morphisms, ends moving by equivalences; Φ is finite tensor, meant fusion, failing unless Morita equivalent to one.

See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsRegularBoundaryValue (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) : Prop :=
  IsRegularValue (fun {_ _} M p => E.IsArrowValue M p) Zb Φ

end FusEmbedding

end HigherFusion
