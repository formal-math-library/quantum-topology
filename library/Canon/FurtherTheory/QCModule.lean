import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.AssociativeFunctor
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.ReversedMonoidal
import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCPullbackMonoidal
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.InfinityCat.ForgetConservative
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Sheaves on a stack as a module category over sheaves on another one

A map `f : X ⟶ Y` of prestacks makes the quasi-coherent sheaves on `X` a module category over
those on `Y`: pullback along `f` is a monoidal functor, through which sheaves on `Y` are tensored
with sheaves on `X`, from the left or from the right.

## Main definitions

* `FurtherTheory.qcModule f`: sheaves on `X` as a left module category over sheaves on `Y`.
* `FurtherTheory.qcRightModule f`: the same with the action from the right.
* `FurtherTheory.IsModulePullback v w S`: `S` is pullback of sheaves along `v`, as a functor of
  module categories over pullback along `w`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory

/-- For a monoidal functor `F : A ⟶ B`, the infinity-category `B` as left tensored over `A` by
`(a, b) ↦ F a ⊗ b`.  An object over `[n]` is a family `(a₁, …, aₙ)` of `A` with a coCartesian edge
from a family `(F a₁, …, F aₙ, b)` to `(F a₁, …, F aₙ)`. -/
def moduleAlong {A B : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (q : B ⟶ NDelta.{u} 1)
    (F : {F : A ⟶ B // IsDeltaMonoidal 1 p ∧ IsDeltaMonoidal 1 q ∧ IsMonoidalFunctor p q F}) :
    Over A :=
  Over.mk (pullback.fst F.1 (selfTensored.toOperad q))

variable {k : Type u} [CommRing k] {X Y U U' V V' : Prestack k}

/-- Pullback of sheaves along a map of prestacks is a monoidal functor of monoidal
infinity-categories. -/
theorem isMonoidalFunctor_associativeFunctor_qcPullback (f : X ⟶ Y) :
    IsDeltaMonoidal 1 (associativeMonoidal (qcProj Y)) ∧
      IsDeltaMonoidal 1 (associativeMonoidal (qcProj X)) ∧
        IsMonoidalFunctor (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
          (associativeFunctor (qcPullback f) (qcPullback_proj f)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq Y
  have := isSymmetricMonoidal_qcProj hq X
  exact ⟨isDeltaMonoidal_associativeMonoidal _, isDeltaMonoidal_associativeMonoidal _,
    QCPullback.isMonoidalFunctor_lift f _⟩

/-- For a map `f : X ⟶ Y`, the quasi-coherent sheaves on `X` as a module category over those on
`Y`: a sheaf `V` on `Y` acts from the left by `F ↦ f^* V ⊗ F`.

See more: ben-zvi-francis-nadler-integral-transforms p.13
Convention: a module category is given by its map to the monoidal infinity-category of sheaves on Y over `N(Δᵒᵖ)`; X and Y may be any prestacks. -/
def qcModule (f : X ⟶ Y) : Over (associativeMonoidalTotal (qcProj Y)) :=
  moduleAlong (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
    ⟨associativeFunctor (qcPullback f) (qcPullback_proj f),
      isMonoidalFunctor_associativeFunctor_qcPullback f⟩

/-- For a map `f : X ⟶ Y`, the quasi-coherent sheaves on `X` as a right module category over those
on `Y`, the first factor of a tensor product over them: a sheaf `V` on `Y` acts from the right by
`F ↦ F ⊗ f^* V`.

See more: ben-zvi-francis-nadler-integral-transforms p.13
Convention: a right module category is a left one over the reverse of the monoidal infinity-category of sheaves on Y; X and Y may be any prestacks. -/
def qcRightModule (f : X ⟶ Y) : Over (associativeMonoidalTotal (qcProj Y)) :=
  moduleAlong (reversedMonoidal (associativeMonoidal (qcProj Y)))
    (reversedMonoidal (associativeMonoidal (qcProj X)))
    ⟨associativeFunctor (qcPullback f) (qcPullback_proj f),
      (isMonoidalFunctor_associativeFunctor_qcPullback f).1.reversedMonoidal,
      (isMonoidalFunctor_associativeFunctor_qcPullback f).2.1.reversedMonoidal,
      ModuleReversal.isMonoidalFunctor_reversed
        (isMonoidalFunctor_associativeFunctor_qcPullback f).2.2⟩

/-- An object of the module category `qcModule g` is given by a family `V₁, …, Vₙ` of sheaves on
`V` and a coCartesian edge from a family `(g^* V₁, …, g^* Vₙ, F)` of sheaves on `U` to
`(g^* V₁, …, g^* Vₙ)`.  This is that edge. -/
def markedEdge (g : U ⟶ V) : (qcModule g).left ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (associativeMonoidalTotal (qcProj U)) :=
  pullback.snd _ _ ≫ Subcomplex.ι _

/-- For maps `v : U' ⟶ U` and `w : V' ⟶ V`, a functor `S` from sheaves on `U`, as a module category
over those on `V`, to sheaves on `U'`, as one over those on `V'`, is *pullback* if it is pullback
along `w` on the acting sheaves and pullback along `v` on the sheaves acted on.  For `w` the
identity it is the linear functor `v^*`, and for `v` the identity it is the restriction of the
action along `w^*`.

See more: standard textbooks
Convention: the equalities are ones of maps; such a functor exists when the square of `v` and `w` commutes, and it is unique. -/
def IsModulePullback {g : U ⟶ V} {g' : U' ⟶ V'} (v : U' ⟶ U) (w : V' ⟶ V)
    (S : (qcModule g).left ⟶ (qcModule g').left) : Prop :=
  S ≫ (qcModule g').hom =
      (qcModule g).hom ≫ associativeFunctor (qcPullback w) (qcPullback_proj w) ∧
    S ≫ markedEdge g' = markedEdge g ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (associativeFunctor (qcPullback v) (qcPullback_proj v))

end FurtherTheory
