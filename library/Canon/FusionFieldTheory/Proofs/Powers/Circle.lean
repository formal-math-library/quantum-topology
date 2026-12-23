/-
Families over a circle as a fibred equaliser.
-/
import Canon.Lemmas.FusionFieldTheory.Powers.FibredEqualizer
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerEval
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Families over a circle

The circle is the interval with its two ends identified. So families over the circle in a diagram
of Kan complexes are the families over the interval with equal values at the two ends, and these
two values together are a Kan fibration: a fibred equaliser.

## Main definitions and results

* `FusionFieldTheory.circle`, `circleProj`: the circle and the map of the interval onto it.
* `FusionFieldTheory.circleRestrict X`: families over the circle as families over the interval.
* `FusionFieldTheory.isFibredEqualizer_circleRestrict`: they form a fibred equaliser.
* `FusionFieldTheory.circleRestrict_evalPower`: evaluation at the base point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionOne (evalPower)

noncomputable section

namespace FusionFieldTheory

/-- The circle: the interval with its two ends identified. -/
def circle : SSet.{0} :=
  pushout (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))

/-- The interval maps onto the circle. -/
def circleProj : (Δ[1] : SSet.{0}) ⟶ circle :=
  pushout.inl _ _

/-- The base point of the circle. -/
def circleBase : circle _⦋0⦌ :=
  circleProj.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The ends of the interval lie over the base point. -/
theorem circleProj_app_vertex (i : Fin 2) :
    circleProj.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = circleBase := by
  have e : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫ circleProj =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pushout.inr _ _ := pushout.condition
  have mem : ∀ j : Fin 2, SSet.stdSimplex.obj₀Equiv.symm j ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun j ↦ by
    intro hs
    obtain ⟨a, ha⟩ := hs (1 - j)
    change j = _ at ha
    fin_cases j <;> simp at ha
  have h : ∀ j : Fin 2, circleProj.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) =
      (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) := fun j ↦
    (congrArg (fun k ↦ k.app (op ⦋0⦌) ⟨_, mem j⟩) e).trans
      (congrArg (fun z ↦ (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle).app (op ⦋0⦌) z)
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  exact (h i).trans (h 0).symm

/-- The point of the circle is the image of an end. -/
theorem inr_eq_vertex_circleProj :
    (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ circleProj := by
  rw [SSet.const_comp]
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
  have e : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫ circleProj =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pushout.inr _ _ := pushout.condition
  have mem : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    intro hs
    obtain ⟨a, ha⟩ := hs 1
    change (0 : Fin 2) = 1 at ha
    exact absurd ha (by decide)
  refine Eq.trans ?_ (congrArg (fun k ↦ k.app (op ⦋0⦌) ⟨_, mem⟩) e).symm
  exact congrArg (fun z ↦ (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle).app (op ⦋0⦌) z)
    (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- A restricted family, uncurried. -/
theorem uncurry_comp_pre {A B T Y : SSet.{0}} (f : B ⟶ A) (a : T ⟶ (ihom A).obj Y) :
    uncurry (a ≫ (pre f).app Y) = f ▷ T ≫ uncurry a := by
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]

variable {J : Type} [SmallCategory J] (X : J ⥤ SSet.{0})

/-- Families over the circle as families over the interval. -/
def circleRestrict : X ⋙ ihom circle ⟶ X ⋙ ihom (Δ[1] : SSet.{0}) :=
  Functor.whiskerLeft X (MonoidalClosed.pre circleProj)

/-- At both ends of the interval a family over the circle has its value at the base point. -/
theorem circleRestrict_evalPower (i : Fin 2) :
    circleRestrict X ≫ evalPower X (SSet.stdSimplex.obj₀Equiv.symm i) =
      evalPower X circleBase := by
  refine NatTrans.ext (funext fun j ↦ ?_)
  change (pre circleProj).app (X.obj j) ≫ Canon.evalVertex _ _ = Canon.evalVertex _ _
  rw [Canon.comp_evalVertex, uncurry_pre, Canon.evalVertex, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp,
      circleProj_app_vertex]
  · simp

/-- **Families over the circle form a fibred equaliser.** -/
theorem isFibredEqualizer_circleRestrict (j : J) (hX : SSet.KanComplex (X.obj j)) :
    IsFibredEqualizer ((circleRestrict X).app j)
      ((evalPower X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app j)
      ((evalPower X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app j) where
  kan := hX
  w := (NatTrans.congr_app (circleRestrict_evalPower X 0) j).trans
    (NatTrans.congr_app (circleRestrict_evalPower X 1) j).symm
  mono := by
    refine ⟨fun {T} a b e ↦ uncurry_injective ?_⟩
    have e' : circleProj ▷ T ≫ uncurry a = circleProj ▷ T ≫ uncurry b := by
      have := congrArg uncurry e
      exact (uncurry_comp_pre circleProj a).symm.trans
        (this.trans (uncurry_comp_pre circleProj b))
    have hp := (IsPushout.of_hasPushout (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))).map (tensorRight T)
    refine hp.hom_ext e' ?_
    change (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle) ▷ T ≫ _ = _ ▷ T ≫ _
    rw [inr_eq_vertex_circleProj]
    refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm
  exists_lift {T} f hf := by
    have hp := (IsPushout.of_hasPushout (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))).map (tensorRight T)
    change f ≫ pathSpace.ev (X.obj j) 0 = f ≫ pathSpace.ev (X.obj j) 1 at hf
    have hw : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ▷ T ≫ uncurry f =
        SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}) ▷ T ≫
          (snd _ _ ≫ f ≫ pathSpace.ev (X.obj j) 0) := by
      rw [boundary_ι_whiskerRight_comp, ← pathSpace.comp_ev, ← pathSpace.comp_ev, ← hf,
        whiskerRight_snd_assoc]
      ext n s
      change (if _ then _ else _) = _
      rw [ite_self]
      rfl
    refine ⟨curry (hp.desc (uncurry f) (snd _ _ ≫ f ≫ pathSpace.ev (X.obj j) 0) hw),
      uncurry_injective ?_⟩
    change uncurry (_ ≫ (pre circleProj).app (X.obj j)) = _
    refine (uncurry_comp_pre circleProj _).trans ?_
    exact (congrArg (_ ≫ ·) (uncurry_curry _)).trans (hp.inl_desc _ _ hw)
  fibration := have := hX; fibration_lift_pathSpace_ev (X.obj j)

end FusionFieldTheory
