/-
The first part of the cobordism hypothesis in dimension zero.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.DualizableCore
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.CobordismProgram.Invertible.Postcomp
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.MonoidalFunEval

/-!
# The framed point in dimension zero has no dual

The framed bordisms of dimension zero are the finite sets of points under disjoint union.  Counting
points is a symmetric monoidal functor to the natural numbers under addition, with the value `1` at
the point.  In dimension zero fully dualizable objects are invertible, and `1` is not, so the values
of field theories at the point need not be fully dualizable: the part of the cobordism hypothesis
about targets without duals begins in dimension one.

## Main results

* `Checks.ZeroDimensionalTheories.isInvertibleObj_of_isFullyDualizable`: symmetric monoidal
  `∞`-groupoids.
* `Checks.ZeroDimensionalTheories.not_isFullyDualizable_point`: the framed point.
* `Checks.ZeroDimensionalTheories.not_exists_comp_ι_eq_evalPoint`: the natural numbers as target.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

universe u

namespace Checks.ZeroDimensionalTheories

/-- In a symmetric monoidal `∞`-groupoid the fully dualizable objects are invertible. -/
theorem isInvertibleObj_of_isFullyDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) : IsInvertibleObj A x := by
  obtain ⟨D, F, d, -, hD, he⟩ := h
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := CobordismProgram.isInvertibleObj_app F
    (isInvertibleObj_of_hasDuals D hD d)
  exact ⟨y, p, e, Eq.trans h₀ he, h₁, h₂⟩

/-- A fully dualizable object of a commutative monoid, with only identity morphisms, has an
inverse. -/
theorem isAddUnit_of_isFullyDualizable {M : Type u} [AddCommMonoid M]
    {x : (((gammaConst 0).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj}
    (h : IsFullyDualizable ((gammaConst 0).obj (AddCommMonCat.of M)) x) :
    IsAddUnit (gammaConst.toElement x) := by
  obtain ⟨y, p, e, h₀, -, h₂⟩ := isInvertibleObj_of_isFullyDualizable h
  have key : ∀ {a b : (((gammaConst 0).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj},
      IsEquivalentObj (((gammaConst 0).obj (AddCommMonCat.of M)).obj (1 : ℕ)) a b →
        gammaConst.toElement a = gammaConst.toElement b := fun {a b} h =>
    congrFun (congrArg (π₀DiscreteEquiv (Fin 1 → M)) h) 0
  have e₀ : gammaConst.toElement x = (p : Fin 2 → M) 0 :=
    (key h₀).symm.trans (congrFun (gammaConst_map_segalMorphism 2 0 p _ _) 0)
  have e₂ : (p : Fin 2 → M) 0 + (p : Fin 2 → M) 1 = 0 :=
    (congrFun (gammaConst_map_fold p _ _) 0).symm.trans
      ((key h₂).trans (congrFun (gammaConst_map_fromZero e _ _) 0))
  exact e₀ ▸ IsAddUnit.of_add_eq_zero _ e₂

/-- Symmetric monoidal functors carry fully dualizable objects to fully dualizable objects. -/
theorem isFullyDualizable_objMap {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (G : A ⟶ B) {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) :
    IsFullyDualizable B (objMap (G.app (1 : ℕ)) x) := by
  obtain ⟨D, F, d, hD, hD', he⟩ := h
  exact ⟨D, F ≫ G, d, hD, hD', isEquivalentObj_objMap (G.app (1 : ℕ)) he⟩

/-- Counting points, a symmetric monoidal functor to the natural numbers under addition. -/
noncomputable def count : PBordFrGamma 0 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of ℕ) :=
  PBordStrGamma.countTrans _ _ 1

/-- The number of points of the framed point is not a fully dualizable object. -/
theorem not_isFullyDualizable_count : ¬ IsFullyDualizable ((gammaConst 0).obj (AddCommMonCat.of ℕ))
    (objMap (count.app (1 : ℕ)) (PBordFrGamma.point 0)) := fun h => by
  have h' : IsAddUnit (1 : ℕ) :=
    PBordStrGamma.countTrans_framed_point (1 : ℕ) ▸ isAddUnit_of_isFullyDualizable h
  exact one_ne_zero (isAddUnit_iff_eq_zero.1 h')

/-- **The framed point has no dual in dimension zero.** -/
theorem not_isFullyDualizable_point :
    ¬ IsFullyDualizable (PBordFrGamma 0 0) (PBordFrGamma.point 0) := fun h =>
  not_isFullyDualizable_count (isFullyDualizable_objMap count h)

/-- **The first part of the cobordism hypothesis fails in dimension zero.**  For the natural numbers
under addition as target, the values of field theories at the point are not all fully
dualizable. -/
theorem not_exists_comp_ι_eq_evalPoint :
    ¬ ∃ φ : (symmMonoidalFun (PBordFrGamma 0 0) ((gammaConst 0).obj (AddCommMonCat.of ℕ))).core ⟶
        (fullyDualizableCore _ (isSymmetricMonoidalComplete_gammaConst 0 ℕ) : SSet.{0}),
      φ ≫ (fullyDualizableCore _ (isSymmetricMonoidalComplete_gammaConst 0 ℕ)).ι =
        PBordFrGamma.evalPoint 0 ((gammaConst 0).obj (AddCommMonCat.of ℕ)) := by
  rintro ⟨φ, hφ⟩
  let z := φ.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans count)
  have h := z.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  have e : z.1 = objMap (count.app (1 : ℕ)) (PBordFrGamma.point 0) :=
    (congrArg (fun f => f.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans count)) hφ).trans
      (symmMonoidalFun.evalObj_app_ofNatTrans count (PBordFrGamma.point 0))
  exact not_isFullyDualizable_count (e ▸ h)

end Checks.ZeroDimensionalTheories
