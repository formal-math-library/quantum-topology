import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointStrands

/-!
# Transformations of curves after pushes of tags

A push along a map of finite pointed sets carries the transformation of a curve over an arrow and
the isomorphism of a deletion to those of the pushed curves.

## Main results

* `HigherCat.Bridge.arrow_map_pushFun_curveArrow`
* `HigherCat.Bridge.arrow_map_pushFun_deletesNatHom`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.Planar.Curve

/-- Deleting nothing. -/
def Deletes.id {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A) : Deletes C C where
  keep t := t
  strictMono := strictMono_id
  visit_eq _ := rfl
  killed s h := absurd rfl (h s)

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred (hoFunctor)
open Canon.Planar (Curve)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {q q' : SegalGamma} {a : ℕ} (ha : a ≤ 1)

/-- A push is the functor of the row map with an identity of chains. -/
theorem pushFun_eq_cellsRowFun (f : q ⟶ q') :
    pushFun S hn hgood hj₀ hj f a = cellsRowFun S hn hgood hj₀ hj f (𝟙 ⦋a⦌) :=
  GammaFibred.hoFunctor_map_toFunctor (cellsSegal S hn hgood hj₀ hj) f (𝟙 _)

/-- Restriction of points along an identity is the identity. -/
theorem pointsResFun_id :
    pointsResFun S hn hgood hj₀ hj (𝟙 ⦋a⦌) = 𝟭 _ := by
  refine (congrArg HoPoint.map ?_).trans HoPoint.map_id
  rw [pointsRes, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

variable {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
  {C' D' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋0⦌}
  {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌}
  {E' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋1⦌}

/-- A push carries the transformation of a curve to that of the pushed curve. -/
theorem arrow_map_pushFun_curveArrow {hE : E.IsValid} {hC : C.IsValid} {hD : D.IsValid}
    (hE' : E'.IsValid) (hC' : C'.IsValid) (hD' : D'.IsValid) (f : q ⟶ q')
    (R : Curve.Restricts E' E (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    {R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)}
    (R₀' : Curve.Restricts C' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁' : Curve.Restricts D' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) (x) :
    HoPoint.arrow ((pushFun S hn hgood hj₀ hj f a).map
        ((curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj hE' hC' hD' ha R₀' R₁').app x) := by
  have e := arrow_map_curveArrow S hn hgood hj₀ hj hE hC hD ha hC' hD' hE' f (𝟙 ⦋a⦌) ha R R₀ R₁
    R₀' R₁' x
  rw [pointsResFun_id, Functor.id_obj] at e
  rw [pushFun_eq_cellsRowFun]
  exact e

/-- A push carries the isomorphism of a deletion to that of the pushed deletion. -/
theorem arrow_map_pushFun_deletesNatHom {hC : C.IsValid} {hD : D.IsValid} (hC' : C'.IsValid)
    (hD' : D'.IsValid) (f : q ⟶ q') {P : Curve.Deletes D C} (P' : Curve.Deletes D' C')
    (RC : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (RD : Curve.Restricts D' D (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) (x) :
    HoPoint.arrow ((pushFun S hn hgood hj₀ hj f a).map
        ((deletesNatHom S hn hgood hj₀ hj hC hD ha P).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj hC' hD' ha P').app x) := by
  have e := arrow_map_deletesNatHom S hn hgood hj₀ hj hC hD ha hC' hD' f (𝟙 ⦋a⦌) ha P P' RC RD
    hkeep x
  rw [pointsResFun_id, Functor.id_obj] at e
  rw [pushFun_eq_cellsRowFun]
  exact e

end HigherCat.Bridge
