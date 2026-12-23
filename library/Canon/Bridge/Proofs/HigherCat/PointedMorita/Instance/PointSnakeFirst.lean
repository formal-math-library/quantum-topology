import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SnakePoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveDeletes
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurvePushes
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveTriangle
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointPairing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeGround

/-!
# The first snake of a point

The two faces of the planar snake, as arrows over the two merges of three entries, make the first
snake of the cap and the cup of a point invertible up to an isomorphism in its middle.

## Main results

* `HigherCat.Bridge.exists_isIso_middle_pointPairing`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma}

/-- Without a strand which does not go to the base point, the straight curve is empty. -/
def Deletes.straightNone {φ : p ⟶ p'} (h : ∀ c, φ.toFun c = none) :
    Deletes (Curve.empty p p' ⦋0⦌) (straight φ) where
  keep t := t.elim0
  strictMono t := t.elim0
  visit_eq t := t.elim0
  killed _ _ := h

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred PointedMorita
open Canon.Planar (Curve)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ} (ha : a ≤ 1)

/-- The tags of the three strands after merging the last two. -/
theorem strandTag_merge (i : Fin (1 + 2)) :
    strandTag (1 + 2) i ≫ toCanonGamma.map (SegalGamma.merge 1 2) =
      strandTag 2 (![0, 1, 1] i) := by
  fin_cases i <;> exact Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)

/-- The tags of the three strands after merging the first two. -/
theorem strandTag_merge' (i : Fin (1 + 2)) :
    strandTag (1 + 2) i ≫ toCanonGamma.map (SegalGamma.merge 2 1) =
      strandTag 2 (![0, 0, 1] i) := by
  fin_cases i <;> exact Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)

/-- The tags of the last two of three strands. -/
theorem strandTag_collapseRight (i : Fin (1 + 2)) :
    strandTag (1 + 2) i ≫ toCanonGamma.map (SegalGamma.collapseRight 1 2) =
      ![noTagTwo, strandTag 2 0, strandTag 2 1] i := by
  fin_cases i <;> exact Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)

/-- The tags of the first two of three strands. -/
theorem strandTag_collapseLeft (i : Fin (1 + 2)) :
    strandTag (1 + 2) i ≫ toCanonGamma.map (SegalGamma.collapseLeft 2 1) =
      ![strandTag 2 0, strandTag 2 1, noTagTwo] i := by
  fin_cases i <;> exact Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)

/-- A push carries the value of the functor of a curve to that of the pushed curve. -/
theorem pushFun_obj_curveFun {q q' : SegalGamma}
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
    {C' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋0⦌} (hC : C.IsValid)
    (hC' : C'.IsValid) (f : q ⟶ q') (R : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (x : GroundPoints S hn hgood hj₀ hj a) :
    (pushFun S hn hgood hj₀ hj f a).obj ((curveFun S hn hgood hj₀ hj hC ha).obj x) =
      (curveFun S hn hgood hj₀ hj hC' ha).obj x :=
  Functor.congr_obj (curveFun_comp_pushFun S hn hgood hj₀ hj ha hC hC' f R) x

/-- A straight strand beside a cup whose tag goes to the base point gives an isomorphism. -/
theorem isIso_curveArrow_straightCup_none :
    IsIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_straightCup oneTag noTag) (Curve.isValid_straight _)
      (Curve.isValid_triple _ _ _) ha (Curve.Restricts.straightCupSource _ _)
      (Curve.Restricts.straightCupTarget _ _)) := by
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have := isIso_curveArrow_straightArrow S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma)) oneTag
    (rC := Curve.Restricts.straightArrowSource _) (rG := Curve.Restricts.straightArrowTarget _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straight oneTag) (Curve.isValid_straight oneTag) ha (Curve.Deletes.id _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_triple oneTag noTag noTag) (Curve.isValid_straight oneTag) ha
    (Curve.Deletes.tripleFirst hk hk)
  exact IsIso.of_isIso_fac_right (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha
    (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straightCup oneTag noTag) (Curve.isValid_straightArrow oneTag)
    (Curve.isValid_straight _) (Curve.isValid_straight _) (Curve.isValid_triple _ _ _)
    (Curve.isValid_straight _) (Curve.Deletes.straightCupLeft hk) (Curve.Deletes.id _)
    (Curve.Deletes.tripleFirst hk hk) (Curve.Restricts.straightCupSource _ _)
    (Curve.Restricts.straightCupTarget _ _) (Curve.Restricts.straightArrowSource _)
    (Curve.Restricts.straightArrowTarget _) (fun t => by fin_cases t; rfl)
    (fun t => by fin_cases t; rfl))

/-- A cap beside a straight strand, the tag of the cap going to the base point, gives an
isomorphism. -/
theorem isIso_curveArrow_capStraight_none :
    IsIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_capStraight noTag oneTag) (Curve.isValid_triple _ _ _)
      (Curve.isValid_straight _) ha (Curve.Restricts.capStraightSource _ _)
      (Curve.Restricts.capStraightTarget _ _)) := by
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have := isIso_curveArrow_straightArrow S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma)) oneTag
    (rC := Curve.Restricts.straightArrowSource _) (rG := Curve.Restricts.straightArrowTarget _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straight oneTag) (Curve.isValid_straight oneTag) ha (Curve.Deletes.id _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_triple noTag noTag oneTag) (Curve.isValid_straight oneTag) ha
    (Curve.Deletes.tripleLast hk hk)
  exact IsIso.of_isIso_fac_right (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha
    (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_capStraight noTag oneTag) (Curve.isValid_straightArrow oneTag)
    (Curve.isValid_triple _ _ _) (Curve.isValid_straight _) (Curve.isValid_straight _)
    (Curve.isValid_straight _) (Curve.Deletes.capStraightRight hk)
    (Curve.Deletes.tripleLast hk hk) (Curve.Deletes.id _)
    (Curve.Restricts.capStraightSource _ _)
    (Curve.Restricts.capStraightTarget _ _) (Curve.Restricts.straightArrowSource _)
    (Curve.Restricts.straightArrowTarget _) (fun t => by fin_cases t; rfl)
    (fun t => by fin_cases t; rfl))

variable (x : GroundPoints S hn hgood hj₀ hj a)

/-- The cup as an arrow. -/
theorem arrow_cupEdge :
    HoPoint.arrow ((cupEdge S hn hgood hj₀ hj ha).app x) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_cup oneTag) (Curve.isValid_empty _) (Curve.isValid_pair false _ _) ha
        (Curve.Restricts.cupSource _) (Curve.Restricts.cupTarget _)).app x) :=
  HoPoint.arrow_app_of_eq (h := emptyFun_comp_fold S hn hgood hj₀ hj ha)
    (h' := (pairFun_comp_fold S hn hgood hj₀ hj ha false).symm)
    (cupEdge S hn hgood hj₀ hj ha) _ rfl x

/-- The cap as an arrow. -/
theorem arrow_capEdge :
    HoPoint.arrow ((capEdge S hn hgood hj₀ hj ha).app x) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_cap oneTag) (Curve.isValid_pair true _ _) (Curve.isValid_empty _) ha
        (Curve.Restricts.capSource _) (Curve.Restricts.capTarget _)).app x) :=
  HoPoint.arrow_app_of_eq (h := pairFun_comp_fold S hn hgood hj₀ hj ha true)
    (h' := (emptyFun_comp_fold S hn hgood hj₀ hj ha).symm)
    (capEdge S hn hgood hj₀ hj ha) _ rfl x

/-- A push of the face of a straight strand beside a cup. -/
theorem arrow_map_straightCup {q : SegalGamma}
    {χ χ' : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj q} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) q)
    (h : strandTag 2 0 ≫ toCanonGamma.map f = χ) (h' : strandTag 2 1 ≫ toCanonGamma.map f = χ') :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) f (op ⦋a⦌)).map
        ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_straightCup (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_straight _)
          (Curve.isValid_triple _ _ _) ha (Curve.Restricts.straightCupSource _ _)
          (Curve.Restricts.straightCupTarget _ _)).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := q) (Curve.isValid_straightCup χ χ')
        (Curve.isValid_straight _) (Curve.isValid_triple _ _ _) ha
        (Curve.Restricts.straightCupSource _ _) (Curve.Restricts.straightCupTarget _ _)).app x) :=
  arrow_map_pushFun_curveArrow S hn hgood hj₀ hj ha _ _ _ f (Curve.Restricts.straightCupTags h h') _ _ x

/-- A push of the face of a cap beside a straight strand. -/
theorem arrow_map_capStraight {q : SegalGamma}
    {χ χ' : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj q} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) q)
    (h : strandTag 2 0 ≫ toCanonGamma.map f = χ) (h' : strandTag 2 1 ≫ toCanonGamma.map f = χ') :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) f (op ⦋a⦌)).map
        ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_capStraight (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_triple _ _ _)
          (Curve.isValid_straight _) ha (Curve.Restricts.capStraightSource _ _)
          (Curve.Restricts.capStraightTarget _ _)).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := q) (Curve.isValid_capStraight χ χ')
        (Curve.isValid_triple _ _ _) (Curve.isValid_straight _) ha
        (Curve.Restricts.capStraightSource _ _) (Curve.Restricts.capStraightTarget _ _)).app x) :=
  arrow_map_pushFun_curveArrow S hn hgood hj₀ hj ha _ _ _ f (Curve.Restricts.capStraightTags h h') _ _ x

/-- Merging the last two of three strands. -/
theorem obj_merge_threeStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.merge 1 2) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_triple (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_triple (strandTag 2 0) (strandTag 2 1) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_triple _ _ _) (Curve.isValid_triple _ _ _) (SegalGamma.merge 1 2)
    (Curve.Restricts.tripleTags (strandTag_merge 0) (strandTag_merge 1) (strandTag_merge 2)) x

/-- Merging the first two of three strands. -/
theorem obj_merge_threeStrands' :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.merge 2 1) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_triple (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_triple (strandTag 2 0) (strandTag 2 0) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_triple _ _ _) (Curve.isValid_triple _ _ _) (SegalGamma.merge 2 1)
    (Curve.Restricts.tripleTags (strandTag_merge' 0) (strandTag_merge' 1) (strandTag_merge' 2)) x

/-- The last two of three strands. -/
theorem obj_collapseRight_threeStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.collapseRight 1 2) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_triple (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_triple noTagTwo (strandTag 2 0) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_triple _ _ _) (Curve.isValid_triple _ _ _) (SegalGamma.collapseRight 1 2)
    (Curve.Restricts.tripleTags (strandTag_collapseRight 0) (strandTag_collapseRight 1) (strandTag_collapseRight 2)) x

/-- The first two of three strands. -/
theorem obj_collapseLeft_threeStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.collapseLeft 2 1) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_triple (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_triple (strandTag 2 0) (strandTag 2 1) noTagTwo) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_triple _ _ _) (Curve.isValid_triple _ _ _) (SegalGamma.collapseLeft 2 1)
    (Curve.Restricts.tripleTags (strandTag_collapseLeft 0) (strandTag_collapseLeft 1) (strandTag_collapseLeft 2)) x

/-- The fold of the block of the cup. -/
theorem arrow_map_cupBlock :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.foldMorphism 2) (op ⦋a⦌)).map
        ((deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_triple noTagTwo (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_pair false (strandTag 2 0) (strandTag 2 1))
          ha (Curve.Deletes.tripleTail fun _ => rfl)).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_triple noTag oneTag oneTag) (Curve.isValid_pair false oneTag oneTag) ha
        (Curve.Deletes.tripleTail fun _ => rfl)).app x) :=
  arrow_map_pushFun_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _
    (Curve.Restricts.tripleTags (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (Curve.Restricts.pairTags false (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (fun t => by fin_cases t <;> rfl) x

/-- The fold of the block of the cap. -/
theorem arrow_map_capBlock :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.foldMorphism 2) (op ⦋a⦌)).map
        ((deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_triple (strandTag 2 0) (strandTag 2 1) noTagTwo) (Curve.isValid_pair true (strandTag 2 0) (strandTag 2 1))
          ha (Curve.Deletes.tripleInit fun _ => rfl)).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_triple oneTag oneTag noTag) (Curve.isValid_pair true oneTag oneTag) ha
        (Curve.Deletes.tripleInit fun _ => rfl)).app x) :=
  arrow_map_pushFun_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _
    (Curve.Restricts.tripleTags (strandTag_comp_fold 0) (strandTag_comp_fold 1)
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))
    (Curve.Restricts.pairTags true (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (fun t => by fin_cases t <;> rfl) x

/-- The short faces of the snake compose to an isomorphism at a point. -/
theorem isIso_snake_app :
    IsIso ((curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_straightCup oneTag oneTag) (Curve.isValid_straight oneTag)
        (Curve.isValid_triple oneTag oneTag oneTag) ha (Curve.Restricts.straightCupSource _ _)
        (Curve.Restricts.straightCupTarget _ _)).app x ≫
      (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_capStraight oneTag oneTag) (Curve.isValid_triple oneTag oneTag oneTag)
        (Curve.isValid_straight oneTag) ha (Curve.Restricts.capStraightSource _ _)
        (Curve.Restricts.capStraightTarget _ _)).app x) := by
  have := isIso_curveArrow_snake S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma))
    (D := Curve.triple oneTag oneTag oneTag) (Curve.isValid_triple _ _ _) oneTag
    (rC := Curve.Restricts.straightCupSource _ _) (rD := Curve.Restricts.straightCupTarget _ _)
    (rD' := Curve.Restricts.capStraightSource _ _) (rG := Curve.Restricts.capStraightTarget _ _)
  rw [← NatTrans.comp_app]
  exact NatIso.isIso_app_of_isIso _ x

/-- The straight entry of a face is invertible. -/
theorem isIso_segal_straightCup :
    IsIso ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.segalMorphism 2 0) (op ⦋a⦌)).map
      ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_straightCup (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_straight _) (Curve.isValid_triple _ _ _)
        ha (Curve.Restricts.straightCupSource _ _) (Curve.Restricts.straightCupTarget _ _)).app x)) :=
  have := isIso_curveArrow_straightCup_none S hn hgood hj₀ hj ha
  have := NatIso.isIso_app_of_isIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_straightCup oneTag noTag) (Curve.isValid_straight _) (Curve.isValid_triple _ _ _)
      ha (Curve.Restricts.straightCupSource _ _) (Curve.Restricts.straightCupTarget _ _)) x
  HoPoint.isIso_of_arrow_eq (arrow_map_straightCup S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := noTag) _
    (strandTag_segal 0 0) (strandTag_segal 1 0))

/-- The straight entry of a face is invertible. -/
theorem isIso_segal_capStraight :
    IsIso ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.segalMorphism 2 1) (op ⦋a⦌)).map
      ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_capStraight (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_triple _ _ _) (Curve.isValid_straight _)
        ha (Curve.Restricts.capStraightSource _ _) (Curve.Restricts.capStraightTarget _ _)).app x)) :=
  have := isIso_curveArrow_capStraight_none S hn hgood hj₀ hj ha
  have := NatIso.isIso_app_of_isIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_capStraight noTag oneTag) (Curve.isValid_triple _ _ _) (Curve.isValid_straight _)
      ha (Curve.Restricts.capStraightSource _ _) (Curve.Restricts.capStraightTarget _ _)) x
  HoPoint.isIso_of_arrow_eq (arrow_map_capStraight S hn hgood hj₀ hj ha x (χ := noTag) (χ' := oneTag) _
    (strandTag_segal 0 1) (strandTag_segal 1 1))

/-- **The first snake of a point is invertible up to an isomorphism in its middle.** -/
theorem exists_isIso_middle_pointPairing :
    let C := squareData (cellsEquivalences S hn hgood hj₀ hj)
    let D := pointPairing S hn hgood hj₀ hj ha x
    ∃ b, C.IsIso (n := a) b ∧ C.src b = D.Y ∧ C.tgt b = D.Y ∧
      ∀ g g', C.IsIso (C.comp (C.comp (C.tenM (C.one D.X) D.T)
        (C.tenM (C.one D.X) (C.tenM b (C.one D.X))) g) (C.tenM D.S (C.one D.X)) g') := by
  have := isIso_strandFst S hn hgood hj₀ hj ha true
  have := isIso_strandSnd S hn hgood hj₀ hj ha true
  have := isIso_strandFst S hn hgood hj₀ hj ha false
  have := isIso_strandSnd S hn hgood hj₀ hj ha false
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have hk₂ : ∀ c, noTagTwo.toFun c = none := fun _ => rfl
  let τ := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straightCup noTag oneTag) (Curve.isValid_straight noTag)
    (Curve.isValid_triple noTag oneTag oneTag) ha (Curve.Restricts.straightCupSource _ _)
    (Curve.Restricts.straightCupTarget _ _)
  let G := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_triple noTag oneTag oneTag) (Curve.isValid_pair false oneTag oneTag) ha
    (Curve.Deletes.tripleTail hk)
  let H := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straight noTag) (Curve.isValid_empty _) ha (Curve.Deletes.straightNone hk)
  let κ := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cup oneTag) (Curve.isValid_empty _) (Curve.isValid_pair false oneTag oneTag) ha
    (Curve.Restricts.cupSource _) (Curve.Restricts.cupTarget _)
  have sq : τ.app x ≫ G.app x = H.app x ≫ κ.app x :=
    NatTrans.congr_app (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _ _ _
      (Curve.Deletes.straightCupRight hk) _ _ _ _ _ _ (fun t => t.elim0)
      (fun t => by fin_cases t <;> rfl)) x
  let τ' := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_capStraight oneTag noTag) (Curve.isValid_triple oneTag oneTag noTag)
    (Curve.isValid_straight noTag) ha (Curve.Restricts.capStraightSource _ _)
    (Curve.Restricts.capStraightTarget _ _)
  let G' := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_triple oneTag oneTag noTag) (Curve.isValid_pair true oneTag oneTag) ha
    (Curve.Deletes.tripleInit hk)
  let κ' := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cap oneTag) (Curve.isValid_pair true oneTag oneTag) (Curve.isValid_empty _) ha
    (Curve.Restricts.capSource _) (Curve.Restricts.capTarget _)
  have : IsIso H := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso (H.app x) := inferInstance
  have sq' : τ'.app x ≫ H.app x = G'.app x ≫ κ'.app x :=
    NatTrans.congr_app (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _ _ _
      (Curve.Deletes.capStraightLeft hk) _ _ _ _ _ _ (fun t => by fin_cases t <;> rfl)
      (fun t => t.elim0)) x
  let v := Curve.isValid_triple (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag (1 + 2) 2)
  let g := deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_triple noTagTwo (strandTag 2 0) (strandTag 2 1))
    (Curve.isValid_pair false _ _) ha (Curve.Deletes.tripleTail hk₂)
  let g' := deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_triple (strandTag 2 0) (strandTag 2 1) noTagTwo)
    (Curve.isValid_pair true _ _) ha (Curve.Deletes.tripleInit hk₂)
  have : IsIso g := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso g' := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso (g.app x) := NatIso.isIso_app_of_isIso g x
  have : IsIso (g'.app x) := NatIso.isIso_app_of_isIso g' x
  exact exists_isIso_middle_points (cellsSegal S hn hgood hj₀ hj)
    (x₁ := (pointsFun S hn hgood hj₀ hj a).obj x) (x₂ := (partnerFun S hn hgood hj₀ hj a).obj x)
    (z₁ := (pairFun S hn hgood hj₀ hj true a ha).obj x)
    (z₂ := (pairFun S hn hgood hj₀ hj false a ha).obj x)
    (o₁ := (emptyFun S hn hgood hj₀ hj a ha).obj x) (o₂ := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    (u₁ := inv ((strandFst S hn hgood hj₀ hj ha true).app x))
    (u₂ := inv ((strandSnd S hn hgood hj₀ hj ha true).app x))
    (w₁ := (strandFst S hn hgood hj₀ hj ha false).app x)
    (w₂ := (strandSnd S hn hgood hj₀ hj ha false).app x)
    (capE := (capEdge S hn hgood hj₀ hj ha).app x) (cupE := (cupEdge S hn hgood hj₀ hj ha).app x)
    (z := (curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma)) v ha).obj x)
    (obj_merge_threeStrands S hn hgood hj₀ hj ha x)
    (obj_merge_threeStrands' S hn hgood hj₀ hj ha x)
    (obj_collapseRight_threeStrands S hn hgood hj₀ hj ha x)
    (obj_collapseLeft_threeStrands S hn hgood hj₀ hj ha x)
    ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
      (Curve.isValid_straightCup (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_straight _)
      (Curve.isValid_triple _ _ _) ha (Curve.Restricts.straightCupSource _ _)
      (Curve.Restricts.straightCupTarget _ _)).app x)
    ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
      (Curve.isValid_capStraight (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_triple _ _ _)
      (Curve.isValid_straight _) ha (Curve.Restricts.capStraightSource _ _)
      (Curve.Restricts.capStraightTarget _ _)).app x)
    _ _ (isIso_snake_app S hn hgood hj₀ hj ha x)
    (arrow_map_straightCup S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := oneTag) _
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (arrow_map_capStraight S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := oneTag) _
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (isIso_segal_straightCup S hn hgood hj₀ hj ha x)
    (isIso_segal_capStraight S hn hgood hj₀ hj ha x)
    (g.app x) (g'.app x) (τ.app x) (G.app x) (H.app x) (κ.app x) sq
    (arrow_map_straightCup S hn hgood hj₀ hj ha x (χ := noTag) (χ' := oneTag) _
      (strandTag_segal 0 1) (strandTag_segal 1 1))
    (arrow_map_cupBlock S hn hgood hj₀ hj ha x)
    (arrow_cupEdge S hn hgood hj₀ hj ha x)
    (τ'.app x) (G'.app x) (inv (H.app x)) (κ'.app x)
    (by rw [← Category.assoc, ← sq', Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (arrow_map_capStraight S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := noTag) _
      (strandTag_segal 0 0) (strandTag_segal 1 0))
    (arrow_map_capBlock S hn hgood hj₀ hj ha x)
    (arrow_capEdge S hn hgood hj₀ hj ha x)

end HigherCat.Bridge
