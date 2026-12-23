import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctorsAmbient
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedAmbient
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.StraightNatural

/-!
# Functors carrying the strands of points

A family of functors of rows of cells with a map of points which carries the functors of curves,
their transformations, the deletions and the homotopies of one strand carries the entries of the
pair of strands and the cap. Restriction along a map of chains and a map of ambients are such.

## Main definitions and results

* `HigherCat.Bridge.Carriage`, with `HigherCat.Bridge.Carriage.isCarried_strandFst`,
  `HigherCat.Bridge.Carriage.isCarried_strandSnd`, `HigherCat.Bridge.Carriage.isCarried_capEdge`
* `HigherCat.Bridge.resCarriage`, `HigherCat.Bridge.ambientCarriage`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon.Planar.Curve

/-- A curve restricts itself along an identity of finite pointed sets. -/
def Restricts.reflPush {p : SegalGamma} {q : HigherCat.SegalGamma} {A : SimplexCategory}
    (C : Curve p (HigherCat.Bridge.toCanonGamma.obj q) A) :
    Restricts C C (𝟙 A) (𝟙 p) (HigherCat.Bridge.toCanonGamma.map (𝟙 q)) where
  under := id
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := by simp
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, h.symm⟩

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred (isSegalDiagram_ground)
open Canon.Planar (Curve)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap)

variable (S S' : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))
  (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a a' : ℕ} (ha : a ≤ 1) (ha' : a' ≤ 1)

/-- Functors of rows of cells with a map of points carrying curves and strands. -/
structure Carriage where
  /-- The functor on a row. -/
  row (q : SegalGamma) :
    HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀
      (Nat.lt_succ_of_lt hj)).row q (op ⦋a⦌)) ⥤
    HoPoint ((isSegalDiagram_moritaCells S' hn hgood' hj₀
      (Nat.lt_succ_of_lt hj)).row q (op ⦋a'⦌))
  /-- The map of points. -/
  point : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) →
    HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a'⦌))
  obj_curveFun {q : SegalGamma} {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
    (hC : C.IsValid) (x : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :
    (row q).obj ((curveFun S hn hgood hj₀ hj hC ha).obj x) =
      (curveFun S' hn hgood' hj₀ hj hC ha').obj (point x)
  isCarried_deletesNatHom {q : SegalGamma}
    {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌} (hC : C.IsValid)
    (hD : D.IsValid) (P : Curve.Deletes D C) :
    HoPoint.IsCarried (row q) point (deletesNatHom S hn hgood hj₀ hj hC hD ha P)
      (deletesNatHom S' hn hgood' hj₀ hj hC hD ha' P)
  isCarried_curveArrow {q : SegalGamma}
    {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
    {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌} (hE : E.IsValid)
    (hC : C.IsValid) (hD : D.IsValid)
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) :
    HoPoint.IsCarried (row q) point (curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁)
      (curveArrow S' hn hgood' hj₀ hj hE hC hD ha' R₀ R₁)
  isCarried_straightNat :
    HoPoint.IsCarried (row ((1 : ℕ) : SegalGamma)) point (straightNat S hn hgood hj₀ hj ha)
      (straightNat S' hn hgood' hj₀ hj ha')
  isCarried_reversedNat :
    HoPoint.IsCarried (row ((1 : ℕ) : SegalGamma)) point (reversedNat S hn hgood hj₀ hj ha)
      (reversedNat S' hn hgood' hj₀ hj ha')

namespace Carriage

variable {S S' hn hgood hgood' hj₀ hj ha ha'}
  (κ : Carriage S S' hn hgood hgood' hj₀ hj ha ha')

/-- Single strands are carried. -/
theorem isCarried_strandNat (b : Bool)
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    (hχ : χ = 𝟙 (Canon.SegalGamma.mk 1))
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    (hC : C.IsValid) (eC : C = bif b then Curve.straight χ else Curve.reversed χ) :
    HoPoint.IsCarried (κ.row ((1 : ℕ) : SegalGamma)) κ.point
      (strandNat S hn hgood hj₀ hj ha b hχ hC eC)
      (strandNat S' hn hgood' hj₀ hj ha' b hχ hC eC) := by
  cases b
  · exact κ.isCarried_reversedNat.eqToHom_comp
  · exact κ.isCarried_straightNat.eqToHom_comp

/-- An entry of a pair of strands is carried. -/
theorem isCarried_entry (b : Bool)
    {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    {hC : C.IsValid} {hD : D.IsValid} {P : Curve.Deletes D C}
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    {hχ : χ = 𝟙 (Canon.SegalGamma.mk 1)}
    {eC : D = bif b then Curve.straight χ else Curve.reversed χ}
    {G : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))}
    {e : G = curveFun S hn hgood hj₀ hj hC ha}
    {G' : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a'⦌)) ⥤
      HoPoint ((isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj)).row
        ((1 : ℕ) : SegalGamma) (op ⦋a'⦌))}
    {e' : G' = curveFun S' hn hgood' hj₀ hj hC ha'} :
    HoPoint.IsCarried (κ.row ((1 : ℕ) : SegalGamma)) κ.point
      (eqToHom e ≫ deletesNatHom S hn hgood hj₀ hj hC hD ha P ≫
        strandNat S hn hgood hj₀ hj ha b hχ hD eC)
      (eqToHom e' ≫ deletesNatHom S' hn hgood' hj₀ hj hC hD ha' P ≫
        strandNat S' hn hgood' hj₀ hj ha' b hχ hD eC) :=
  ((κ.isCarried_deletesNatHom hC hD P).comp
    (κ.isCarried_strandNat b hχ hD eC)).eqToHom_comp

/-- First entries of pairs of strands are carried. -/
theorem isCarried_strandFst (b : Bool) :
    HoPoint.IsCarried (κ.row ((1 : ℕ) : SegalGamma)) κ.point
      (strandFst S hn hgood hj₀ hj ha b) (strandFst S' hn hgood' hj₀ hj ha' b) := by
  unfold strandFst
  exact κ.isCarried_entry b

/-- Second entries of pairs of strands are carried. -/
theorem isCarried_strandSnd (b : Bool) :
    HoPoint.IsCarried (κ.row ((1 : ℕ) : SegalGamma)) κ.point
      (strandSnd S hn hgood hj₀ hj ha b) (strandSnd S' hn hgood' hj₀ hj ha' b) := by
  unfold strandSnd
  exact κ.isCarried_entry (!b)

/-- The cap is carried. -/
theorem isCarried_capEdge :
    HoPoint.IsCarried (κ.row ((1 : ℕ) : SegalGamma)) κ.point
      (capEdge S hn hgood hj₀ hj ha) (capEdge S' hn hgood' hj₀ hj ha') :=
  (κ.isCarried_curveArrow _ _ _ _ _).eqToHom_conj

end Carriage

variable {S S'}

/-- The point of indices of a map of chains over the points. -/
theorem pointsRes_eq (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    pointsRes S n j θ = (cellsRowMap S (n := n) (j := j)
      (CategoryStruct.id (obj := SegalGamma) ((1 : ℕ) : SegalGamma)) θ).app (op ⦋0⦌) := by
  rw [cellsRowMap_app]
  refine congrArg (S.moritaGamma n).map (Prod.ext ?_ rfl)
  exact (CategoryTheory.Functor.map_id toCanonGamma _).symm

/-- The identity of an index over a point sends every vertex to the first. -/
theorem cellIndexShape_id_apply (u) :
    ((𝟙 (cellIndexShape j n a 0)) (cellPlace hj).castSucc).toOrderHom u = 0 := by
  refine Fin.ext ?_
  have h := u.isLt
  have e := congrArg SimplexCategory.len (cellIndexShape_place hj a 0)
  change _ = 0 at e
  change (u : ℕ) = 0
  omega

/-- Restriction along a map of chains carries the homotopy of the straight strand. -/
theorem pointsRes_straightTo (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    pointsRes S n j θ ▷ (Δ[1] : SSet.{u}) ≫ (straightTo S hgood hj ha').h =
      (straightTo S hgood hj ha).h ≫ (cellsRowMap S (n := n) (j := j)
        (CategoryStruct.id (obj := SegalGamma) ((1 : ℕ) : SegalGamma)) θ).app (op ⦋0⦌) := by
  rw [pointsRes_eq, cellsRowMap_app, CategoryTheory.Functor.map_id]
  exact Canon.Planar.straightHomotopy_natural (S := S) (𝟙 (Canon.SegalGamma.mk 1))
    (cellMap j n θ (𝟙 ⦋0⦌)) (cellPlace hj)
    (congrArg SimplexCategory.len (cellIndexShape_place hj a 0)) (placeHom hj a 0)
    (placeHom hj a' 0) (cellIndexShape_id_apply hj) (cellIndexShape_id_apply hj) hgood
    (cellIndexShape_len_le_one hj ha zero_le_one) (cellIndexShape_len_le_one hj ha' zero_le_one)

/-- Restriction along a map of chains carries the straight strand. -/
theorem isCarried_straightNat_res (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    HoPoint.IsCarried (cellsRowFun S hn hgood hj₀ hj (CategoryStruct.id (obj := SegalGamma)
        ((1 : ℕ) : SegalGamma)) θ) (fun x => (pointsResFun S hn hgood hj₀ hj θ).obj x)
      (straightNat S hn hgood hj₀ hj ha) (straightNat S hn hgood hj₀ hj ha') := by
  intro x
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a' 0
  unfold straightNat
  refine HoPoint.arrow_map_homotopyNat _ (pointsRes S n j θ) _ _ ?_ x
  exact pointsRes_straightTo hgood hj ha ha' θ

/-- Restriction along a map of chains carries the homotopy of the reversed strand. -/
theorem pointsRes_reversedTo (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    pointsRes S n j θ ▷ (Δ[1] : SSet.{u}) ≫ (reversedTo S hgood hj ha').h =
      (reversedTo S hgood hj ha).h ≫ (cellsRowMap S (n := n) (j := j)
        (CategoryStruct.id (obj := SegalGamma) ((1 : ℕ) : SegalGamma)) θ).app (op ⦋0⦌) := by
  rw [pointsRes_eq, cellsRowMap_app, CategoryTheory.Functor.map_id]
  exact Canon.Planar.reversedHomotopy_natural (S := S) (𝟙 (Canon.SegalGamma.mk 1))
    (cellMap j n θ (𝟙 ⦋0⦌)) (cellPlace hj)
    (congrArg SimplexCategory.len (cellIndexShape_place hj a 0))
    (congrArg SimplexCategory.len (cellIndexShape_place hj a' 0)) (placeHom hj a 0)
    (placeHom hj a' 0) hgood (cellIndexShape_len_le_one hj ha zero_le_one)
    (cellIndexShape_len_le_one hj ha' zero_le_one)

/-- Restriction along a map of chains carries the reversed strand. -/
theorem isCarried_reversedNat_res (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    HoPoint.IsCarried (cellsRowFun S hn hgood hj₀ hj (CategoryStruct.id (obj := SegalGamma)
        ((1 : ℕ) : SegalGamma)) θ) (fun x => (pointsResFun S hn hgood hj₀ hj θ).obj x)
      (reversedNat S hn hgood hj₀ hj ha) (reversedNat S hn hgood hj₀ hj ha') := by
  intro x
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a' 0
  unfold reversedNat
  refine HoPoint.arrow_map_homotopyNat _ (pointsRes S n j θ) _ _ ?_ x
  exact pointsRes_reversedTo hgood hj ha ha' θ

/-- Restriction along a map of chains carries strands. -/
noncomputable def resCarriage (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    Carriage S S hn hgood hgood hj₀ hj ha ha' where
  row q := cellsRowFun S hn hgood hj₀ hj (𝟙 q) θ
  point x := (pointsResFun S hn hgood hj₀ hj θ).obj x
  obj_curveFun hC x := Functor.congr_obj (curveFun_comp_map S hn hgood hj₀ hj hC ha hC (𝟙 _) θ ha'
    (Curve.Restricts.reflPush _)) x
  isCarried_deletesNatHom hC hD P x :=
    arrow_map_deletesNatHom S hn hgood hj₀ hj hC hD ha hC hD (𝟙 _) θ ha' P P
      (Curve.Restricts.reflPush _) (Curve.Restricts.reflPush _) (fun _ => rfl) x
  isCarried_curveArrow hE hC hD R₀ R₁ x :=
    arrow_map_curveArrow S hn hgood hj₀ hj hE hC hD ha hC hD hE (𝟙 _) θ ha'
      (Curve.Restricts.reflPush _) R₀ R₁ R₀ R₁ x
  isCarried_straightNat := isCarried_straightNat_res hn hgood hj₀ hj ha ha' θ
  isCarried_reversedNat := isCarried_reversedNat_res hn hgood hj₀ hj ha ha' θ

variable (η : S.diagram ⟶ S'.diagram)
  (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
    (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
      Canon.IsMoritaFamily (S.gridDiagram n) s →
        Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p)))

/-- A map of ambients carries the straight strand. -/
theorem isCarried_straightNat_ambient :
    HoPoint.IsCarried (cellsAmbientFun η h hn hgood hgood' hj₀ hj ((1 : ℕ) : SegalGamma) a)
      (fun x => (pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x)
      (straightNat S hn hgood hj₀ hj ha) (straightNat S' hn hgood' hj₀ hj ha) := by
  intro x
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  have := kanComplex_cells S' hn hgood' (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  unfold straightNat
  refine HoPoint.arrow_map_homotopyNat _ (pointsAmbientMap η h j a) _ _ ?_ x
  exact Canon.Planar.straightHomotopy_ambient (S := S) (S' := S') η h (𝟙 _) (cellPlace hj) hgood
    hgood' (cellIndexShape_len_le_one hj ha zero_le_one) (𝟙 (Canon.SegalGamma.mk 1))
    (placeHom hj a 0) (cellIndexShape_id_apply hj)

/-- A map of ambients carries the reversed strand. -/
theorem isCarried_reversedNat_ambient :
    HoPoint.IsCarried (cellsAmbientFun η h hn hgood hgood' hj₀ hj ((1 : ℕ) : SegalGamma) a)
      (fun x => (pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x)
      (reversedNat S hn hgood hj₀ hj ha) (reversedNat S' hn hgood' hj₀ hj ha) := by
  intro x
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  have := kanComplex_cells S' hn hgood' (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  unfold reversedNat
  refine HoPoint.arrow_map_homotopyNat _ (pointsAmbientMap η h j a) _ _ ?_ x
  exact Canon.Planar.reversedHomotopy_ambient (S := S) (S' := S') η h (cellPlace hj) hgood hgood'
    (cellIndexShape_len_le_one hj ha zero_le_one)
    (congrArg SimplexCategory.len (cellIndexShape_place hj a 0)) (placeHom hj a 0)

/-- A map of ambients carries strands. -/
noncomputable def ambientCarriage : Carriage S S' hn hgood hgood' hj₀ hj ha ha where
  row q := cellsAmbientFun η h hn hgood hgood' hj₀ hj q a
  point x := (pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x
  obj_curveFun hC x := Functor.congr_obj
    (curveFun_comp_ambient η h hn hgood hgood' hj₀ hj hC ha) x
  isCarried_deletesNatHom hC hD P x :=
    arrow_map_deletesNatHom_ambient η h hn hgood hgood' hj₀ hj hC hD ha P x
  isCarried_curveArrow hE hC hD R₀ R₁ x :=
    arrow_map_curveArrow_ambient η h hn hgood hgood' hj₀ hj hC hD hE ha R₀ R₁ x
  isCarried_straightNat := isCarried_straightNat_ambient hn hgood hgood' hj₀ hj ha η h
  isCarried_reversedNat := isCarried_reversedNat_ambient hn hgood hgood' hj₀ hj ha η h

end HigherCat.Bridge
