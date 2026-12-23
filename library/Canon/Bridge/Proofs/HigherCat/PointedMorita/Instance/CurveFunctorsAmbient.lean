import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveAmbient

/-!
# The functors of curves commute with maps of ambients

A map of diagrams over finite pointed sets which keeps families of composite algebras maps the
cells, and it carries the functors of curves, their transformations and the isomorphisms of
deleting visits to those of the target.

## Main results

* `HigherCat.GammaFibred.hoFunctorMap_app_toFunctor`
* `HigherCat.Bridge.curveFun_comp_ambient`
* `HigherCat.Bridge.arrow_map_curveArrow_ambient`,
  `HigherCat.Bridge.arrow_map_deletesNatHom_ambient`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat.GammaFibred

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B) (φ : A ⟶ B) (q : SegalGamma)
  (a : SimplexCategoryᵒᵖ)

/-- The functor on a row of a map of diagrams. -/
theorem hoFunctorMap_app_toFunctor :
    ((hoFunctorMap hA hB φ).app (q, a)).toFunctor =
      HoPoint.map (hZ := hA.row q a) (hZ' := hB.row q a) ((φ.app q).app a) :=
  rfl

end HigherCat.GammaFibred

namespace HigherCat.Bridge

open GammaFibred (isSegalDiagram_ground)
open Canon.Planar (Curve curveMap curveMap_ambient deletesHomotopy deletesHomotopy_ambient)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap)

variable {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (η : S.diagram ⟶ S'.diagram)
  (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
    (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
      Canon.IsMoritaFamily (S.gridDiagram n) s →
        Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p)))
  (hn : 1 ≤ n) (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))
  (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {q : SegalGamma} {a : ℕ}

/-- The map of a row of cells of a map of ambients. -/
noncomputable abbrev cellsAmbientMap (j : ℕ) (q : SegalGamma) (a : ℕ) :
    ((moritaCells S n j).obj q).obj (op ⦋a⦌) ⟶ ((moritaCells S' n j).obj q).obj (op ⦋a⦌) :=
  ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h)).app q).app (op ⦋a⦌)

/-- The map of points of a map of ambients. -/
noncomputable abbrev pointsAmbientMap (j a : ℕ) : cellPoints S n j a ⟶ cellPoints S' n j a :=
  (cellsAmbientMap η h j ((1 : ℕ) : SegalGamma) a).app (op ⦋0⦌)

/-- The functor of a row of cells of a map of ambients. -/
noncomputable abbrev cellsAmbientFun (q : SegalGamma) (a : ℕ) :
    HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row q (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj)).row q
        (op ⦋a⦌)) :=
  HoPoint.map (cellsAmbientMap η h j q a)

/-- The functor of points of a map of ambients. -/
noncomputable abbrev pointsAmbientFun (a : ℕ) :
    HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_ground
        (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))).row
          ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) :=
  HoPoint.map (constSpaceMap (pointsAmbientMap η h j a))

variable {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
  {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌}
  (hC : C.IsValid) (hD : D.IsValid) (hE : E.IsValid) (ha : a ≤ 1)

/-- The functors of curves commute with maps of ambients. -/
theorem curveFun_comp_ambient :
    curveFun S hn hgood hj₀ hj hC ha ⋙ cellsAmbientFun η h hn hgood hgood' hj₀ hj q a =
      pointsAmbientFun η h hn hgood hgood' hj₀ hj a ⋙ curveFun S' hn hgood' hj₀ hj hC ha :=
  HoPoint.pointFunctor_comp_map (cellsAmbientMap η h j q a) (pointsAmbientMap η h j a)
    (curveMap_ambient η h hC (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood hgood'
      (cellIndexShape_len_le_one hj ha zero_le_one))

/-- Maps of ambients carry the transformation of a curve to that of the target. -/
theorem arrow_map_curveArrow_ambient
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (x : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :
    HoPoint.arrow ((cellsAmbientFun η h hn hgood hgood' hj₀ hj q a).map
          ((curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁).app x)) =
      HoPoint.arrow ((curveArrow S' hn hgood' hj₀ hj hE hC hD ha R₀ R₁).app
        ((pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x)) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI := kanComplex_cells S' hn hgood' (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  HoPoint.arrow_map_edgeNat (cellsAmbientMap η h j q a) (pointsAmbientMap η h j a)
    (curveMap_ambient η h hE (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (cellPlace hj) (placeHom hj a 1) hgood hgood' (cellIndexShape_len_le_one hj ha le_rfl)) x

/-- Maps of ambients carry the isomorphism of a deletion to that of the target. -/
theorem arrow_map_deletesNatHom_ambient (P : Curve.Deletes D C)
    (x : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :
    HoPoint.arrow ((cellsAmbientFun η h hn hgood hgood' hj₀ hj q a).map
          ((deletesNatHom S hn hgood hj₀ hj hC hD ha P).app x)) =
      HoPoint.arrow ((deletesNatHom S' hn hgood' hj₀ hj hC hD ha P).app
        ((pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x)) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  haveI := kanComplex_cells S' hn hgood' (Nat.lt_succ_of_lt hj) q a 0
  HoPoint.arrow_map_homotopyNat (cellsAmbientMap η h j q a) (pointsAmbientMap η h j a)
    (deletesHomotopy hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
      (cellIndexShape_len_le_one hj ha zero_le_one) P)
    (deletesHomotopy hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood'
      (cellIndexShape_len_le_one hj ha zero_le_one) P)
    (deletesHomotopy_ambient η h hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood hgood'
      (cellIndexShape_len_le_one hj ha zero_le_one) P) x

end HigherCat.Bridge
