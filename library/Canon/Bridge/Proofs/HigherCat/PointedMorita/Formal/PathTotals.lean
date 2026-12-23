import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HomotopyArrows

/-!
# Path arrows as paths of chains

The arrow of totals of a path arrow is a path of the calculus of a Segal diagram, and the
transformation of a homotopy of maps into the space of points consists of path arrows.

## Main results

* `HigherCat.HoPoint.isPath_homotopyNat`
* `HigherCat.GammaFibred.isPath_ofArrow`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace HoPoint

variable {K : SSet.{u}} {hK : IsSegalSpace (constSimplicialSpace K)} {Z : SimplicialObject SSet.{u}}
  {hZ : IsSegalSpace Z} [SSet.KanComplex (Z _⦋0⦌)] {f g : K ⟶ Z _⦋0⦌}

/-- The transformation of a homotopy consists of path arrows. -/
theorem isPath_homotopyNat (H : SSet.Homotopy f g) (x : HoPoint hK) :
    IsPath ((homotopyNat (hK := hK) (hZ := hZ) H).app x) :=
  ⟨pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) x.point),
    ((src_pathSpaceArrow _).trans (congrArg (fun k => k.app (op ⦋0⦌) x.point)
      (homotopyPath_ev_zero H))).trans (point_pointFunctor f x).symm,
    ((tgt_pathSpaceArrow _).trans (congrArg (fun k => k.app (op ⦋0⦌) x.point)
      (homotopyPath_ev_one H))).trans (point_pointFunctor g x).symm,
    (arrow_homotopyNat H x).symm⟩

end HoPoint

namespace GammaFibred

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- The arrow of totals of a path arrow is a path. -/
theorem isPath_ofArrow {k N : ℕ} {z w : (hoFunctor hA).obj ((k : SegalGamma), op ⦋N⦌)}
    (v : z ⟶ w) (hv : HoPoint.IsPath v) :
    (weakCalculus hA).IsPath (n := N) (Mor.ofArrow (hasSegalEquivalences_hoFunctor hA) v) := by
  obtain ⟨g, hs, ht, e⟩ := hv
  obtain ⟨f, rfl⟩ := HoPoint.exists_arrow_eq
    (hZ := (isSegalDiagram_ground hA).row (k : SegalGamma) (op ⦋N⦌)) g (p := ⟨z.point⟩)
    (q := ⟨w.point⟩) hs ht
  refine ⟨Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) f, ?_⟩
  refine (Mor.map_ofArrow (hasSegalEquivalences_hoFunctor hA)
    (hoFunctorMap (isSegalDiagram_ground hA) hA (groundMap A)) f).trans
      (ofArrow_congr_arrow hA _ _ v ?_)
  exact (HoPoint.arrow_map _ f).trans e

end GammaFibred

end HigherCat
