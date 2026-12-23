/-
Checks of the notions on surfaces with marked points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.FactorizationHomology.InteriorPlanes

/-!
# Surfaces with one marked point, and with none

* `exists_eq_ofChart`: every oriented surface with exactly one marked point is a surface with the
  centre of a chart marked, so nothing is lost when the point is given by a chart.
* `ofChart_eq_iff`: the marked surface depends on the centre of the chart alone.
* `isLeftKanExtendedFromDisk2_unmarked`: on the surfaces without marked point, factorization
  homology of marked surfaces is factorization homology: a map over pointed finite sets that is a
  left Kan extension from the discs without marked point.
-/

universe u w

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Checks.MarkedSurface

open FactorizationHomology MarkedPointSurface

/-- A surface whose only marked point is the centre of the chart `e` is the one of `e`. -/
theorem eq_ofChart {S : Surface.{u} false} {F : Finset S.carrier}
    (hF : ∀ p ∈ F, ¬ S.corners.IsBoundaryPoint p) (e : Surface.plane.{u} false ⟶ S)
    (h : F = {Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)}) :
    (⟨S, F, hF⟩ : MarkedPointSurface.{u}) = ofChart e := by
  subst h
  rfl

/-- **A surface with one marked point is given by a chart**: the point is the centre of an
oriented embedding of the plane. -/
theorem exists_eq_ofChart (X : MarkedPointSurface.{u}) {p : X.surface} (hX : X.marks = {p}) :
    ∃ e : Surface.plane.{u} false ⟶ X.surface, X = ofChart e := by
  obtain ⟨e, he, -⟩ := Surface.exists_hom_plane_origin
    (X.not_isBoundaryPoint p (hX ▸ Finset.mem_singleton_self p)) isOpen_univ (Set.mem_univ p)
  exact ⟨e, eq_ofChart X.not_isBoundaryPoint e (hX.trans (congrArg _ he.symm))⟩

/-- The marked surface of a chart depends on the centre of the chart alone. -/
theorem ofChart_eq_iff {S : Surface.{u} false} (e e' : Surface.plane.{u} false ⟶ S) :
    ofChart e = ofChart e' ↔ Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) =
      Surface.Hom.toContinuousMap e' (ModelDisk.ofPlane 0) :=
  ⟨fun h => Finset.singleton_injective (eq_of_heq (MarkedPointSurface.mk.inj h).2),
    fun h => eq_ofChart _ e' (congrArg _ h)⟩

/-- **Without marked points it is factorization homology**: the restriction to the surfaces without
marked point of a factorization homology of marked surfaces lies over pointed finite sets and is a
left Kan extension of its restriction to discs. -/
theorem isLeftKanExtendedFromDisk2_unmarked {V : SSet.{w + 2}}
    {q : V ⟶ NFin.{w + 2}} {G : (Mkd2Op.{w + 1}).1 ⟶ V}
    (h : IsMarkedSurfaceFactorizationHomology.{w + 1, w} q G) :
    (Mkd2Op.unmarked ≫ G) ≫ q = (Mfld2Op.{w + 1} false).2 ∧
      IsLeftKanExtendedFromDisk2.{w + 1, w} false false q (Mkd2Op.unmarked ≫ G) :=
  ⟨by
    rw [Category.assoc, h.2.2.1.1]
    exact Bridge.unmarked_comp_proj,
    Bridge.isLeftKanExtendedFromDisk2_unmarked h⟩

end Checks.MarkedSurface
