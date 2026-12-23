/-
The values of the operation of a planar arc diagram on the categories of cobordisms modulo the
local relations.
-/
import Canon.BarNatan.PlanarOperation

/-!
# The operation of a planar arc diagram on `Cob3l`: values

The functor `BarNatan.ArcDiagram.coblOp` of a planar arc diagram `D` sends smoothings to the
smoothing obtained by placing them into the holes of `D`, cobordisms to the cobordism obtained by
placing them into the cylinders over the holes, and it is additive in each hole.

## Main results

* `BarNatan.ArcDiagram.coblOp_eq_cobLift`: `coblOp` is the functor induced on the quotients.
* `BarNatan.ArcDiagram.coblOp_obj`, `BarNatan.ArcDiagram.coblOp_map`: the values of `coblOp` on
  smoothings and on cobordisms.
* `BarNatan.ArcDiagram.isSlotAdditive_coblOp`: `coblOp` is additive in each hole.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The operation of a planar arc diagram on the categories `Cob3l` is the functor that the
operation on cobordisms induces on the quotients by the local relations. -/
theorem coblOp_eq_cobLift (D : ArcDiagram ι ks k) (hD : D.IsDrawable) : D.coblOp hD = D.cobLift hD :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (D.coblMap_eq_cobLift_map hD f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The operation of a planar arc diagram on smoothings, as objects of `Cob3l`. -/
theorem coblOp_obj (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (P : ∀ i, Smoothing (ks i)) :
    (D.coblOp hD).obj (fun i => Cob3l.of (P i)) = Cob3l.of (D.smoothing P) :=
  rfl

/-- The operation of a planar arc diagram on cobordisms, as morphisms of `Cob3l`. -/
theorem coblOp_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  (D.coblMap_eq_cobLift_map hD _).trans
    (multiLift_map_embedding (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)
      (fun i => Cob3.of (P i)) (fun i => Cob3.of (P' i)) (fun i => Cob3.homMk (C i)))

/-- The operation of a planar arc diagram on the categories `Cob3l` is additive in each hole. -/
theorem isSlotAdditive_coblOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    IsSlotAdditive (D.coblOp hD) :=
  (D.coblOp_eq_cobLift hD) ▸
    isSlotAdditive_multiLift (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)

end ArcDiagram

end BarNatan
