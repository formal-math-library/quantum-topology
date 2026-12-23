import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint

/-!
# Morphisms of the homotopy category from points of the space of arrows

A point of the space of arrows of a Segal space whose ends are given points is a morphism
between them in the homotopy category of points. Triangles give composites.

## Main definitions and results

* `HigherCat.HoPoint.edgeHom`: the morphism of a point of the space of arrows.
* `HigherCat.HoPoint.edgeHom_comp`: a triangle gives a composite.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.HoPoint

variable {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}
  {p q r : HoPoint hZ}

/-- The morphism of a point of the space of arrows with the given ends. -/
noncomputable def edgeHom (e : (Z _⦋1⦌) _⦋0⦌) (hp : edgeSource Z e = p.point)
    (hq : edgeTarget Z e = q.point) : p ⟶ q :=
  SSet.π₀.mk (mapSpace.point Z e hp hq)

/-- The arrow of the morphism of a point is the arrow of the point. -/
theorem arrow_edgeHom (e : (Z _⦋1⦌) _⦋0⦌) (hp : edgeSource Z e = p.point)
    (hq : edgeTarget Z e = q.point) : arrow (edgeHom e hp hq) = HoArrow.ofEdge e :=
  HoArrow.mk_point_eq_ofEdge e hp hq

/-- A morphism whose arrow is that of a point is the morphism of the point. -/
theorem eq_edgeHom_iff {f : p ⟶ q} {e : (Z _⦋1⦌) _⦋0⦌} {hp : edgeSource Z e = p.point}
    {hq : edgeTarget Z e = q.point} : f = edgeHom e hp hq ↔ arrow f = HoArrow.ofEdge e :=
  ⟨fun h => h ▸ arrow_edgeHom e hp hq,
    fun h => arrow_injective (h.trans (arrow_edgeHom e hp hq).symm)⟩

/-- A triangle exhibits the morphism of its long edge as the composite of the short ones. -/
theorem edgeHom_comp (t : (Z _⦋2⦌) _⦋0⦌) {f g h : (Z _⦋1⦌) _⦋0⦌}
    (hf : (Z.δ 2).app (op ⦋0⦌) t = f) (hg : (Z.δ 0).app (op ⦋0⦌) t = g)
    (hh : (Z.δ 1).app (op ⦋0⦌) t = h) (fp : edgeSource Z f = p.point)
    (fq : edgeTarget Z f = q.point) (gq : edgeSource Z g = q.point)
    (gr : edgeTarget Z g = r.point) (hp : edgeSource Z h = p.point)
    (hr : edgeTarget Z h = r.point) :
    edgeHom f fp fq ≫ edgeHom g gq gr = edgeHom h hp hr := by
  refine (isComposite_arrow_iff _ _ _).1 ?_
  rw [arrow_edgeHom, arrow_edgeHom, arrow_edgeHom, ← hf, ← hg, ← hh]
  exact HoArrow.isComposite_of_triangle t

end HigherCat.HoPoint
