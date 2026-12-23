/-
The operation of a planar arc diagram on the cobordism categories.
-/
import Canon.BarNatan.MorphismOperation
import Canon.Lemmas.BarNatan.CobordismOperation

/-!
# The planar algebra of cobordisms

A planar arc diagram `D` with holes of `ks i` boundary points and an outer circle of `k` points
acts on smoothings, by placing them into its holes (`BarNatan.ArcDiagram.smoothing`), and on
morphisms of the categories `Cob3l`, by placing them into the cylinders over its holes
(`BarNatan.ArcDiagram.coblMap`).  These two operations respect identities and composition, and
so form a functor from the product of the categories `Cob3l (ks i)` to `Cob3l k`: the operation
of `D` on the categories `Cob3l`.

## Main definitions

* `BarNatan.ArcDiagram.coblOp`: the functor `(∀ i, Cob3l (ks i)) ⥤ Cob3l k` of a planar arc
  diagram.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The operation of a planar arc diagram `D` on the categories `Cob³/l`: the functor from the
product of the categories `Cob3l (ks i)` of the holes of `D` to `Cob3l k` that sends a family of
smoothings to the smoothing obtained by placing them into the holes of `D`, and a family of
morphisms to the morphism obtained by placing them into the cylinders over the holes of `D`. -/
noncomputable def coblOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3l (ks i)) ⥤ Cob3l k where
  obj X := Cob3l.of (D.smoothing fun i => (X i).smoothing)
  map f := D.coblMap hD f
  map_id X := D.coblMap_id hD X
  map_comp f g := D.coblMap_comp hD f g

end ArcDiagram

end BarNatan
