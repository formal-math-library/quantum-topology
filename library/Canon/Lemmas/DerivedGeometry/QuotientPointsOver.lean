/-
The points of a quotient prestack over one algebra, pushed along arrows out of it.
-/
import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.CategoryTheory.Products.Basic

/-!
# The points of a quotient over an algebra

The points over an algebra `R` of the quotient of a functor `F` by a functor of groups `G` form
the action groupoid of `G(R)` on `F(R)`.  Arrows out of `R` to the values of a diagram push these
points to points over the values.

## Main definitions

* `DerivedGeometry.ActedFunctor.PointsOver`: the groupoid over an algebra.
* `DerivedGeometry.ActedFunctor.PointsOver.push`: pushing along a family of arrows.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ActedFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)
  (R : CommAlgCat.{u} k)

/-- A point of the quotient over `R`. -/
structure PointsOver : Type (u + 1) where
  /-- The point. -/
  point : A.space.obj R

namespace PointsOver

variable {A R}

/-- A map of points over `R`: an element carrying the source to the target. -/
@[ext]
structure Hom (a b : PointsOver A R) where
  /-- The element. -/
  elem : G.obj R
  /-- It carries the source to the target. -/
  act_point : A.act R elem a.point = b.point

instance groupoid : Groupoid.{u} (PointsOver A R) where
  Hom := Hom
  id a := ⟨1, by rw [map_one]; rfl⟩
  comp {a b c} f g := ⟨g.elem * f.elem, by
    rw [map_mul]
    change A.act R g.elem (A.act R f.elem a.point) = _
    rw [f.act_point, g.act_point]⟩
  id_comp f := Hom.ext (mul_one f.elem)
  comp_id f := Hom.ext (one_mul f.elem)
  assoc f g h := Hom.ext (mul_assoc h.elem g.elem f.elem).symm
  inv {a b} f := ⟨f.elem⁻¹, by
    rw [← f.act_point]
    change (A.act R f.elem⁻¹ * A.act R f.elem) a.point = a.point
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl⟩
  inv_comp f := Hom.ext (mul_inv_cancel f.elem)
  comp_inv f := Hom.ext (inv_mul_cancel f.elem)

/-- Maps of points over `R` are equal when their elements are. -/
theorem hom_ext {a b : PointsOver A R} {f g : a ⟶ b} (h : f.elem = g.elem) : f = g :=
  Hom.ext h

variable (A R) in
/-- The points over `R` among all points. -/
def incl : PointsOver A R ⥤ QuotientPoint A where
  obj a := ⟨R, a.point⟩
  map f := ⟨𝟙 R, f.elem, by rw [Functor.map_id_apply]; exact f.act_point⟩
  map_id _ := rfl
  map_comp f g := QuotientPoint.Hom.ext (Category.id_comp (𝟙 R)).symm <| by
    change g.elem * f.elem = g.elem * G.map (𝟙 R) f.elem
    simp

variable {K : Type (u + 1)} [Category.{u} K] {r : K ⥤ CommAlgCat.{u} k}
  (α : (Functor.const K).obj R ⟶ r)

variable (A) in
/-- The points over `R` pushed along the arrows. -/
def push : K × PointsOver A R ⥤ QuotientPoint A where
  obj z := ⟨r.obj z.1, A.space.map (α.app z.1) z.2.point⟩
  map {z w} f := ⟨r.map f.1, G.map (α.app w.1) f.2.elem, by
    show A.act (r.obj w.1) (G.map (α.app w.1) f.2.elem)
      (A.space.map (r.map f.1) (A.space.map (α.app z.1) z.2.point)) =
        A.space.map (α.app w.1) w.2.point
    rw [← Functor.map_comp_apply,
      show α.app z.1 ≫ r.map f.1 = α.app w.1 from
        (α.naturality f.1).symm.trans (Category.id_comp _)]
    exact (A.natural _ _ _).symm.trans (congrArg (A.space.map (α.app w.1)) f.2.act_point)⟩
  map_id z := QuotientPoint.Hom.ext (r.map_id z.1) (map_one (G.map (α.app z.1)).hom)
  map_comp {z w v} f g := QuotientPoint.Hom.ext (r.map_comp f.1 g.1) <| by
    have h : α.app w.1 ≫ r.map g.1 = α.app v.1 :=
      (α.naturality g.1).symm.trans (Category.id_comp _)
    change G.map (α.app v.1) (g.2.elem * f.2.elem) =
      G.map (α.app v.1) g.2.elem * G.map (r.map g.1) (G.map (α.app w.1) f.2.elem)
    rw [map_mul, ← h, G.map_comp]
    rfl

/-- They lie over the diagram. -/
theorem push_forget :
    push A α ⋙ QuotientPoint.forget A = CategoryTheory.Prod.fst K (PointsOver A R) ⋙ r :=
  rfl

variable (A) in
/-- The arrows from the points to their pushes. -/
def toPush : CategoryTheory.Prod.snd K (PointsOver A R) ⋙ incl A R ⟶ push A α where
  app z := ⟨α.app z.1, 1, by rw [map_one]; rfl⟩
  naturality z w f := QuotientPoint.Hom.ext (α.naturality f.1) <| by
    change (1 : G.obj (r.obj w.1)) * G.map (α.app w.1) f.2.elem =
      G.map (α.app w.1) f.2.elem * G.map (r.map f.1) 1
    simp

/-- They lie over the arrows. -/
theorem whiskerRight_toPush_forget :
    Functor.whiskerRight (toPush A α) (QuotientPoint.forget A) =
      Functor.whiskerLeft (CategoryTheory.Prod.fst K (PointsOver A R)) α :=
  rfl

end PointsOver

end DerivedGeometry.ActedFunctor

end
