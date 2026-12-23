import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Projective
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Classical points of the de Rham prestack of an affine scheme

A classical point is an algebra with a map from `R`; a map of points is a map of algebras whose
composite with the first point differs from the second by nilpotents, so that isomorphism classes
over an algebra are the points of `R` in its reduction that lift. When `R` is of finite type the
composite is then a differential operator of finite order.

## Main definitions

* `DerivedGeometry.SmoothCrystals.ClassicalPoint k R`: the category of classical points;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.universal`: the point given by the identity.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- An algebra with a point of `R`. -/
structure ClassicalPoint : Type (u + 1) where
  /-- The algebra. -/
  alg : CommAlgCat.{u} k
  /-- The point. -/
  pt : R →ₐ[k] alg

namespace ClassicalPoint

variable {k R}

instance instAlgebra (z : ClassicalPoint k R) : Algebra R z.alg := z.pt.toRingHom.toAlgebra

instance instIsScalarTower (z : ClassicalPoint k R) : IsScalarTower k R z.alg :=
  IsScalarTower.of_algebraMap_eq fun c => (z.pt.commutes c).symm

/-- A map of points: the composite differs from the point by nilpotents. -/
@[ext]
structure Hom (z w : ClassicalPoint k R) where
  /-- The map of algebras. -/
  toAlgHom : z.alg →ₐ[k] w.alg
  isNilpotent : ∀ r, IsNilpotent (toAlgHom (z.pt r) - w.pt r)

instance : Category.{u} (ClassicalPoint k R) where
  Hom := Hom
  id z := ⟨AlgHom.id k z.alg, fun r => by simp⟩
  comp {z w v} f g := ⟨g.toAlgHom.comp f.toAlgHom, fun r => by
    have h : g.toAlgHom (f.toAlgHom (z.pt r)) - v.pt r =
        g.toAlgHom (f.toAlgHom (z.pt r) - w.pt r) + (g.toAlgHom (w.pt r) - v.pt r) := by
      rw [map_sub]
      ring
    rw [AlgHom.comp_apply, h]
    exact Commute.isNilpotent_add (Commute.all _ _) ((f.isNilpotent r).map g.toAlgHom)
      (g.isNilpotent r)⟩

/-- Maps of points are determined by the maps of algebras. -/
@[ext]
theorem hom_ext {z w : ClassicalPoint k R} {f g : z ⟶ w} (h : f.toAlgHom = g.toAlgHom) : f = g :=
  Hom.ext h

@[simp]
theorem id_toAlgHom (z : ClassicalPoint k R) : (𝟙 z : z ⟶ z).toAlgHom = AlgHom.id k z.alg :=
  rfl

@[simp]
theorem comp_toAlgHom {z w v : ClassicalPoint k R} (f : z ⟶ w) (g : w ⟶ v) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom :=
  rfl

variable (k R) in
/-- The point given by the identity of `R`. -/
abbrev universal : ClassicalPoint k R :=
  ⟨CommAlgCat.of k R, AlgHom.id k R⟩

/-- The composite of a point and a map of points is a differential operator of finite order. -/
theorem Hom.finiteOrder [Algebra.FiniteType k R] {z w : ClassicalPoint k R} (f : z ⟶ w) :
    (f.toAlgHom.comp (IsScalarTower.toAlgHom k R z.alg)).toLinearMap ∈
      operators k R w.alg := by
  obtain ⟨n, hn⟩ := exists_pow_span_sub_eq_bot w.pt
    (f.toAlgHom.comp (IsScalarTower.toAlgHom k R z.alg)) fun r =>
      mem_nilradical.2 (f.isNilpotent r)
  exact toLinearMap_mem_operators _ hn

end ClassicalPoint

end DerivedGeometry.SmoothCrystals
