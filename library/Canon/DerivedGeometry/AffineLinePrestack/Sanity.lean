import Canon.DerivedGeometry.AffineLinePrestack
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests of the affine line as a prestack

Its points over an algebra are the elements of the algebra, equivalently the algebra maps out of
the polynomial ring, and maps of algebras act on them by evaluation.
-/

namespace DerivedGeometry.AffineLinePrestackSanity

universe u

open CategoryTheory Polynomial

variable {k : Type u} [CommRing k]

/-- A point is determined by its algebra and its coordinate. -/
theorem point_unique (y : (ClassicalPrestack.affineLine k).obj) :
    y = ClassicalPrestack.affineLine.point k ((ClassicalPrestack.affineLine k).p.obj y)
      (ClassicalPrestack.affineLine.coord k y) :=
  rfl

/-- Over each algebra every element is the coordinate of exactly one point. -/
theorem existsUnique_coord (R : CommAlgCat.{u} k) (x : R) :
    ∃! y : (ClassicalPrestack.affineLine k).obj,
      ∃ h : (ClassicalPrestack.affineLine k).p.obj y = R,
        (eqToHom h).hom (ClassicalPrestack.affineLine.coord k y) = x := by
  refine ⟨ClassicalPrestack.affineLine.point k R x, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨S, z⟩ ⟨h, hz⟩
  obtain rfl : S = R := h
  obtain rfl : z = x := hz
  rfl

/-- A morphism of points is a map of algebras carrying one coordinate to the other. -/
theorem nonempty_hom_iff (R S : CommAlgCat.{u} k) (x : R) (y : S) :
    Nonempty (ClassicalPrestack.affineLine.point k R x ⟶
      ClassicalPrestack.affineLine.point k S y) ↔ ∃ f : R ⟶ S, f.hom x = y :=
  ⟨fun ⟨g⟩ => ⟨g.val, g.2⟩, fun ⟨f, h⟩ => ⟨CategoryOfElements.homMk _ _ f h⟩⟩

/-- The points over an algebra are the maps to it of the polynomial algebra in one variable. -/
theorem points_equiv_algHom (R : CommAlgCat.{u} k) :
    Function.Bijective fun g : k[X] →ₐ[k] R => show R from ClassicalPrestack.affineLine.coord k
      (ClassicalPrestack.affineLine.point k R (g X)) :=
  ⟨fun _ _ h => Polynomial.algHom_ext h, fun x => ⟨aeval x, aeval_X x⟩⟩

/-- The point with coordinate `0` and the one with coordinate `1` are not joined. -/
theorem isEmpty_hom_zero_one [Nontrivial k] :
    IsEmpty (ClassicalPrestack.affineLine.point k (CommAlgCat.of k k) (0 : k) ⟶
      ClassicalPrestack.affineLine.point k (CommAlgCat.of k k) (1 : k)) := by
  refine ⟨fun g => ?_⟩
  let f : CommAlgCat.of k k ⟶ CommAlgCat.of k k := g.val
  have h : f.hom (0 : k) = (1 : k) := g.2
  rw [show f.hom (0 : k) = 0 from map_zero f.hom] at h
  exact zero_ne_one h

end DerivedGeometry.AffineLinePrestackSanity
