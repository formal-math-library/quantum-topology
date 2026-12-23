import Canon.DerivedGeometry.ClassicalStack
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.RingTheory.RingHom.Etale

/-!
# Étale covers of a prestack in groupoids by a point

A point of a prestack in groupoids is a map to it from an affine scheme.  Its fibre products with
the other points are coproducts of points, and when these exist and are étale and surjective, the
point is an étale cover.  Up to nilpotent functions it is enough that the point is reached from the
reduced points smooth locally and has coproducts with its étale images.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsEtaleCover`
* `DerivedGeometry.ClassicalPrestack.CoversReduced`
-/

universe u

open CategoryTheory Limits

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (Y : ClassicalPrestack k) (a : Y.obj)

/-- A point is an étale cover: its coproducts with all points exist and are étale and surjective
over these. -/
def IsEtaleCover : Prop :=
  ∀ y : Y.obj, ∃ (c : Y.obj) (i : a ⟶ c) (j : y ⟶ c), Nonempty (IsColimit (BinaryCofan.mk i j)) ∧
    (Y.p.map j).hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap (Y.p.map j).hom.toRingHom)

/-- A point covers the reduced points: smooth locally each of them receives a map from it, and its
coproducts with the points étale over it exist and are étale over these. -/
structure CoversReduced : Prop where
  exists_smooth (y : Y.obj) (_ : IsReduced (Y.p.obj y)) (p : PrimeSpectrum (Y.p.obj y)) :
    ∃ (c : Y.obj) (j : y ⟶ c), Nonempty (a ⟶ c) ∧ (Y.p.map j).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (Y.p.map j).hom.toRingHom)
  exists_isColimit (y : Y.obj) (g : a ⟶ y) (_ : (Y.p.map g).hom.toRingHom.Etale) :
    ∃ (c : Y.obj) (i : a ⟶ c) (j : y ⟶ c), Nonempty (IsColimit (BinaryCofan.mk i j)) ∧
      (Y.p.map j).hom.toRingHom.Etale

variable {Y a}

/-- An étale cover covers the reduced points. -/
theorem IsEtaleCover.coversReduced (h : Y.IsEtaleCover a) : Y.CoversReduced a where
  exists_smooth y _ p :=
    have ⟨c, i, j, _, hj, hs⟩ := h y
    ⟨c, j, ⟨i⟩, ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hj).2, hs p⟩
  exists_isColimit y _ _ :=
    have ⟨c, i, j, hc, hj, _⟩ := h y
    ⟨c, i, j, hc, hj⟩

end DerivedGeometry.ClassicalPrestack
