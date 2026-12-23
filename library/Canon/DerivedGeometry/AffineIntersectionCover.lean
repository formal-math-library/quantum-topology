import Canon.DerivedGeometry.ZariskiOpen

/-!
# Affine covers with affine intersections

A prestack with a finite cover by affine Zariski opens whose intersections in pairs are affine
has a Čech nerve all of whose levels are disjoint unions of affines.  Separated quasi-compact
schemes are the examples.

## Main definitions

* `DerivedGeometry.HasAffineIntersectionCover π p`: there is such a cover.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (p : X ⟶ B)

/-- A prestack *has a finite cover by affine Zariski opens with affine pairwise intersections*:
finitely many Zariski open subprestacks, each corepresented by an algebra, such that every point
with values in a field lies in one of them and the points common to any two again span a
subprestack corepresented by an algebra.  A derived stack with such a cover is a quasi-compact
derived scheme whose affines meet in affines, for example a separated one.

See more: gaitsgory-rozenblyum-vol1, Chapter 2, Section 3; standard
Convention: finitely many opens, which is quasi-compactness; the open cut out by two opens is the set of their common points, as open immersions are monomorphisms; an empty intersection counts as affine only through its point over the zero algebra, which a derived stack has. -/
def HasAffineIntersectionCover : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set (X _⦋0⦌)),
    (∀ i, IsZariskiOpen π p (P i) ∧ IsAffineSubprestack (P i)) ∧
      (∀ i j, IsAffineSubprestack (P i ∩ P j)) ∧
      ∀ x : X _⦋0⦌, IsField (pointRing π p x) → ∃ i, x ∈ P i

end DerivedGeometry
