import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The parts of a scheme of a given dimension

For a scheme over a ring, the open where it is smooth of relative dimension `n`. A smooth scheme is
covered by these opens, and dimensions are taken componentwise through them.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The part of dimension `n` of a scheme `X` over `k`: the open set of the points at which `X` is
smooth over `k` of relative dimension `n`, given as the union of the opens that are smooth of
relative dimension `n`. A formula that contains the dimension of `X`, such as a shift of D-modules,
is read on each part apart. For a smooth `X` over a field the part is the union of the connected
components of dimension `n`.
Convention: the points with the property of Poonen, Rational Points on Varieties, Definition 3.5.12, smooth of relative dimension `n`, are collected into one open set, for each `n` apart; the smooth locus is the union of these sets over all `n`; the base is affine.
See more: standard textbooks -/
def dimensionLocus (n : ℕ) : X.left.Opens :=
  sSup {U | SmoothOfRelativeDimension n (U.ι ≫ X.hom)}

end ClassicalLanglands
