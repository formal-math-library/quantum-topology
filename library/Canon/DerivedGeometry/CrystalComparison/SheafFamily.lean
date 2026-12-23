import Canon.Lemmas.DerivedGeometry.QCohFibration

/-!
# The family of the categories of quasi-coherent sheaves on some prestacks

## Main definitions

* `DerivedGeometry.sheafFamily`: the categories `QCoh (G c)` of a functor `G` to prestacks, with
  their pullbacks and tensor products, as one simplicial set.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

/-- The total simplicial set of the family of the categories `QCoh (G c)` with their pullbacks and
tensor products: the nerve of `Cᵒᵖ` relative to the functor `c ↦ QCoh (G c)`.  The ground ring
is any commutative ring that contains the rationals, where the source has a field of characteristic
zero.

See more: lurie-htt p.213 ; gaitsgory-rozenblyum-vol1 p.196
Convention: each DG category `QCoh (G c)` is taken as its symmetric monoidal infinity-category. -/
abbrev sheafFamily {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Prestack k) : SSet.{u + 1} :=
  QCohFibration.total G

end DerivedGeometry
