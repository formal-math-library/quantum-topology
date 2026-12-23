import Canon.QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra

namespace A604Probe

open Simplicial QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra

/-- The term `natSymmetricMonoidalQCat` has type `SSet.SymmetricMonoidalQCat`. -/
example : SSet.SymmetricMonoidalQCat.{0} := natSymmetricMonoidalQCat

/-- Non-degeneracy: two distinct vertices of `C^⊗` lie over one vertex of `N(Fin∗)`. The
commutative ∞-operad `comm` has the opposite property
(`SSet.SymmetricMonoidalQCat.comm_fibre_subsingleton`). -/
example : ∃ x y : natSymmetricMonoidalQCat.carrier.obj _⦋0⦌,
    natSymmetricMonoidalQCat.proj.app _ x = natSymmetricMonoidalQCat.proj.app _ y ∧ x ≠ y :=
  natSymmetricMonoidalQCat_unitObj_ne

end A604Probe
