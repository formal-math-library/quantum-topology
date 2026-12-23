import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSheaves
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.Proofs.StructureSheafNotCompact
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect

/-!
# An imperfect stack

`Spec k` is perfect over every commutative ring `k`.  The completion of `Spec k` along `c = 0` is
a derived stack with affine diagonal and is not perfect, unless some power of `c` is a multiple of
the next: its structure sheaf is dualisable and not compact (Ben-Zvi, Francis and Nadler,
Section 3).

## Main results

* `DerivedGeometry.FurtherTheory.not_isPerfectQC_nilpotentLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry.Prestack FurtherNotions

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- **The completion of `Spec k` along `c = 0` is not perfect**, unless some power of `c` is a
multiple of the next. -/
theorem not_isPerfectQC_nilpotentLocus (c : k)
    (hc : ∀ N : ℕ, c ^ N ∉ Ideal.span {c ^ (N + 1)}) : ¬ IsPerfectQC (nilpotentLocus c) := by
  intro h
  let C := Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) (nilpotentLocus c)
  exact not_isCardinalCompact_structureSheaf c hc ((isCardinalCompact_iff_isDualisable h _).2
    (Operators.isDualisable_of_isUnitObject (C := C)
      ((SimplicialModuleTuple.isUnitVertex_freeSheaves (nilpotentLocus c)).isUnitObject _)))

end DerivedGeometry.FurtherTheory

end
