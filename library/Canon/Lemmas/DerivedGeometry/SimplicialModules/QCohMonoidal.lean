import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# `QC(Y)` is symmetric monoidal

If modules over simplicial algebras form a coCartesian family of symmetric monoidal
infinity-categories, then so is the pointwise tensor product of quasi-coherent sheaves.

## Main definitions

* `DerivedGeometry.Prestack.qcMonoidal`: the symmetric monoidal infinity-category `QC(Y)`.

## Main results

* `DerivedGeometry.Prestack.isSymmetricMonoidal_qcProj`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- `QC(Y)` is a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_qcProj (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (Y : Prestack k) : IsSymmetricMonoidal (qcProj Y) :=
  hq.isSymmetricMonoidal_sections (simplicialPointsOf.algebra Y)

/-- `QC(Y)`, bundled as a symmetric monoidal infinity-category. -/
noncomputable abbrev qcMonoidal (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, qcProj Y, isSymmetricMonoidal_qcProj hq Y⟩

end DerivedGeometry.Prestack
