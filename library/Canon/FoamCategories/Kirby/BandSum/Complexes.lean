/-
Bounded complexes of colours and of their satellites, up to homotopy.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.FoamCategories.Kirby.LocalMove

/-!
# Complexes of colours and complexes of satellites

The homotopy categories of bounded complexes in which colours that are complexes live, and their
satellites.

## Main definitions

* `FoamCat.ComplexColour`: the homotopy category of bounded complexes over the annular category.
* `FoamCat.SatelliteComplex`: complexes of satellites up to homotopy.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits

/-- **The homotopy category `K(ABN)`** of bounded complexes over the annular Bar-Natan category.

See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.12
See more: hrw-kirby-color-khovanov p.20
Convention: `Kom/h(C)` at `C = ABN`, the theorem's `K(ABN)`; hrw p.69 also uses the completion `cdTL` for `C`: here summands and filtered colimits come after forming complexes (idempotents split in ind-objects, annular summands embed fully faithfully); no equivalence with complexes over `cdTL` is claimed. -/
abbrev ComplexColour (k : Type) [CommRing k] : Type 1 := BoundedHomotopyCategory (AnnularBarNatan k)

/-- Chain maps up to homotopy are the morphisms of complexes of colours. -/
instance ComplexColour.category (k : Type) [CommRing k] : Category.{0} (ComplexColour k) :=
  inferInstanceAs (Category (BoundedHomotopyCategory (AnnularBarNatan k)))

/-- The complex of a colour. -/
abbrev ComplexColour.complex {k : Type} [CommRing k] (X : ComplexColour k) :
    CochainComplex (AnnularBarNatan k) ℤ :=
  X.obj.as

/-- **Complexes of satellites**: the homotopy category of bounded complexes over formal sums of
objects of Bar-Natan's homotopy category for `n` ends, where the satellites of complexes of
colours lie.

See more: hrw-kirby-color-khovanov p.69
See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.12
Convention: `Kom/h(Mat(C))` at `C` Bar-Natan's homotopy category, where the satellites lie, so complexes of complexes, not totalised into `Kob/h`; formal sums stand for the direct sums there. Khovanov homology applied term by term gives the complexes of bigraded vector spaces of hrw p.69. -/
def SatelliteComplex (k : Type) [CommRing k] (n : ℕ) : Type 1 :=
  BoundedHomotopyCategory (Mat_ (TangleHomotopyCategory k n))

/-- Chain maps up to homotopy are the morphisms of complexes of satellites. -/
instance SatelliteComplex.category (k : Type) [CommRing k] (n : ℕ) :
    Category.{0} (SatelliteComplex k n) :=
  inferInstanceAs (Category (BoundedHomotopyCategory (Mat_ (TangleHomotopyCategory k n))))

/-- The complex of a satellite. -/
abbrev SatelliteComplex.complex {k : Type} [CommRing k] {n : ℕ} (X : SatelliteComplex k n) :
    CochainComplex (Mat_ (TangleHomotopyCategory k n)) ℤ :=
  X.obj.as

end FoamCat

end
