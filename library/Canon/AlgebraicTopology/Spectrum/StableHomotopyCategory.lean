/-
The stable homotopy category of spectra on an indexing set.
-/
import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Mathlib.CategoryTheory.Localization.Construction

/-!
# The stable homotopy category

The stable homotopy category of spectra on an indexing set `A` is obtained from their homotopy
category `hSA` by inverting the classes of weak equivalences, the maps that are weak homotopy
equivalences on every level.

## Main definitions

* `CoordinateFree.Spectrum.StableHomotopyCategory A`: the stable homotopy category.
* `CoordinateFree.Spectrum.toStableHomotopyCategory A`: the functor to it from `hSA`.
-/

universe u v

open CategoryTheory

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The morphisms of `hSA` that are represented by a weak equivalence of spectra. -/
def weakEquivalenceClasses (A : IndexingSet U) :
    MorphismProperty (HomotopyCategory.{u, v} A) :=
  MorphismProperty.strictMap (C := Spectrum.{u, v} A) (fun _ _ f => IsWeakEquivalence f)
    (toHomotopyCategory A)

/-- The **stable homotopy category** of spectra on an indexing set `A` of a universe `U`: the
localization of the homotopy category `hSA`, of spectra and homotopy classes of maps, at the
classes of the weak equivalences.  Its objects are those of `hSA`.

See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, before
Theorem 1.3
See more: lms-equivariant-stable p.8
See more: lms-equivariant-stable p.9
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.23.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, before
Theorem 1.3
Convention: U is any real inner product space with an indexing set A of its finite-dimensional subspaces, a universe being the case of countable dimension; spectra have homeomorphisms as adjoint structure maps; a weak equivalence is a weak homotopy equivalence at every level, at every base point. -/
abbrev StableHomotopyCategory (A : IndexingSet U) :=
  (weakEquivalenceClasses.{u, v} A).Localization

/-- The functor `hSA → ` stable homotopy category, which inverts the classes of the weak
equivalences and is universal with this property. -/
abbrev toStableHomotopyCategory (A : IndexingSet U) :
    HomotopyCategory.{u, v} A ⥤ StableHomotopyCategory.{u, v} A :=
  (weakEquivalenceClasses A).Q

end CoordinateFree.Spectrum
