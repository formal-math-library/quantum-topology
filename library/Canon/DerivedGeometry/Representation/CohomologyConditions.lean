import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.Representation.DerivedCategory

/-!
# Cohomological conditions on objects of the derived category of representations

An object of the derived category is presented by a complex of comodules if it is equivalent to
the image of the complex under the localisation at quasi-isomorphisms.  Conditions on the
cohomology of objects are read on the complexes that present them, quasi-isomorphic complexes
having the same cohomology.

Here `H` is any commutative bialgebra over any field.  For the functions on an affine algebraic
group its comodules are the representations of the group.

## Main definitions

* `DerivedGeometry.IsPresentedBy p l y M`: the complex `M` presents the object `y`;
* `DerivedGeometry.connectiveRepresentations p l`,
  `DerivedGeometry.coconnectiveRepresentations p l`: the halves of the standard t-structure;
* `DerivedGeometry.finiteCohomologyRepresentations p l`: finite total cohomology.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L)

/-- A complex of comodules `M` *presents* an object `y` of the derived category of representations
if `y` is equivalent there to the image of `M` under the localisation `l` at quasi-isomorphisms.

See more: standard textbooks
Convention: stated for any map `l` into a simplicial set over pointed finite sets; the source's case is the localisation at quasi-isomorphisms, and for other maps no complex presents an object. -/
def IsPresentedBy (y : (underlying p : SSet.{u + 1}) _⦋0⦌) (M : ComoduleComplex k H) : Prop :=
  IsDerivedRepresentationCategory k H p l ∧ ∃ z : (underlying p : SSet.{u + 1}) _⦋0⦌,
    z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1 ∧
      Nonempty (SSet.hoObj y ≅ SSet.hoObj z)

/-- The connective half of the standard t-structure on the derived category of representations:
the objects presented by a complex with no cohomology in positive degrees.

See more: standard textbooks
Convention: homological degrees, so the homology vanishes in negative degrees; stated for any map `l` as for presentations. -/
def connectiveRepresentations : Set ((underlying p : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ M, IsPresentedBy p l y M ∧ ∀ n : ℤ, n < 0 → M.toDGModule.HomologyVanishes n}

/-- The coconnective half of the standard t-structure on the derived category of representations:
the objects presented by a complex with no cohomology in negative degrees.

See more: standard textbooks
Convention: homological degrees, so the homology vanishes in positive degrees; stated for any map `l` as for presentations. -/
def coconnectiveRepresentations : Set ((underlying p : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ M, IsPresentedBy p l y M ∧ ∀ n : ℤ, 0 < n → M.toDGModule.HomologyVanishes n}

/-- The objects of finite total cohomology of the derived category of representations: those
presented by a complex whose cohomology is finite-dimensional in all degrees together.

See more: standard textbooks
Convention: stated for any map `l` as for presentations. -/
def finiteCohomologyRepresentations : Set ((underlying p : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ M, IsPresentedBy p l y M ∧ M.HasFiniteTotalCohomology}

end DerivedGeometry
