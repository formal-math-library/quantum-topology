import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.SemifreeModule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The ring of functions on the singularities and the total modules of maps

An affine derived scheme is given by a semifree algebra `R`, whose differentials `Ω` are its
cotangent complex.  The classes of maps `Ω → R` of degree `-1` are the first cohomology of the
tangent complex, the classes of degree two; the ring of functions on the singularities is the
symmetric algebra that they generate over `H₀(R)`.  The total module of maps between two semifree
modules is the sum of the homology of their complex of maps over all degrees.

## Main definitions

* `DerivedGeometry.DG.DegreeTwoClass R` and `DerivedGeometry.DG.SingularityRing R`, for semifree
  algebras `R`;
* `DerivedGeometry.DG.TotalHom F G`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k]

/-- The algebra of an affine derived scheme, an object of `DGAlgebra k`, is semifree. -/
instance (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Fact (IsSemifree R.1) :=
  ⟨R.2⟩

/-- The *classes of degree two* of a semifree algebra `R`: the first cohomology `H¹(T)` of the
tangent complex of its spectrum, as homology classes of maps `Ω → R` of degree `-1` from the
differentials, which are the cotangent complex.

See more: arinkin-gaitsgory-singular-support p.33
Convention: an affine dg scheme is given by a semifree model R, asked for by the hypothesis on R; homological degrees: a map into the shift by one has degree -1; neither quasi-smoothness nor finite type is asked; k is any ring: where it does not contain ℚ, outside the source's domain, this is a default value. -/
abbrev DegreeTwoClass (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)] : Type u :=
  homHomology (differentials R) (DGModule.self R.obj) (-1)

section Instances

-- Names for the group structure, which would otherwise be written out in every statement.
variable (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)]

noncomputable instance : AddCommGroup (DegreeTwoClass R) := inferInstance

noncomputable instance : AddGroup (DegreeTwoClass R) := AddCommGroup.toAddGroup

noncomputable instance : AddCommMonoid (DegreeTwoClass R) := AddCommGroup.toAddCommMonoid

end Instances

/-- The *ring of functions on the singularities* of the spectrum of a semifree algebra `R`: the
symmetric algebra over `H₀(R)`, the functions on the classical scheme, of the classes of degree two.

See more: arinkin-gaitsgory-singular-support p.33
Convention: the algebra is not given a grading; a class of degree two lowers the homological degree of a map by two; R is a semifree model, not asked to be quasi-smooth or of finite type, and k any ring, as for the classes. -/
abbrev SingularityRing (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)] : Type u :=
  SymmetricAlgebra (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R)

variable {R : CommDGAlgCat.{u} k} (F G : SemifreeModule R.obj)

/-- The total module of maps: the sum over all degrees of the homology groups of the complex of
maps between two semifree modules. In the source these are coherent sheaves on a quasi-smooth affine
dg scheme over a field of characteristic zero; here `F` and `G` may be any semifree modules over any
commutative dg algebra, over any ring `k`.

See more: arinkin-gaitsgory-singular-support p.34
Convention: homological degree n is the group of maps into the shift by -n in cohomological notation. -/
abbrev TotalHom : Type u :=
  ⨁ n : ℤ, homHomology F.toDGModule G.toDGModule n

end DerivedGeometry.DG
