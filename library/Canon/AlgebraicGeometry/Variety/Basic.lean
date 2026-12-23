import Canon.AlgebraicGeometry.Variety.Nonsingular
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.RegularLocalRing.Defs
/-!
# Varieties over a field

Affine algebras, the dimension of an irreducible scheme over a field, and regular varieties.
-/

universe u

open CategoryTheory Limits

/-- An affine algebra over a field `k`: a `k`-algebra `A` of finite type that stays reduced over an
algebraic closure of `k` (`A` is geometrically reduced). Over a perfect field this is a reduced
finitely generated `k`-algebra; in general it is stronger than reducedness of `A`.

Original citation: Milne, Modular Functions and Modular Forms, p. 91.
See more: Stacks Project, Tag 05DS.
See more: Milne, Introduction to Shimura varieties, p. 35, prose, unnumbered.
See more: Clay Math.
Original citation: Milne, Abelian Varieties.
See more: Poonen, Lectures on rational points on curves.
Original citation: Milne, Lectures on Étale Cohomology, p. 4.
See more: Stacks Project, Commutative Algebra, Definition 10.43.1 and Lemma 10.44.4;
Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on rational points on
curves.
Catalogue: nt-def-affine-algebra. -/
class Algebra.IsAffineAlgebra (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.FiniteType k A, Algebra.IsGeometricallyReduced k A

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace Scheme

/-- The dimension of an irreducible `k`-scheme `f : X ⟶ Spec k`: the transcendence degree over
`k` of its function field `k(X)`, the stalk at the generic point, with `k` acting through
`k = Γ(Spec k) → Γ(X) → k(X)`.
A standard definition takes a connected variety. Here the scheme is asked to be irreducible instead: for
a connected variety with two irreducible components the rings `𝒪_X(U)` are not all domains, and
there is no single function field. Nothing else of ⸤algebraic variety⸥ is asked: any irreducible
scheme over `Spec k` is admitted, reduced or not, and the value is a cardinal. The standard definition takes the
function field as the fractions of the sections over an open affine part; this declaration takes
`X.functionField`, the stalk at the generic point, a convention of this library: that the two agree
is not shown here.

Original citation: Milne, Modular Functions and Modular Forms, p. 94.
See more: Szamuely, Lectures on linear algebraic groups, Definition 13.1; Stacks Project, Tag 0A21.
Catalogue: nt-def-dimension-of-a-variety. -/
noncomputable def dimension (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] : Cardinal.{u} :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  Algebra.trdeg k X.functionField

end Scheme

/-- A regular variety over a field `k`: a variety `f : X ⟶ Spec k` (a separated prevariety)
all of whose local rings `𝒪_{X,x}` are regular local rings. Nonsingular varieties are regular;
over an algebraically closed (or perfect) field the converse holds.

Original citation: Milne, Modular Functions and Modular Forms, p. 94.
See more: Szamuely, Lectures on linear algebraic groups, Definition 13.1; Stacks Project, Tag 0A21.
Catalogue: nt-def-regular-variety. -/
class IsRegularVariety (f : X ⟶ Spec (.of k)) : Prop extends IsPrevariety f, IsSeparated f where
  isRegularLocalRing_stalk (x : X) : IsRegularLocalRing (X.presheaf.stalk x)

end AlgebraicGeometry
