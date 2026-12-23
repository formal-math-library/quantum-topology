/-
Bigraded complexes of free modules over F[v] and over F[U,V]/(UV).
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Bigraded complexes over `F[U, V] / (U V)`

The ring `F[U, V] / (U V)`, with `F` the field with two elements, carries the bigrading in which
`U` has bidegree `(-2, -1)` and `V` has bidegree `(0, 1)`.  A bigraded complex over it is given by
a homogeneous basis and a differential; setting `U` and `V` to zero gives the hat complex.

A bigraded complex over a polynomial ring in one variable of Maslov degree zero is the source's
form of the knot complex; extending scalars turns one with variable `V` into one over
`F[U, V] / (U V)`.

## Main definitions

* `BorderedKnot.UVRing`: the ring.
* `BorderedKnot.uvPiece`: the homogeneous pieces of a free module.
* `BorderedKnot.BigradedUVComplex`: a based module with a differential, with `IsComplex`,
  `homology` and its pieces `homologyPiece`, `IsHomologyIso` and `hatHomology`.
* `BorderedKnot.BigradedVComplex`: a based module with a differential over a polynomial ring in
  one variable, with `IsComplex` and `extendScalars`.
-/

namespace BorderedKnot

open MvPolynomial

set_option maxSynthPendingDepth 3

/-- The ring `F[U, V] / (U V)` over the field with two elements.  Setting `U` to zero turns it into
the polynomial ring in the variable `V` (`BorderedKnot.UVRing.exists_quotient_equiv`).

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the source's ring at this point is the polynomial ring in one variable of Alexander degree one, here `V`; `U` is the further variable of the statements, with `U V = 0`. -/
abbrev UVRing : Type :=
  MvPolynomial (Fin 2) (ZMod 2) ⧸
    Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) (ZMod 2)))

/-- The variable `U`. -/
noncomputable def UVRing.U : UVRing := Ideal.Quotient.mk _ (X 0)

/-- The variable `V`. -/
noncomputable def UVRing.V : UVRing := Ideal.Quotient.mk _ (X 1)

/-- Setting `U` and `V` to zero. -/
noncomputable def UVRing.augmentation : UVRing →+* ZMod 2 :=
  Ideal.Quotient.lift _ constantCoeff fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp

/-- The homogeneous piece of bidegree `(d, s)` of the free `F[U, V] / (U V)`-module on the
bigraded basis `G`: the span over `F` of the `U ^ a V ^ b g` with `M(g) - 2 a = d` and
`A(g) - a + b = s`. -/
noncomputable def uvPiece {G : Type*} (M : G → ℤ) (A : G → ℚ) (d : ℤ) (s : ℚ) :
    Submodule (ZMod 2) (G →₀ UVRing) :=
  Submodule.span (ZMod 2) {v | ∃ (g : G) (a b : ℕ), M g - 2 * (a : ℤ) = d ∧
    A g - (a : ℚ) + (b : ℚ) = s ∧ v = Finsupp.single g (UVRing.U ^ a * UVRing.V ^ b)}

/-- A free module over `F[U, V] / (U V)` with a finite basis, a Maslov and an Alexander grading
on the basis, and a linear differential. Every bigraded module over `F[U, V] / (U V)` with a finite
homogeneous basis and a differential of bidegree `(-1, 0)` is given by one
(`BorderedKnot.BigradedUVComplex.exists_equiv_of_basis`). Extending the scalars of the source's
complex from the polynomial ring in `V` to this ring loses nothing: setting `U` to zero gives it
back (`BorderedKnot.BigradedVComplex.onVDifferential_extendScalars`).

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the source's complex over `F[v]` with `v ^ 2` the variable of Alexander degree one, here `V`, extended to `F[U, V] / (U V)`; that the differential squares to zero and has bidegree `(-1, 0)` is `BorderedKnot.BigradedUVComplex.IsComplex`. -/
structure BigradedUVComplex : Type 1 where
  /-- The basis. -/
  Gen : Type
  /-- The basis is finite. -/
  fintype : Fintype Gen
  /-- The Maslov grading of the basis elements. -/
  maslov : Gen → ℤ
  /-- The Alexander grading of the basis elements. -/
  alexander : Gen → ℚ
  /-- The differential. -/
  differential : (Gen →₀ UVRing) →ₗ[UVRing] Gen →₀ UVRing

namespace BigradedUVComplex

variable (C : BigradedUVComplex)

instance genFintype : Fintype C.Gen := C.fintype

/-- The elements of bidegree `(d, s)`. -/
noncomputable def piece (d : ℤ) (s : ℚ) : Submodule (ZMod 2) (C.Gen →₀ UVRing) :=
  uvPiece C.maslov C.alexander d s

/-- The differential squares to zero and has bidegree `(-1, 0)`.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `U` has bidegree `(-2, -1)` and `V` has `(0, 1)`, see `BorderedKnot.uvPiece`. -/
def IsComplex : Prop :=
  C.differential ∘ₗ C.differential = 0 ∧
    ∀ d s, ∀ v ∈ C.piece d s, C.differential v ∈ C.piece (d - 1) s

/-- The homology as a module over `F[U, V] / (U V)`: the cycles modulo the boundaries among them.
Its elements of each bidegree are `BorderedKnot.BigradedUVComplex.homologyPiece`; for a complex they
make it a bigraded module, `BorderedKnot.BigradedUVComplex.IsComplex.bigradedHomology`.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: meant for complexes (`BorderedKnot.BigradedUVComplex.IsComplex`), where it is the bigraded module of the source; for other differentials, outside the source's domain, it is still the kernel modulo its meet with the image. -/
abbrev homology : Type :=
  LinearMap.ker C.differential ⧸
    (LinearMap.range C.differential).comap (LinearMap.ker C.differential).subtype

/-- The classes of bidegree `(d, s)`: those of homogeneous cycles of that bidegree. -/
noncomputable abbrev homologyPiece (d : ℤ) (s : ℚ) : AddSubgroup C.homology :=
  ((C.piece d s).toAddSubgroup.comap (LinearMap.ker C.differential).subtype.toAddMonoidHom).map
    (Submodule.mkQ _).toAddMonoidHom

/-- An isomorphism of the homologies as bigraded modules over `F[U, V] / (U V)`.

See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
def IsHomologyIso {C C' : BigradedUVComplex} (e : C.homology ≃ₗ[UVRing] C'.homology) : Prop :=
  ∀ d s, e '' C.homologyPiece d s = C'.homologyPiece d s

open Classical in
/-- The differential of `C / (U, V)`. It is the differential that the quotient by the multiples of
`U` and `V` inherits (`BorderedKnot.BigradedUVComplex.exists_quotient_equiv`).

See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
noncomputable def hatDifferential : (C.Gen →₀ ZMod 2) →ₗ[ZMod 2] C.Gen →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    (C.differential (Finsupp.single g 1)).mapRange UVRing.augmentation (map_zero _)

/-- The part of bidegree `(d, s)` of `C / (U, V)`. It is the image of the part of that bidegree in
the quotient by the multiples of `U` and `V`
(`BorderedKnot.BigradedUVComplex.exists_quotient_equiv`).

See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
noncomputable def hatPiece (d : ℤ) (s : ℚ) : Submodule (ZMod 2) (C.Gen →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {g | C.maslov g = d ∧ C.alexander g = s}

/-- The homology of `C / (U, V)` in bidegree `(d, s)`, a vector space over `F`. It is the homology
of the quotient of `C` by the multiples of `U` and `V`
(`BorderedKnot.BigradedUVComplex.exists_hatHomology_equiv`). The complex `C / (U, V)` is written on
the basis of `C`; it is the quotient of `C` by its multiples of `U` and `V`, with the induced
differential and bigrading (`BorderedKnot.BigradedUVComplex.exists_quotient_equiv`).

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: meant for complexes (`BorderedKnot.BigradedUVComplex.IsComplex`), where it is the source's homology at bidegree `(d, s)`; for other differentials, outside the source's domain, it is still the cycles of that piece modulo their meet with the image of the piece one Maslov degree higher. -/
abbrev hatHomology (d : ℤ) (s : ℚ) : Type :=
  ↥(LinearMap.ker C.hatDifferential ⊓ C.hatPiece d s) ⧸
    ((C.hatPiece (d + 1) s).map C.hatDifferential).comap
      (LinearMap.ker C.hatDifferential ⊓ C.hatPiece d s).subtype

end BigradedUVComplex

/-- The underlying based module, bigrading and matrix of a bigraded complex over a polynomial ring
in one variable: a free module over `F[v]` with a finite basis, where `v` has Maslov degree zero and
Alexander degree `w`, the bidegrees of the basis and the coefficients of the differential. For
`w = 1 / 2` the ring is the source's `F[v]`, for `w = 1` its subring of `v ^ 2`. A complex over
`F[v]` whose basis has integral Alexander gradings restricts to this subring, with the same basis
and in one way only (`BorderedKnot.BigradedVComplex.restrictToSquare_of_integral`). A bigraded
complex is a term that satisfies `BorderedKnot.BigradedVComplex.IsComplex`, and every bigraded
module over `F[v]` with a finite homogeneous basis and a differential of bidegree `(-1, 0)` is given
by one: `BorderedKnot.BigradedVComplex.exists_equiv_of_basis`. Extension of scalars to
`F[U, V] / (U V)` is the tensor product:
`BorderedKnot.BigradedVComplex.exists_baseChange_equiv_extendScalars`.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `w` is the Alexander degree of the variable, `1/2` for `v` and `1` for `U = v ^ 2`, used in the bidegree law. The structure is data only: a bigraded complex is a term with `BorderedKnot.BigradedVComplex.IsComplex`, which says that the differential squares to zero and has bidegree `(-1, 0)`. -/
structure BigradedVComplex (w : ℚ) : Type 1 where
  /-- The basis. -/
  Gen : Type
  /-- The basis is finite. -/
  fintype : Fintype Gen
  /-- The Maslov grading of the basis elements. -/
  maslov : Gen → ℤ
  /-- The Alexander grading of the basis elements. -/
  alexander : Gen → ℚ
  /-- The coefficient of a basis element in the differential of another. -/
  coefficient : Gen → Gen → Polynomial (ZMod 2)

namespace BigradedVComplex

variable {w : ℚ} (C : BigradedVComplex w)

instance genFintype : Fintype C.Gen := C.fintype

/-- The matrix of the differential squares to zero, and a term `v ^ n h` of the differential of
`g` has the bidegree of `g` lowered by `(1, 0)`. Equivalently, the differential on the free module
squares to zero, lowers the Maslov grading by one and keeps the Alexander grading
(`BorderedKnot.BigradedVComplex.isComplex_iff_differential`).

See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
def IsComplex : Prop :=
  (∀ g k, ∑ h, C.coefficient g h * C.coefficient h k = 0) ∧
    ∀ g h n, (C.coefficient g h).coeff n ≠ 0 →
      C.maslov h = C.maslov g - 1 ∧ C.alexander h + n * w = C.alexander g

end BigradedVComplex

/-- The map of `F[V]` into `F[U, V] / (U V)`. -/
noncomputable def UVRing.ofV : Polynomial (ZMod 2) →+* UVRing :=
  Polynomial.eval₂RingHom (algebraMap (ZMod 2) UVRing) UVRing.V

/-- The complex over `F[U, V] / (U V)` obtained from one over `F[V]` by extension of scalars:
the same basis and gradings, and the same matrix read in the larger ring. It is the tensor product
of `F[U, V] / (U V)` and the complex over `F[V]`, by
`BorderedKnot.BigradedVComplex.exists_baseChange_equiv_extendScalars`.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the variable of Alexander degree one is read as `V`, with its bidegree `(0, 1)` on `H'`; in the regrading `KH⁻_d(s) = H'_{d-2s}(-s)` that ends p.106 it lowers `(d, s)` by `(2, 1)`. Setting `U` to zero gives the complex over `F[V]` back. -/
noncomputable abbrev BigradedVComplex.extendScalars (C : BigradedVComplex 1) :
    BigradedUVComplex where
  Gen := C.Gen
  fintype := C.fintype
  maslov := C.maslov
  alexander := C.alexander
  differential := Finsupp.linearCombination UVRing fun g =>
    ∑ h : C.Gen, Finsupp.single h (UVRing.ofV (C.coefficient g h))

end BorderedKnot
