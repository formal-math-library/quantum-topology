/-
Complex algebraic varieties with the classical topology.
-/
import Canon.AffineVariety.AlgebraicSet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Complex algebraic varieties

A complex algebraic variety is a set of points with the Zariski topology and the sheaf of regular
functions.  Finitely many affine varieties cover it, and it is separated.  Its points also have the
classical topology, the one of `ℂ^n` in the affine charts.

## Main definitions

* `FurtherNotions.ComplexVariety M`: the complex algebraic varieties with the points `M`, a space with
  the classical topology.
* `FurtherNotions.ComplexVariety.IsRegularMap Y X ε`: the map `ε` from the variety `Y` to the one-point
  compactification of the variety `X` is regular.
-/

open MvPolynomial Topology TopologicalSpace

namespace FurtherNotions

variable {M N : Type}

/-- A **space with functions** on the set `M`: a topology and a sheaf of complex functions. -/
abbrev SpaceWithFunctions (M : Type) : Type :=
  Σ t : TopologicalSpace M, TopCat.LocalPredicate fun _ : @TopCat.of M t => ℂ

/-- The map `f` is an **affine chart** on the set `U`, an isomorphism of `U` with an algebraic
subset of `ℂ^n`.  In the classical topology `U` is open and `f` is a homeomorphism of `U` with its
image.  A subset `T` of `U` is open in the Zariski topology, that of `O`, when `f` maps the rest of
`U` to an algebraic set.  The functions of the sheaf on `T` are those that near every point are
quotients of two polynomials in the coordinates `f`. -/
def IsAffineChart [TopologicalSpace M] (O : SpaceWithFunctions M) (U : Set M) {n : ℕ}
    (f : M → Fin n → ℂ) : Prop :=
  IsOpen U ∧ IsEmbedding (U.domRestrict f) ∧
    (∀ T ⊆ U, IsOpen[O.1] T ↔ AffineVariety.IsAlgebraicSet (f '' (U \ T))) ∧
    ∀ (T : @Opens M O.1) (z : T → ℂ), (T : Set M) ⊆ U →
      (O.2.pred z ↔ ∀ x : T, ∃ P Q : MvPolynomial (Fin n) ℂ, eval (f x) Q ≠ 0 ∧
        ∀ y : T, eval (f y) Q ≠ 0 → z y = eval (f y) P / eval (f y) Q)

/-- A **complex algebraic variety** with the points `M`, a space with the classical topology: the
Zariski topology and the sheaf of regular functions are given, finitely many affine charts cover the
variety, and it is separated: the diagonal is Zariski closed in the product of two charts. These are
the complex points of the reduced separated schemes of finite type over `ℂ`, with the morphisms of
schemes as regular maps (`FurtherNotions.ComplexVariety.exists_scheme_of_complexVariety`,
`FurtherNotions.ComplexVariety.existsUnique_schemeIso`,
`FurtherNotions.ComplexVariety.isRegularMap_ofScheme_iff_existsUnique`).

See more: standard textbooks
Convention: the ground field is `ℂ`, and the points come with the classical topology, which the charts determine. Varieties are reduced and separated; they may be empty, reducible or of several dimensions. -/
structure ComplexVariety (M : Type) [TopologicalSpace M] : Type where
  /-- The Zariski topology and the sheaf of regular functions. -/
  regular : SpaceWithFunctions M
  exists_cover : ∃ C : Set (Set M), C.Finite ∧ ⋃₀ C = Set.univ ∧
    ∀ U ∈ C, ∃ (n : ℕ) (f : M → Fin n → ℂ), IsAffineChart regular U f
  isSeparated : ∀ {n n' : ℕ} {U U' : Set M} {f : M → Fin n → ℂ} {f' : M → Fin n' → ℂ},
    IsAffineChart regular U f → IsAffineChart regular U' f' →
      AffineVariety.IsAlgebraicSet ((fun x => Sum.elim (f x) (f' x)) '' (U ∩ U'))

variable [TopologicalSpace M] [TopologicalSpace N]

/-- The map `ε` of the variety `Y` to the one-point compactification of the variety `X` is
**regular**: on the points that do not go to infinity it is a morphism of varieties.  So Zariski
open sets of `X` have Zariski open inverse images, to which regular functions pull back. -/
def ComplexVariety.IsRegularMap (Y : ComplexVariety N) (X : ComplexVariety M)
    (ε : N → OnePoint M) : Prop :=
  ∀ (T : @Opens M X.regular.1) (z : T → ℂ), X.regular.2.pred z →
    ∃ (T' : @Opens N Y.regular.1) (w : T' → ℂ), Y.regular.2.pred w ∧
      (T' : Set N) = ε ⁻¹' (OnePoint.some '' T) ∧ ∀ (y : T') (x : T), ε y = x.1 → w y = z x

end FurtherNotions
