import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Universally flat maps of spaces

Let `A` be a multiplicative cohomology theory. A map of spaces `f : X ⟶ Y` is *finite flat* for `A`
if `A⁰(X)` is a finite projective module over `A⁰(Y)` and `A*(X)` is the base change of `A*(Y)`, and
*universally flat* if moreover the same holds, by base change, for its homotopy fibres over the
points of `Y`. The degree is the rank of `A⁰(X)` over `A⁰(Y)`.

The homotopy fibres are the topological ones, `ContinuousMap.HomotopyFiberOver`, and the rank is
Mathlib's `Module.rankAtStalk`.

## Main definitions

* `ComplementaryLemmas.UniversalFlatness.IsFiniteFlat A f`, `IsFiniteFlatOfRank A f d`
* `ComplementaryLemmas.UniversalFlatness.IsUniversallyFlat A f`, `IsUniversallyFlatOfDegree A f d`
-/

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

open TopPair (incl)

namespace ComplementaryLemmas.UniversalFlatness

variable (A : MultiplicativeCohomologyTheory.{u})

/-- `Aⁿ(X)` is a module over the ring `A⁰(X)`, which acts by the product. -/
abbrev degreeModule (n : ℤ) (X : TopCat.{u}) : Module (A.H 0 X) (A.H n X) where
  smul a x := A.mul X (zero_add n) a x
  one_smul x := A.one_mul X (zero_add n) x
  mul_smul a b x := A.mul_assoc X (add_zero 0) (zero_add n) (zero_add n) (zero_add n) a b x
  smul_zero a := map_zero (A.mul X (zero_add n) a)
  smul_add a x y := map_add (A.mul X (zero_add n) a) x y
  add_smul a b x := congrArg (fun f => f x) (map_add (A.mul X (zero_add n)) a b)
  zero_smul x := congrArg (fun f => f x) (map_zero (A.mul X (zero_add n)))

/-- The map of a space to the point. -/
abbrev toPoint (X : TopCat.{u}) : X ⟶ TopCat.of PUnit :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The map of the point to a point of a space. -/
abbrev ofPoint (y : Y) : TopCat.of PUnit.{u + 1} ⟶ Y :=
  TopCat.ofHom (ContinuousMap.const _ y)

/-- The map to `X` of the homotopy fibre of `f` over the point `y`. -/
abbrev fiberMap (y : Y) : TopCat.of (f.hom.HomotopyFiberOver y) ⟶ X :=
  TopCat.ofHom ⟨fun p => p.1.2, by fun_prop⟩

/-- The map `A⁰(X) ⊗ Aⁿ(Y) ⟶ Aⁿ(X)`, `a ⊗ y ↦ a · f*(y)`, of a map of spaces `f : X ⟶ Y`, the
tensor product being over the ring `A⁰(Y)`. -/
def comparison (n : ℤ) :
    letI := (A.pullback f).toAlgebra
    letI := degreeModule A n Y
    A.H 0 X ⊗[A.H 0 Y] A.H n Y →+ A.H n X :=
  letI := (A.pullback f).toAlgebra
  letI := degreeModule A n Y
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => (A.mul X (zero_add n) a).comp ((incl.op ⋙ A.A n).map f.op).hom)
      fun a b => by rw [map_add]; rfl)
    fun r a y => by
      change A.mul X (zero_add n) (A.pullback f r * a) (((incl.op ⋙ A.A n).map f.op).hom y) =
        A.mul X (zero_add n) a (((incl.op ⋙ A.A n).map f.op).hom (A.mul Y (zero_add n) r y))
      rw [A.map_mul, mul_comm]
      exact A.mul_assoc X (add_zero 0) (zero_add n) (zero_add n) (zero_add n) _ _ _

/-- The map `f* : A*(Y) ⟶ A*(X)` that a map of spaces `f : X ⟶ Y` induces in the cohomology theory
`A` is *finite flat*: `A⁰(X)` is a finite projective module over the ring `A⁰(Y)`, and
`A⁰(X) ⊗ Aⁿ(Y) ⟶ Aⁿ(X)` is an isomorphism for every integer `n`.

The source defines finite flat modules over any `E∞`-ring. This is the case of the function spectrum
of `X` as a module over that of `Y`, with homotopy groups `Aⁿ(X)` and `Aⁿ(Y)`; the multiplicative
theory `A` need not come from an `E∞`-ring.

See more: lurie-ec1 p.104 -/
def IsFiniteFlat : Prop :=
  letI := (A.pullback f).toAlgebra
  Module.Projective (A.H 0 Y) (A.H 0 X) ∧ Module.Finite (A.H 0 Y) (A.H 0 X) ∧
    ∀ n : ℤ, Function.Bijective (comparison A f n)

/-- The map `f* : A*(Y) ⟶ A*(X)` is *finite flat of rank `d`*: it is finite flat, and the projective
module `A⁰(X)` has rank `d` at every prime ideal of `A⁰(Y)`.

See more: lurie-ec1 p.104 -/
def IsFiniteFlatOfRank (d : ℕ) : Prop :=
  letI := (A.pullback f).toAlgebra
  IsFiniteFlat A f ∧
    ∀ p : PrimeSpectrum (A.H 0 Y), Module.rankAtStalk (R := A.H 0 Y) (A.H 0 X) p = d

/-- The map of spaces `f : X ⟶ Y` is *universally flat* for the cohomology theory `A`: the map
`f* : A*(Y) ⟶ A*(X)` is finite flat, and for every point `y` of `Y`, with homotopy fibre `X_y`, the
square of `A*(Y)`, `A*(X)`, `A*(y)` and `A*(X_y)` is a pushout.

In the source `A` is an `E∞`-ring and the square is one of `E∞`-rings. As `A*(X)` is flat over
`A*(Y)`, that square is a pushout exactly if it is one of commutative rings in degree `0` and
`A*(X_y)` is finite flat over `A*(y)`, which is the form used here. It makes sense for every
multiplicative theory `A`.

See more: lurie-ec2 p.205 -/
def IsUniversallyFlat : Prop :=
  IsFiniteFlat A f ∧ ∀ y : Y,
    IsPushout (CommRingCat.ofHom (A.pullback f)) (CommRingCat.ofHom (A.pullback (ofPoint y)))
        (CommRingCat.ofHom (A.pullback (fiberMap f y)))
        (CommRingCat.ofHom (A.pullback (toPoint (TopCat.of (f.hom.HomotopyFiberOver y))))) ∧
      IsFiniteFlat A (toPoint (TopCat.of (f.hom.HomotopyFiberOver y)))

/-- The map of spaces `f : X ⟶ Y` is *universally flat of degree `d`* for `A`: it is universally
flat, and `f* : A*(Y) ⟶ A*(X)` has rank `d`.

See more: lurie-ec2 p.206 -/
def IsUniversallyFlatOfDegree (d : ℕ) : Prop :=
  IsUniversallyFlat A f ∧ IsFiniteFlatOfRank A f d

end ComplementaryLemmas.UniversalFlatness
