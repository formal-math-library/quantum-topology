import Canon.AlgebraicGeometry.Prestack.SeparatedScheme

/-!
# Finiteness conditions on derived schemes

A derived scheme is coconnective up to a degree if the algebras of its affine opens have no homotopy
above it.  A map of prestacks is schematic and quasi-compact if finitely many affine opens cover its
base change to each affine scheme.

## Main definitions

* `ComplementaryLemmas.DerivedScheme.IsCoconnective n Z`: `Z` is an `n`-coconnective scheme.
* `ComplementaryLemmas.DerivedScheme.IsEventuallyCoconnective Z`: `Z` is one for some `n`.
* `ComplementaryLemmas.DerivedScheme.IsSchematicQuasiCompact f`: `f` is schematic and quasi-compact.
-/

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- A scheme is *`n`-coconnective* if the algebras of its affine opens are `n`-truncated: their
homotopy groups above degree `n` vanish.

See more: gaitsgory-rozenblyum-vol1 p.162
Convention: the source asks that the scheme be n-coconnective as a stack, and proves that this is the condition on affine opens given here (Proposition 3.3.8). -/
def IsCoconnective (n : ℕ) (Z : Prestack k) : Prop :=
  IsScheme Z ∧ ∀ y : Z.points _⦋0⦌, IsAffineOpenPoint Z y →
    animatedAlgebras.IsTruncated n (Z.proj.app _ y)

/-- A scheme is *eventually coconnective* if it is `n`-coconnective for some `n`.

See more: gaitsgory-rozenblyum-vol1 p.154
Convention: the source defines this for stacks; here it is stated for schemes, which are stacks. -/
def IsEventuallyCoconnective (Z : Prestack k) : Prop :=
  ∃ n, IsCoconnective n Z

/-- A map of prestacks is *schematic and quasi-compact* if its base change to every affine scheme
is a quasi-compact scheme.

See more: gaitsgory-rozenblyum-vol1 p.179 -/
def IsSchematicQuasiCompact (f : Y ⟶ Z) : Prop :=
  ∀ x : Z.points _⦋0⦌, IsQuasiCompact (baseChange f x)

end ComplementaryLemmas.DerivedScheme
