import Canon.AlgebraicGeometry.Group.PositiveFunction

/-!
# Positive rational maps of split tori

A rational map `f : H₁ ⤏ H₂` of split algebraic tori is positive when the pullback by `f` of
every character of `H₂` is a positive rational function on `H₁`.

## Main definition

* `AlgebraicGeometry.torusOfLattice.IsPositiveRationalMap`: the rational map is positive.
-/

namespace AlgebraicGeometry.torusOfLattice

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂]

/-- A **positive rational map** `f : H₁ ⤏ H₂` of split algebraic tori: a rational map such that
for every character `χ` of `H₂` the rational function `χ ∘ f` on `H₁` is positive. Then the
pullback by `f` of a sum of characters of `H₂` is a positive rational function on `H₁`, and
the pullback `f*` carries the positive rational functions on `H₂`, the quotients of such sums,
to positive rational functions on `H₁`.

See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
Convention: the tori are `torusOfLattice Λ₁`, with `Λ₁` free, and `torusOfLattice Λ₂`; `χ ∘ f` is the rational map `f.compHom χ` to the multiplicative group, read as the rational function `coordinateAlong` on the first torus; the characters `χ` are the `latticeTorusDatum.character v`, `v ∈ Λ₂`. -/
def IsPositiveRationalMap (f : (torusOfLattice Λ₁).X.left ⤏ (torusOfLattice Λ₂).X.left) : Prop :=
  ∀ v : Λ₂, IsPositive (coordinateAlong (f.compHom (latticeTorusDatum.character v).hom.hom.left))

end AlgebraicGeometry.torusOfLattice
