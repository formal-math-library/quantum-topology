import Canon.Skein.QuantumTorus.FractionField

/-!
# Toric frames

A toric frame, in the sense of Berenstein and Zelevinsky, is a family of elements of the skew
field of fractions of a quantum torus, indexed by a lattice of integer vectors, that is carried
to the family of the generators of the quantum torus by an automorphism of the skew field and a
change of basis of the lattice. Toric frames are the quantum counterpart of the free generating
sets of a field of rational functions together with all their Laurent monomials.

## Main definitions

* `Cluster.IsToricFrame v ω M`: the map `M` from `ι → ℤ` to the skew field of fractions of the
  quantum torus of the form `ω` is a toric frame.

The tests in `Canon.Cluster.ToricFrame.Sanity` give the multiplication rule of a toric frame,
a criterion without automorphisms and examples.
-/

namespace Cluster

open Skein

/-- A map `M` from the lattice `ι → ℤ` of integer vectors to the skew field of fractions `F` of
the quantum torus of a lattice `L` with a biadditive form `ω` is a *toric frame* in `F` when
`M c = φ (X ^ (η c))` for all `c`, for some automorphism `φ` of `F` and some isomorphism of
lattices `η` from `ι → ℤ` to `L`. Here `X ^ a` stands for the generator `QuantumTorus.e v ω a`
of the quantum torus attached to the lattice vector `a`, seen in `F`, so that
`X ^ a * X ^ b = v ^ ω a b • X ^ (a + b)`. The values of a toric frame are not zero.

See more: berenstein-zelevinsky-quantum-cluster p.9
See more: berenstein-zelevinsky-quantum-cluster p.9
Convention: the ground ring is any commutative domain `R` with a unit `v` in the part of `q ^ (1 / 2)`, the source's case being `ℤ[q ^ (± 1 / 2)]`; the automorphisms are those of `F` as an `R`-algebra; `ι` is any index type, `ι → ℤ` being `ℤ ^ m` when `ι` has `m` elements, and `ω` need not be skew-symmetric. -/
def IsToricFrame {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ) {L : Type*} [AddCommGroup L]
    [UniqueSums L] (ω : L →+ L →+ ℤ) {ι : Type*}
    (M : (ι → ℤ) → QuantumTorus.FractionField R v ω) : Prop :=
  ∃ (φ : QuantumTorus.FractionField R v ω ≃ₐ[R] QuantumTorus.FractionField R v ω)
    (η : (ι → ℤ) ≃+ L),
    ∀ c, M c = φ (QuantumTorus.toFractionField v ω (QuantumTorus.e v ω (η c)))

end Cluster
