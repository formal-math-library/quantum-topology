import Mathlib.FieldTheory.Galois.Basic

/-!
# Semilinear actions and their invariants

A monoid `G` acting on a semiring `L` by ring endomorphisms acts *semilinearly* on an `L`-module
`W` when it acts by additive maps with `g (ℓ w) = (g ℓ) (g w)`. The vectors fixed by all of `G`
form a submodule over every ring of scalars that `G` fixes; for `G = Gal(L/k)` this is the
`k`-vector space `W^G` of Galois descent.
-/

/-- A semilinear action of a monoid `G` on a module `W` over a semiring `L` on which `G` acts by
ring endomorphisms: a monoid homomorphism `act` from `G` to the additive endomorphisms of `W`
with `act g (ℓ • w) = (g • ℓ) • act g w`.

Original citation: Poonen (2017), Rational points on varieties, p.23.
See more: Conrad, Galois descent, Definitions 2.1 and 2.7; V^G just before Lemma 2.13; Lenz, G-global
homotopy theory and algebraic K-theory, arXiv:2012.12676 -/
structure SemilinearAction (G L W : Type*) [Monoid G] [Semiring L] [MulSemiringAction G L]
    [AddCommMonoid W] [Module L W] where
  act : G →* AddMonoid.End W
  map_smul (g : G) (ℓ : L) (w : W) : act g (ℓ • w) = (g • ℓ) • act g w

namespace SemilinearAction

variable {G L W : Type*} [Monoid G] [Semiring L] [MulSemiringAction G L] [AddCommMonoid W]
  [Module L W]

/-- The invariants `W^G` of a semilinear action of `G` on the `L`-module `W`: the vectors that
every element of `G` fixes, as a submodule of `W` over a commutative semiring `k` whose scalars
in `L` are fixed by `G` (for `G = Gal(L/k)`, the ground field `k`), with the addition and the
scalar multiplication of `W`.

Original citation: Poonen (2017), Rational points on varieties, p.23.
See more: Conrad, Galois descent, Definitions 2.1 and 2.7; V^G just before Lemma 2.13; Lenz, G-global
homotopy theory and algebraic K-theory, arXiv:2012.12676 -/
def invariants (k : Type*) [CommSemiring k] [Algebra k L] [SMulCommClass G k L] [Module k W]
    [IsScalarTower k L W] (ρ : SemilinearAction G L W) : Submodule k W where
  carrier := {w | ∀ g : G, ρ.act g w = w}
  add_mem' := fun hv hw g => by rw [map_add, hv g, hw g]
  zero_mem' := fun g => map_zero (ρ.act g)
  smul_mem' := fun c w hw g => by
    rw [← algebraMap_smul L c w, ρ.map_smul, hw g, Algebra.algebraMap_eq_smul_one, smul_comm,
      smul_one]

end SemilinearAction

namespace IntermediateField

variable (K E M : Type*) [Field K] [Field E] [Algebra K E] [AddCommGroup M]
  [DistribMulAction (E ≃ₐ[K] E) M]

/-- The subfield of `E` fixed by the automorphisms of `E` over `K` that act trivially on the
`Gal(E/K)`-module `M`. -/
def splittingFieldOfGaloisModule : IntermediateField K E :=
  fixedField (DistribMulAction.toAddAut (E ≃ₐ[K] E) M).ker

@[simp] lemma mem_splittingFieldOfGaloisModule_iff (x : E) :
    x ∈ splittingFieldOfGaloisModule K E M ↔
      ∀ g ∈ (DistribMulAction.toAddAut (E ≃ₐ[K] E) M).ker, g x = x :=
  mem_fixedField_iff _ x

end IntermediateField
