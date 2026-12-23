/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BorelTorus
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Hom

/-!
# Pinned groups, their based root data and the dual pinned group

A pinning of an affine algebraic group `G = Spec H` over an algebraically closed field `k` is a
Borel subgroup with a maximal torus `T` in it and a non-zero vector in the root space of every
simple root.  The based root datum of a pinned group lives on the lattice of characters of `T`
and the lattice of its cocharacters.

## Main definitions

* `HopfAlgebra.BorelTorus.simpleRoots`: the simple roots.
* `HopfAlgebra.BorelTorus.HasBasedRootDatum`: a based root datum is that of `(G, B, T)`.
* `HopfAlgebra.Pinning`: a pinning.
* `HopfAlgebra.Pinning.IsMappedBy`: an isomorphism of groups respects two pinnings and induces
  a given map of character lattices.
* `HopfAlgebra.Pinning.IsDual`: a pinned group is dual to another one.
-/

noncomputable section

universe u v

namespace HopfAlgebra

namespace BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The simple roots of `(G, B, T)`: the positive roots that are not the sum of two positive
roots.

See more: standard textbooks -/
def simpleRoots : Set X :=
  {α | α ∈ P.positiveRoots ∧ ∀ β ∈ P.positiveRoots, ∀ γ ∈ P.positiveRoots, β + γ ≠ α}

/-- Every simple root is a positive root. -/
theorem simpleRoots_subset : P.simpleRoots ⊆ P.positiveRoots := fun _ h => h.1

/-- Let `k` have characteristic zero.  The root datum `R` on `X` and `Y`, with the simple roots
given by the base `b`, is the based root datum of `(G, B, T)`: its roots are the roots of `T` in
`Lie G`, the linear form on `X` that `R` attaches to each coroot is the coroot in the sense of `T`,
and the base consists of the simple roots for `B`.  Here `X` is the character lattice of `T`, and
the perfect pairing of `R` identifies `Y` with the cocharacter lattice.

For a connected reductive `G` these are the root data of the splittings of `G` with the torus `T`,
based by the simple roots for `B`.  In positive characteristic, and over every commutative ring, use
the root datum of a splitting, `HopfAlgebra.SplitReductiveGroup`.

See more: standard textbooks
Convention: a based root datum is given up to the indexing of its roots, with `Y` identified with the cocharacters of `T` by the pairing. -/
structure HasBasedRootDatum [CharZero k] {ι : Type v} {Y : Type u} [AddCommGroup Y] (R : RootDatum ι X Y)
    (b : R.Base) : Prop where
  /-- The roots are those of `(G, T)`. -/
  range_root : Set.range R.root = P.roots
  /-- The coroots are those of `(G, T)`. -/
  isCoroot : ∀ i, P.IsCoroot (R.root i) (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom
  /-- The base is the set of simple roots for `B`. -/
  image_support : R.root '' b.support = P.simpleRoots

end BorelTorus

/-- A pinning of the affine algebraic group `G = Spec H` over the algebraically closed field `k`:
a maximal torus `T` with an identification of its character lattice with `X`, a Borel subgroup
`B` containing it, and a non-zero vector in the root space in `Lie G` of each simple root.  The
unipotent radical of `B`, which `B` determines, is recorded as well.

See more: standard textbooks
Convention: the root subgroup isomorphisms of other presentations are replaced by their differentials, the root vectors, which are extended by zero to the other characters; pinnings are defined for every affine algebraic group, the case of interest being connected reductive ones. -/
structure Pinning (k : Type u) [Field k] [IsAlgClosed k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    extends BorelTorus k H X where
  /-- The vectors attached to the simple roots, extended by zero to all characters. -/
  rootVector : X → PointDerivation k H
  /-- The vector of a character lies in its weight space, for a root the root space. -/
  rootVector_mem : ∀ α, rootVector α ∈ toBorelTorus.weightSpace α
  /-- It is non-zero exactly at the simple roots. -/
  rootVector_ne_zero_iff : ∀ α, rootVector α ≠ 0 ↔ α ∈ toBorelTorus.simpleRoots

namespace Pinning

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']

/-- The isomorphism of groups `Spec H → Spec H'` with pullback of functions `φ` carries the
pinning `P` to the pinning `P'` and induces `f : X' ≃ X` on the characters of the tori: it maps
`T` to `T'` compatibly with `f`, `B` onto `B'`, and each pinning vector to the one of the
corresponding simple root.

See more: standard textbooks
Convention: maps act on functions and characters by pullback, so `φ` and `f` go from the target of the isomorphism of groups to its source. -/
structure IsMappedBy (P : Pinning k H X) (P' : Pinning k H' X') (φ : H' ≃ₐc[k] H)
    (f : X' ≃ₗ[ℤ] X) : Prop where
  /-- `T` goes to `T'` by the map that `f` induces. -/
  torus_apply : ∀ a, P.torus (φ a) =
    AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (P'.torus a)
  /-- `B` goes onto `B'`. -/
  mem_borel : ∀ a, φ a ∈ P.borel ↔ a ∈ P'.borel
  /-- The pinning vector of each simple root goes to that of the corresponding one. -/
  rootVector_apply : ∀ α' a, PointDerivation.toForm k H (P.rootVector (f α')) (φ a) =
    PointDerivation.toForm k H' (P'.rootVector α') a

/-- The pinned group `(Spec Hd, Pd)`, whose torus has the cocharacters of the torus of `P` as
its characters, is dual to `(Spec H, P)`: some based root datum on `X` and its dual, paired by
evaluation, is that of `P`, and the one with roots and coroots exchanged is that of `Pd`.

See more: standard textbooks
Convention: cocharacters are the linear forms on the character lattice; like pinnings, duality is defined for all affine groups over one field, the case of interest being connected reductive ones. -/
def IsDual [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (P : Pinning k H X)
    (Pd : Pinning k Hd (Module.Dual ℤ X)) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (b : R.Base),
    (∀ x l, R.toLinearMap x l = l x) ∧ P.HasBasedRootDatum R b ∧
      Pd.HasBasedRootDatum R.flip b.flip

end Pinning

end HopfAlgebra
