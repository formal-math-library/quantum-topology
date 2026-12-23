import Canon.AlgebraicGeometry.AbelianVariety.Albanese
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.OpenSubgroup

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- An abelian subvariety `i : B ⟶ A` of an abelian variety `A` over `k` (a homomorphism of group
schemes that is a closed immersion) is a direct factor of `A` if there is an abelian subvariety
`j : C ⟶ A` such that the sum map `B × C → A, (b, c) ↦ b + c`, i.e. `(i ⊗ j) ≫ μ`, is an
isomorphism. Both `0` and `A` are direct factors of `A`.
Original citation: Milne (2008), Abelian Varieties, §15.
See more: Poonen, Lectures on rational points on curves, Warning 4.1.9.
Catalogue: nt-def-direct-factor. -/
structure IsDirectFactor {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [IsAbelianVariety A]
    [IsAbelianVariety B] (i : B ⟶ A) : Prop where
  /-- `B ⟶ A` is a homomorphism of group schemes. -/
  isMonHom : IsMonHom i
  /-- `B ⟶ A` is a closed immersion, so `B` is an abelian subvariety of `A`. -/
  isClosedImmersion : IsClosedImmersion i.left
  /-- Some abelian subvariety `C ⟶ A` makes the sum map `B × C → A` an isomorphism. -/
  exists_isIso_add : ∃ (C : Over (Spec (.of k))) (_ : GrpObj C), IsAbelianVariety C ∧
    ∃ j : C ⟶ A, IsMonHom j ∧ IsClosedImmersion j.left ∧ IsIso ((i ⊗ₘ j) ≫ μ[A])

/-- Two direct factors `i : B ⟶ A` and `i' : B' ⟶ A` of an abelian variety `A` are isomorphic if
there is an automorphism `α` of `A` (of abelian varieties: an isomorphism that is a homomorphism)
with `α(B) = B'`, i.e. an isomorphism `e : B ≅ B'` with `i ≫ α = e ≫ i'`.
Original citation: Milne (2008), Abelian Varieties, §15.
See more: Poonen, Lectures on rational points on curves, Warning 4.1.9.
Catalogue: nt-def-direct-factor. -/
structure IsomorphicDirectFactors {A B B' : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [GrpObj B'] [IsAbelianVariety A] [IsAbelianVariety B] [IsAbelianVariety B'] (i : B ⟶ A)
    (i' : B' ⟶ A) : Prop where
  /-- `B` is a direct factor of `A`. -/
  isDirectFactor_left : IsDirectFactor i
  /-- `B'` is a direct factor of `A`. -/
  isDirectFactor_right : IsDirectFactor i'
  /-- An automorphism `α` of `A` carries the subobject `B` onto the subobject `B'`. -/
  exists_aut : ∃ (α : A ≅ A) (e : B ≅ B'), IsMonHom α.hom ∧ i ≫ α.hom = e.hom ≫ i'

end AlgebraicGeometry

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [Module k V]

/-- The universal norms `N_G M = ⋂_U N_{G/U}(M^U)` of a representation `ρ` of a topological group
`G` on `M`, the intersection running over the open normal subgroups `U` of finite index, where
`N_{G/U} : M^U → M^G` is the norm `m ↦ Σ_{gU ∈ G/U} g m` of the finite group `G/U` acting on the
`U`-invariants. For finite discrete `G` it is `N_G(M)` (take `U = 1`); for a profinite `G` and a
finite discrete module whose order divides the supernatural order of `G` it is `0`.
See more: tate-bsd-bourbaki, §2, prose (notation below (2.1)).
Catalogue: nt-not-reduced-0-dimensional-galois-cohomology-group. -/
noncomputable def universalNorms (ρ : Representation k G V) : Submodule k V :=
  ⨅ (U : OpenNormalSubgroup G) (_ : Fintype (G ⧸ U.toSubgroup)),
    (LinearMap.range (Representation.norm (ρ.quotientToInvariants U.toSubgroup))).map
      (invariants (ρ.comp U.toSubgroup.subtype)).subtype

/-- Tate's reduced (modified) zeroth cohomology `H⁰_r(G, M) = M^G / N_G M` of a representation
`ρ` of a topological group `G` on `M`: the invariants modulo the universal norms
`Representation.universalNorms`. For `G = Gal(K_S/K)` and a finite Galois module `M` this is
`H⁰_r(K_S, M)` (Tate's earlier `H⁰_m`); for a finite discrete group it is Tate's `Ĥ⁰(G, M)`.
See more: tate-bsd-bourbaki, §2, prose (notation below (2.1)).
Catalogue: nt-not-reduced-0-dimensional-galois-cohomology-group. -/
abbrev reducedZerothCohomology (ρ : Representation k G V) : Type _ :=
  invariants ρ ⧸ (universalNorms ρ).comap (invariants ρ).subtype

end Representation
