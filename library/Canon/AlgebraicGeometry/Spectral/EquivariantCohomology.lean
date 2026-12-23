import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Topology.Algebra.PontryaginDual

universe u

open CategoryTheory Opposite Simplicial SSet

noncomputable section

/-- The Pontryagin dual `T = Hom(Λ, S¹)` of a discrete abelian group `Λ` (a lattice, `T` a
torus): continuous homomorphisms `Λ → S¹`, with the compact-open topology.
See more: Lurie, A survey of elliptic cohomology, p. 41, prose.
Catalogue: ht-not-pontryagin-dual-2. -/
abbrev AddCommGroup.dualTorus (Λ : Type u) [AddCommGroup Λ] [TopologicalSpace Λ]
    [DiscreteTopology Λ] : Type u :=
  PontryaginDual (Multiplicative Λ)

namespace AlgebraicGeometry.Spectral

variable (T : Type u) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

/-- The character lattice `X*(T) = Hom(T, S¹)`, written additively, as an object of `Lat`.
See more: Lurie, A survey of elliptic cohomology, p. 23, prose (§3.3).
Catalogue: ht-con-mt-the-derived-a-scheme-classifying-homomorphisms-from-x-t-i. -/
def characterLattice (hT : AddCommGroup.IsLattice (Additive (PontryaginDual T))) :
    AbLattice.{u} :=
  ⟨AddCommGrpCat.of (Additive (PontryaginDual T)), hT⟩

end AlgebraicGeometry.Spectral
