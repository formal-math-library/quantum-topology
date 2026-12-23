import Canon.AlgebraicTopology.Quasicategory.TorsionObject
import Canon.AlgebraicGeometry.Spectral.FiniteFlat.Exact

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

namespace AddCommGrpCat.FiniteSGroup

/-- The trivial group `0`, an object of `Ab^S_fin` for every `S` (also `S = ∅`).
See more: Lurie, Elliptic Cohomology I, Definition 6.5.1.
Catalogue: ht-def-p-divisible-group-2. -/
def trivial (S : Set Nat.Primes) : FiniteSGroup.{u} S :=
  ⟨AddCommGrpCat.of PUnit, And.intro inferInstance fun p hp =>
    absurd (Nat.dvd_one.1 (by simpa only [Nat.card_unique] using hp)) p.2.ne_one⟩

/-- The vertex `M` of `N((Ab^S_fin)^op)`.
See more: Lurie, Elliptic Cohomology I, Definition 6.5.1.
Catalogue: ht-def-p-divisible-group-2. -/
abbrev vertex {S : Set Nat.Primes} (M : FiniteSGroup.{u} S) :
    (nerve (FiniteSGroup.{u} S)ᵒᵖ) _⦋0⦌ :=
  nerveEquiv.symm (op M)

end AddCommGrpCat.FiniteSGroup
