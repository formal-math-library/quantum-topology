/-
The category of cobordisms modulo the local relations, as an object of the category of
categories.
-/
import Canon.BarNatan.Cob3

/-!
# The category `Cob³/l`

For a set `B` of `k` points on the boundary circle, `BarNatan.Cob3Local k` is the category
`Cob³/l(B)`: its objects are the objects of `Cob³(B)`, the smoothings with boundary `B`, and its
morphisms are the morphisms of `Cob³(B)` made pre-additive, the formal `ℤ`-linear combinations
of cobordisms, taken modulo the local relations `S`, `T` and `4Tu`.

## Main definitions

* `BarNatan.Cob3Local k`, a category.
* `BarNatan.Cob3Local.proj k`: the functor from the pre-additive category of cobordisms that
  takes a formal combination of cobordisms modulo the local relations.

## Implementation notes

The category is `BarNatan.Cob3l k`, the quotient by `BarNatan.localRel k`, regarded as an object
of `Cat`; the three relations are stated one by one as `BarNatan.sphereRel`,
`BarNatan.torusRel` and `BarNatan.fourTubeRel`.
-/

open CategoryTheory

namespace BarNatan

/-- The category `Cob³/l(B)` for a set `B` of `k` boundary points.  Its objects are those of
`Cob³(B)`, the smoothings with boundary `B`.  Its morphisms are those of `Cob³(B)` made
pre-additive, the formal `ℤ`-linear combinations of cobordisms, taken modulo the three local
relations: (`S`) a cobordism with a closed sphere among its components is zero; (`T`) a
cobordism with a closed torus among its components is twice the cobordism without that torus;
(`4Tu`) for a cobordism with four disjoint disks in it, replacing the disks `1, 2` by a tube
plus replacing the disks `3, 4` by a tube equals replacing the disks `1, 3` plus replacing the
disks `2, 4`.

Convention: cobordisms are the un-embedded ones of `BarNatan.Cobordism`, the source's own variant (Section 11.3, p.51: abstract surfaces whose boundary lies in the cylinder; all results hold there), so the four disks of `4Tu` are any four disjoint disks; the set `B` is recorded by its number `k`.

See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.14
See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def Cob3Local (k : ℕ) : Cat.{0, 1} :=
  Cat.of (Cob3l k)

/-- The functor from the pre-additive category of cobordisms to `Cob³/l(B)`: it is the identity
on smoothings and sends a formal combination of cobordisms to its class modulo the local
relations. -/
noncomputable def Cob3Local.proj (k : ℕ) : Free ℤ (Cob3 k) ⥤ Cob3Local k :=
  CategoryTheory.Quotient.functor _

end BarNatan
