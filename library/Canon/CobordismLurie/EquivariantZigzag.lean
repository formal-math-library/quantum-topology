import Canon.CobordismLurie.Equivariant
import Canon.HigherCat.EquivariantWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Zigzags of equivariant weak equivalences of Kan complexes

A zigzag between two simplicial sets with an action of a simplicial group is a finite row of
equivariant weak equivalences, in either direction, through Kan complexes with an action. Each
of its arrows induces a map of the simplicial sets of equivariant maps out of a given source.

## Main definitions

* `CobordismLurie.EquivariantZigzag G A B`: zigzags between `A` and `B`.
* `CobordismLurie.EquivariantZigzag.InducesWeakEquivalences P z`: every arrow of `z` induces a
  weak equivalence on equivariant maps out of `P`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat

namespace CobordismLurie

/-- A zigzag of equivariant weak equivalences of Kan complexes between two simplicial sets with
an action of a simplicial group `G`: finitely many arrows, each pointing either way and each
underlying a weak homotopy equivalence, between Kan complexes with an action, the two ends
included. The zigzag without arrows joins a Kan complex to itself.

See more: standard textbooks
Convention: any finite length and any directions; weak equivalences are tested on underlying simplicial sets. -/
inductive EquivariantZigzag (G : SSet.{u}) [GrpObj G] :
    Mod SSet.{u} G → Mod SSet.{u} G → Type (u + 1)
  /-- No arrow. -/
  | refl (A : Mod SSet.{u} G) (hA : SSet.KanComplex A.X) : EquivariantZigzag G A A
  /-- An arrow that leaves `A`, followed by a zigzag. -/
  | forward {A A' B : Mod SSet.{u} G} (hA : SSet.KanComplex A.X) (f : A ⟶ A')
      (hf : IsEquivariantWeakEquivalence f) (z : EquivariantZigzag G A' B) :
      EquivariantZigzag G A B
  /-- An arrow that arrives at `A`, followed by a zigzag. -/
  | backward {A A' B : Mod SSet.{u} G} (hA : SSet.KanComplex A.X) (f : A' ⟶ A)
      (hf : IsEquivariantWeakEquivalence f) (z : EquivariantZigzag G A' B) :
      EquivariantZigzag G A B

/-- All maps that a zigzag induces on equivariant maps out of `P` are weak homotopy
equivalences: composition with each of its arrows, whichever way it points, is one. So the two
simplicial sets of equivariant maps at the ends are weakly equivalent by these maps.

See more: standard textbooks
Convention: one condition for each arrow, on composition with that arrow in its own direction. -/
def EquivariantZigzag.InducesWeakEquivalences {G : SSet.{u}} [GrpObj G] (P : SSet.{u})
    [ModObj G P] : {A B : Mod SSet.{u} G} → EquivariantZigzag G A B → Prop
  | _, _, .refl _ _ => True
  | _, _, .forward _ f _ z =>
    IsWeakEquivalence (equivariantPostcompose (G := G) P f.hom) ∧ InducesWeakEquivalences P z
  | _, _, .backward _ f _ z =>
    IsWeakEquivalence (equivariantPostcompose (G := G) P f.hom) ∧ InducesWeakEquivalences P z

end CobordismLurie
