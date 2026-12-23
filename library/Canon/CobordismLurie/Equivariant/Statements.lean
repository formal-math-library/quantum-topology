import Canon.CobordismLurie.Equivariant
import Canon.HigherCat.WeakEquivalence

/-!
# Equivariant maps out of free simplicial sets are homotopy invariant: statement

The homotopy type of the simplicial set of equivariant maps out of a levelwise free simplicial
set into a Kan complex depends only on the homotopy types of source and target.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat

namespace CobordismLurie

/-- **Equivariant maps out of free simplicial sets are homotopy invariant** (for Lurie, Remark
2.4.11 and Theorem 2.4.18). Let a simplicial group `G` act on `P`, freely at every level, and on
a Kan complex `Y`. The simplicial set `Map_G(P, Y)` of strictly equivariant maps is a Kan
complex. An equivariant weak equivalence of Kan complexes `Y → Y'` induces a weak equivalence
`Map_G(P, Y) → Map_G(P, Y')`. An equivariant weak equivalence `P' → P` of levelwise free
simplicial sets induces a weak equivalence `Map_G(P, Y) → Map_G(P', Y)`. In particular the
projection `EG × P → P` gives a weak equivalence from `Map_G(P, Y)` to the homotopy fixed points
of the mapping space `Map(P, Y)`.

Catalogue: qt-thm-w-bridge-equivariant-maps

First proved or stated (we believe): Standard.
See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the mapping space carries the conjugation action; weak equivalences are tested against Kan complexes of the same universe. -/
theorem equivariantHom_homotopy_invariant (G P Y : SSet.{u}) [GrpObj G] [ModObj G P]
    [ModObj G Y] [SSet.KanComplex Y] (hP : IsLevelwiseFree G P) :
    SSet.KanComplex (equivariantHom G P Y).toSSet ∧
      (∀ (Y' : SSet.{u}) [ModObj G Y'] [SSet.KanComplex Y'] (f : Y ⟶ Y') [IsModHom G f],
        IsWeakEquivalence f →
          IsWeakEquivalence (equivariantPostcompose (G := G) P f)) ∧
      (∀ (P' : SSet.{u}) [ModObj G P'], IsLevelwiseFree G P' →
        ∀ (v : P' ⟶ P) [IsModHom G v], IsWeakEquivalence v →
          IsWeakEquivalence (equivariantPrecompose (G := G) v Y)) ∧
      IsWeakEquivalence (toHomotopyFixedPointsMappingSpace G P Y) := sorry

end CobordismLurie
