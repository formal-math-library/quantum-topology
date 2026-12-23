/-
The invariance theorem for the Khovanov bracket of a tangle diagram.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.OrientedTangle

/-!
# Invariance of the Khovanov bracket

The statement of Bar-Natan's invariance theorem: up to isomorphism in the category of formal
complexes modulo homotopy, the Khovanov bracket of an oriented tangle diagram in a disk does not
depend on the order in which the states of equal height are listed, nor on the order of the
crossings, and it is unchanged by the Reidemeister moves, so that it depends only on the oriented
tangle.
-/

open CategoryTheory

namespace BarNatan

/-- **The invariance theorem for the Khovanov bracket.**  Let `T` be an oriented tangle diagram
in a disk whose ends are prescribed by the string `s`, and regard its bracket, a formal complex
of cobordisms, within `Kob`, that is, over the additive closure of `Cob3l s.length`, and there
as an object of the category `KomH` of formal complexes modulo homotopy.  The cobordisms of the
categories `Cob3l k` are those of `BarNatan.Cobordism`, surfaces known by their boundary and the
genera of their components: the choice of morphisms that Section 11.3 of the source describes
and for which it says that all its results hold.  Nothing is lost by it: modulo the local relations,
forgetting how a surface lies in the cylinder is an equivalence from the category of embedded
cobordisms to `Cob3l k` (`RefinedNotions.EmbeddedLocal.isEquivalence_forget`), so brackets are
isomorphic over the one exactly if they are over the other.  The theorem over embedded cobordisms,
for any pictures of the diagrams, is `RefinedNotions.nonempty_drawnBracket_iso`, and every diagram has
a picture (`RefinedNotions.nonempty_pictureOf`).  Then:

1. the brackets of `T` formed with two listings `so`, `so'` of the states are isomorphic in
   `KomH`;
2. the brackets of `T` formed with two orders `lo`, `lo'` of the crossings are isomorphic in
   `KomH`;
3. if the oriented tangle diagram `T'` arises from `T` by one Reidemeister move performed inside
   the disk, then the brackets of `T` and of `T'`, for any choice of the orders, are isomorphic
   in `KomH`;
4. hence, if the oriented tangle diagrams `T` and `T'` represent the same oriented tangle, then
   their brackets, for any choice of the orders, are isomorphic in `KomH`.

Convention: the bracket is formed with auxiliary orders of the crossings and of the states, over which all four parts quantify.

Catalogue: qt-thm-invariance-of-bar-natan-s-khovanov-s-tangle-complex -/
theorem nonempty_bracket_iso_of_rMove {s : List Bool} (T : OrientedTangleDiagram s) :
    (∀ (lo : LinearOrder (Fin T.numCrossings)) (so so' : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
        ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
        ⟨(toKob s.length).obj (khovanovBracket T lo so')⟩)) ∧
    (∀ (lo lo' : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
        ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
        ⟨(toKob s.length).obj (khovanovBracket T lo' so)⟩)) ∧
    (∀ T' : OrientedTangleDiagram s, T.RMove T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
          ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
          ⟨(toKob s.length).obj (khovanovBracket T' lo' so')⟩)) ∧
    ∀ (T' : OrientedTangleDiagram s) (x : OrientedTangle s),
      Quot.mk _ T = x → Quot.mk _ T' = x →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
          ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
          ⟨(toKob s.length).obj (khovanovBracket T' lo' so')⟩) :=
  sorry

end BarNatan
