/-
Invariance of the bracket of a drawn tangle diagram.
-/
import Canon.BarNatan.Bracket.Proofs
import Canon.Lemmas.BarNatan.ArcDrawing.DrawnBracket
import Canon.Lemmas.BarNatan.ArcDrawing.Regions
import Canon.Lemmas.BarNatan.EmbeddedLocal.Equivalence

/-!
# Invariance of the Khovanov bracket with embedded cobordisms

The bracket of a tangle diagram that is drawn in the disc is a formal complex of curves in the disc
and of surfaces in the cylinder.  Up to isomorphism modulo homotopy it depends only on the oriented
tangle and on its end points.

## Main results

* `RefinedNotions.nonempty_drawnBracket_iso`: the invariance theorem for drawn diagrams.
-/

open CategoryTheory Set BarNatan

namespace RefinedNotions

/-- If two drawn tangle diagrams with the same end points represent the same oriented tangle, then
their brackets are isomorphic modulo homotopy, whatever the orders of the crossings and of the
states. -/
theorem nonempty_drawnBracket_iso_of_eq {s : List Bool} {T T' : OrientedTangleDiagram s}
    {p : Fin s.length → ℂ} (h : (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T')
    (P : TanglePicture T p) (P' : TanglePicture T' p) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range p)))) ⟨drawnBracket T P lo so⟩
      ⟨drawnBracket T' P' lo' so'⟩) := by
  have hp := P.strictMono_arg
  have : (EmbeddedCob3l.forget hp rfl).IsEquivalence :=
    EmbeddedLocal.isEquivalence_forget hp rfl P.norm_mark
  obtain ⟨a⟩ := nonempty_komMapMat_drawnBracket_iso hp T P lo so
  obtain ⟨b⟩ := nonempty_komMapMat_drawnBracket_iso hp T' P' lo' so'
  obtain ⟨c⟩ := (nonempty_bracket_iso_of_rMove_proved T).2.2.2 T' _ h rfl lo so lo' so'
  exact (nonempty_komH_iso_iff_komMapMat (EmbeddedCob3l.forget hp rfl)).2
    ⟨(KomH.quotient _).mapIso a ≪≫ c ≪≫ (KomH.quotient _).mapIso b.symm⟩

/-- **The invariance theorem for drawn diagrams.**  Let `T` be an oriented tangle diagram that is
drawn in the disc with the end points `p`.  Its bracket is a formal complex over the category
`Cob³/l(∂T)` of the curves in the disc with these end points and of the surfaces in the cylinder,
modulo the local relations.  In each part the two brackets may be formed from different pictures.

1. The brackets of `T` formed with two listings `so`, `so'` of the states are isomorphic modulo
   homotopy.
2. So are the brackets of `T` formed with two orders `lo`, `lo'` of the crossings.
3. If the oriented tangle diagram `T'` arises from `T` by one Reidemeister move, then the brackets
   of `T` and of `T'` are isomorphic modulo homotopy.
4. Hence so are the brackets of any two diagrams of one oriented tangle.
First proved or stated (we believe): Bar-Natan (2005), Khovanov's homology for tangles and cobordisms. -/
theorem nonempty_drawnBracket_iso {s : List Bool} (T : OrientedTangleDiagram s)
    (p : Fin s.length → ℂ) :
    (∀ (P P' : TanglePicture T p) (lo : LinearOrder (Fin T.numCrossings))
      (so so' : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range p))))
        ⟨drawnBracket T P lo so⟩ ⟨drawnBracket T P' lo so'⟩)) ∧
    (∀ (P P' : TanglePicture T p) (lo lo' : LinearOrder (Fin T.numCrossings))
      (so : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range p))))
        ⟨drawnBracket T P lo so⟩ ⟨drawnBracket T P' lo' so⟩)) ∧
    (∀ T' : OrientedTangleDiagram s, T.RMove T' →
      ∀ (P : TanglePicture T p) (P' : TanglePicture T' p)
        (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range p))))
          ⟨drawnBracket T P lo so⟩ ⟨drawnBracket T' P' lo' so'⟩)) ∧
    ∀ (T' : OrientedTangleDiagram s) (x : OrientedTangle s),
      Quot.mk _ T = x → Quot.mk _ T' = x →
      ∀ (P : TanglePicture T p) (P' : TanglePicture T' p)
        (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (EmbeddedCob3l (range p))))
          ⟨drawnBracket T P lo so⟩ ⟨drawnBracket T' P' lo' so'⟩) :=
  ⟨fun P P' lo so so' => nonempty_drawnBracket_iso_of_eq rfl P P' lo so lo so',
    fun P P' lo lo' so => nonempty_drawnBracket_iso_of_eq rfl P P' lo so lo' so,
    fun _ h => nonempty_drawnBracket_iso_of_eq (Quot.sound (Or.inr h)),
    fun _ _ h h' => nonempty_drawnBracket_iso_of_eq (h.trans h'.symm)⟩

end RefinedNotions
