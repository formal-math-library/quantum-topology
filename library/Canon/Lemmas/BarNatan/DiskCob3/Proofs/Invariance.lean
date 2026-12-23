/-
The invariance theorem for the Khovanov bracket with embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.BracketMorphism
import Canon.Lemmas.BarNatan.Proofs.LocalMoves

/-!
# Invariance of the Khovanov bracket with embedded cobordisms

Bar-Natan's invariance theorem and his theorem on planar algebras (*Khovanov's homology for tangles
and cobordisms*, Theorems 1 and 2) over the categories `Cob³/l(B)` of cobordisms that are embedded
in the cylinder over the disc.

## Main results

* `BarNatan.nonempty_diskBracket_iso_of_rMove`: the isomorphism class of the Khovanov bracket,
  regarded as a formal complex up to homotopy, is an invariant of oriented tangles.
* `BarNatan.exists_planarAlgebra_diskKob`: the formal complexes form a planar algebra, and the
  Khovanov bracket is a morphism of planar algebras.
-/

open CategoryTheory

namespace BarNatan

/-- **The invariance theorem for the Khovanov bracket.**  Let `T` be an oriented tangle diagram in a
disc, with ends prescribed by the string `s`.  Its Khovanov bracket is a formal complex of
smoothings in the unit disc and of cobordisms that are embedded in the cylinder over it.  Regard it,
modulo the local relations, as an object of the category `Kob/h` of formal complexes up to homotopy.
Then:

1. the brackets of `T` for two listings `so`, `so'` of the states are isomorphic in `Kob/h`;
2. the brackets of `T` for two orders `lo`, `lo'` of the crossings are isomorphic in `Kob/h`;
3. if the oriented tangle diagram `T'` arises from `T` by a Reidemeister move inside the disc, then
   the brackets of `T` and `T'` are isomorphic in `Kob/h`, for all drawings and orders;
4. hence the brackets of any two diagrams of one oriented tangle are isomorphic in `Kob/h`, for all
   drawings and orders.

Route: the source's proof, in Sections 4.3 and 5.  The bracket modulo the local relations is the
complex of a cube (`BarNatan.toDiskKob_obj_diskBracket`), and it depends neither on the drawing nor
on the orders (`BarNatan.TangleDiagram.Drawing.nonempty_komH_iso`).  In each local move one
smoothing has a circle that runs through all crossings; the saddles at this circle, its birth and
its death satisfy four equations, two by isotopy and the others by the relations S and 4Tu
(`BarNatan.ArcPicture.exists_cubeCircle`), and these give the homotopy equivalences
(`BarNatan.CubeCircle.nonempty_homotopyEquiv_one`,
`BarNatan.CubeCircle.nonempty_homotopyEquiv_two`), for the third move with cones, as in Lemmas 4.4
and 4.5 (`BarNatan.CubeCircle.nonempty_homotopyEquiv_three`).  Moves in larger tangles: the bracket
of a composite diagram is the operation of the planar arc diagram on the brackets of the pieces
(`BarNatan.TangleDiagram.Drawing.nonempty_complex_iso_complexOp`), and the operation keeps homotopy
equivalences (`BarNatan.nonempty_homotopyEquiv_complexOperation`).  Departure: the source reads the
isotopies between surfaces off pictures; here cobordisms made of discs are isotopic when they have
the same ends (`BarNatan.DiskCob3.homMk_eq_discs`), and saddles in two pictures are compared by a
homeomorphism of the disc (`BarNatan.ArcPicture.stateCob_comp`). -/
theorem nonempty_diskBracket_iso_of_rMove {s : List Bool} (T : OrientedTangleDiagram s) :
    (∀ (P : T.Drawing) (lo : LinearOrder (Fin T.numCrossings))
      (so so' : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := DiskKobH s.length)
        ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩
        ⟨(toDiskKob s.length).obj (diskBracket T P lo so')⟩)) ∧
    (∀ (P : T.Drawing) (lo lo' : LinearOrder (Fin T.numCrossings))
      (so : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := DiskKobH s.length)
        ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩
        ⟨(toDiskKob s.length).obj (diskBracket T P lo' so)⟩)) ∧
    (∀ T' : OrientedTangleDiagram s, T.RMove T' → ∀ (P : T.Drawing) (P' : T'.Drawing)
      (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
      (lo' : LinearOrder (Fin T'.numCrossings)) (so' : LinearOrder (Fin T'.numCrossings → Bool)),
      Nonempty (Iso (C := DiskKobH s.length)
        ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩
        ⟨(toDiskKob s.length).obj (diskBracket T' P' lo' so')⟩)) ∧
    ∀ (T' : OrientedTangleDiagram s) (x : OrientedTangle s), Quot.mk _ T = x → Quot.mk _ T' = x →
      ∀ (P : T.Drawing) (P' : T'.Drawing)
      (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
      (lo' : LinearOrder (Fin T'.numCrossings)) (so' : LinearOrder (Fin T'.numCrossings → Bool)),
      Nonempty (Iso (C := DiskKobH s.length)
        ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩
        ⟨(toDiskKob s.length).obj (diskBracket T' P' lo' so')⟩) := by
  simp only [toDiskKob_obj_diskBracket]
  have hR {T T' : OrientedTangleDiagram s} (h : T.RMove T') := h.nonempty_complex_iso
    TangleDiagram.ModelMove.nonempty_homotopyEquiv_complex
  exact ⟨fun P lo so so' => P.nonempty_komH_iso (.refl T) P lo so lo so',
    fun P lo lo' so => P.nonempty_komH_iso (.refl T) P lo so lo' so,
    fun T' h => hR h, fun T' x h h' => OrientedTangle.nonempty_diskKobH_iso hR (h.trans h'.symm)⟩

/-- **`Kob` is a planar algebra and the Khovanov bracket is a morphism of planar algebras.**  The
objects of `Kob(k)` are formal complexes of smoothings in the unit disc and of cobordisms that are
embedded in the cylinder over it, taken modulo the local relations.  A planar arc diagram `D` acts
on them by `P.complexOp`, in the manner of a tensor product of complexes, where `P` is any drawing
of `D`.

1. The isomorphism classes of the objects of the categories `Kob(k)` form a planar algebra whose
   operations are induced by these.
2. The operations send complexes that are isomorphic hole by hole in the categories `Kob/h(k)` of
   complexes up to homotopy to complexes that are isomorphic in `Kob/h(k)`.  So the isomorphism
   classes of the objects of the categories `Kob/h(k)` form a planar algebra, whose operations are
   induced by the same operations.
3. There is a map from the oriented tangles to these classes which sends the tangle of every
   oriented tangle diagram `T` to the class of the Khovanov bracket of `T`, for every drawing of `T`
   and every choice of the orders used to form the bracket.  It is a morphism of oriented planar
   algebras from the oriented planar algebra `C` of oriented tangles to the planar algebra of part
   2, regarded as an oriented planar algebra `B'`.

The source speaks of complexes up to equality.  Here they are taken up to isomorphism of complexes,
for which the unit and associativity laws of a planar algebra hold.

Route: the source's proof, in Section 5.  Smoothings and cobordisms are placed into the holes of a
drawing (`BarNatan.PlanarArcDiagram.Drawing.cobOp`).  This is compatible with isotopy, so it does
not depend on the drawing (`BarNatan.PlanarArcDiagram.Drawing.nonempty_cobOp_iso`), and with the
local relations (`BarNatan.ArcPicture.killsRel_act`); the unit law is
`BarNatan.ArcPicture.IsCollared.nonempty_act_iso_eval`, the associativity law
`BarNatan.PlanarArcDiagram.IsSubst.nonempty_cobOp_iso`.  The operation on complexes is the one of
the source's equation (3); it has the same properties and keeps homotopy equivalences
(`BarNatan.nonempty_homotopyEquiv_complexOperation`), which gives parts 1 and 2
(`BarNatan.diskFunctors`).  The bracket is well defined on tangles for the reasons given at
`BarNatan.nonempty_diskBracket_iso_of_rMove`, and it is a morphism by
`BarNatan.isMorphism_diskBracket`.  Departure: the source checks this for single crossings in the
holes; here the cube of a composite diagram is compared with the cubes of any diagrams in the holes
(`BarNatan.TangleDiagram.Drawing.nonempty_complex_iso_complexOp`). -/
theorem exists_planarAlgebra_diskKob :
    (∃ A : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (DiskKob k)),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
        (Ω : ∀ i, DiskKob (ks i)),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (P.complexOp Ω)) ∧
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
      (Ω Ω' : ∀ i, DiskKob (ks i)),
        (∀ i, Nonempty (Iso (C := DiskKobH (ks i)) ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := DiskKobH k) ⟨P.complexOp Ω⟩ ⟨P.complexOp Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (DiskKobH k)),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
        (Ω : ∀ i, DiskKob (ks i)),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨P.complexOp Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s → Quotient (isIsomorphicSetoid (DiskKobH s.length)),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s) (P : T.Drawing)
          (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool)),
          Φ s (Quot.mk _ T) = Quotient.mk _ ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s => Quotient (isIsomorphicSetoid (DiskKobH s.length))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ :=
  exists_planarAlgebra_diskKob_of_rMove fun h =>
    h.nonempty_complex_iso TangleDiagram.ModelMove.nonempty_homotopyEquiv_complex

end BarNatan
