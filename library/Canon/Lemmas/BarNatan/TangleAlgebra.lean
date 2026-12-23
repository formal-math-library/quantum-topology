/-
The oriented planar algebra of oriented tangles: construction.
-/
import Canon.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.TangleActAssoc
import Canon.Lemmas.BarNatan.TangleActRadial
import Canon.Lemmas.BarNatan.TangleMove

/-!
# The planar algebra of oriented tangles: construction

The oriented tangles form an oriented planar algebra: an oriented planar arc diagram sends
oriented tangles, one for every hole, to the oriented tangle drawn by a result of placing chosen
diagrams of the tangles into the holes of a chosen record of the diagram.  The tangle obtained
does not depend on the choices.

## Main definitions

* `BarNatan.OrientedTangle.place`: the oriented tangle obtained by placing oriented tangles into
  the holes of an oriented planar arc diagram.
* `BarNatan.OrientedTangle.planarAlgebra`: the oriented planar algebra of oriented tangles.

## Main results

* `BarNatan.OrientedTangle.place_mk`: the operation on the tangles drawn by given diagrams, for a
  given record of the planar arc diagram, is drawn by any result of placing the diagrams into
  the holes of the record.
* `BarNatan.OrientedTangle.place_radial`, `BarNatan.OrientedTangle.place_subst`: the radial
  diagrams act as identities, and the operations are associative.
* `BarNatan.OrientedTangle.isPlanarAlgebra_planarAlgebra`: the operations of `planarAlgebra` on
  the tangles drawn by given diagrams.
* `BarNatan.OrientedTangle.IsPlanarAlgebra.op_eq`: oriented planar algebras on the sets of
  oriented tangles with this property have the same operations.
-/

namespace BarNatan

namespace OrientedTangle

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Every oriented tangle is drawn by its chosen diagram. -/
theorem mk_out (x : OrientedTangle s) : OrientedTangle.mk (Quot.out x) = x :=
  Quot.out_eq x

/-- Two records of one oriented tangle diagram draw the same oriented tangle. -/
theorem mk_eq_of_iso {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    OrientedTangle.mk T = OrientedTangle.mk T' :=
  Quot.sound (Or.inl h)

/-- The oriented tangle obtained by placing the oriented tangles `x i` into the holes of the
oriented planar arc diagram `D`: it is drawn by a result of placing chosen diagrams of the `x i`
into the holes of a chosen record of `D`. -/
noncomputable def place (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : ∀ i, OrientedTangle (ss i)) : OrientedTangle s :=
  OrientedTangle.mk (Classical.choose
    (OrientedPlanarArcCode.exists_isActOriented (Quot.out D) fun i => Quot.out (x i)))

/-- The tangle obtained by placing the tangles drawn by diagrams `T i` into the holes of the
oriented planar arc diagram with a record `D` is drawn by every result of placing the `T i` into
the holes of `D`: it does not depend on the record and the diagrams chosen. -/
theorem place_mk {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    place (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
      OrientedTangle.mk U :=
  mk_eq_of_isActOriented
    ((Classical.choose_spec (OrientedPlanarArcCode.exists_isActOriented
      (Quot.out (OrientedPlanarArcDiagram.mk D))
      fun i => Quot.out (OrientedTangle.mk (T i)))).of_iso
      (OrientedPlanarArcDiagram.mk_eq_mk_iff.1 (Quot.out_eq _))) h fun _ => mk_out _

/-- The radial diagrams send every oriented tangle to itself. -/
theorem place_radial (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (hD : D.toArcDiagram = ArcDiagram.radial s.length) (x : OrientedTangle s) :
    place D (fun _ => x) = x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨T, rfl⟩ := Quot.exists_rep x
  obtain ⟨U, hU⟩ := D.exists_isActOriented fun _ => T
  exact (place_mk hU).trans (mk_eq_of_iso (hU.radial hD))

/-- Placing oriented tangles into the holes of the result of placing oriented planar arc diagrams
`E i` into the holes of `D` gives the same tangle as placing into the holes of `D` the tangles
that the `E i` give. -/
theorem place_subst (D : OrientedPlanarArcDiagram (Fin d) ss s) {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcDiagram (Fin (e i)) (ts i) (ss i))
    (F : OrientedPlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s)
    (h : D.IsSubst E finSigmaFinEquiv F) (x : ∀ i j, OrientedTangle (ts i j)) :
    place F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      place D fun i => place (E i) (x i) := by
  obtain ⟨D, E', F, rfl, hE, rfl, h⟩ := h
  obtain rfl : (fun i => OrientedPlanarArcDiagram.mk (E' i)) = E := funext hE
  choose T hT using fun i j => Quot.exists_rep (x i j)
  obtain rfl : (fun i j => OrientedTangle.mk (T i j)) = x := funext fun i => funext (hT i)
  choose V hV using fun i => (E' i).exists_isActOriented (T i)
  obtain ⟨U, hU⟩ := D.exists_isActOriented V
  obtain ⟨W, hW⟩ := F.exists_isActOriented
    fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2
  have h1 : (fun i => place (OrientedPlanarArcDiagram.mk (E' i))
      fun j => OrientedTangle.mk (T i j)) = fun i => OrientedTangle.mk (V i) :=
    funext fun i => place_mk (hV i)
  exact (place_mk hW).trans ((mk_eq_of_iso (OrientedPlanarArcCode.IsActOriented.assoc h hV hU
    hW)).trans ((place_mk hU).symm.trans
      (congrArg (place (OrientedPlanarArcDiagram.mk D)) h1.symm)))

/-- The oriented planar algebra of oriented tangles: an oriented planar arc diagram `D` sends
oriented tangles `x i`, one for every hole, to the oriented tangle drawn by a result of placing
chosen diagrams of the `x i` into the holes of a chosen record of `D`. -/
noncomputable def planarAlgebra : OrientedPlanarAlgebra OrientedTangle where
  op := place
  op_radial _ := place_radial
  op_subst D _ _ := place_subst D

/-- An oriented planar algebra on the sets of oriented tangles is the oriented planar algebra
of oriented tangles iff it sends the tangles drawn by diagrams `T i` to the tangle drawn by
every result `U` of placing the `T i` into the holes of a record of the planar arc diagram, in
the sense of `BarNatan.OrientedPlanarArcCode.IsActOriented`. -/
theorem isPlanarAlgebra_iff {C : OrientedPlanarAlgebra OrientedTangle} :
    OrientedTangle.IsPlanarAlgebra C ↔
      ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
        (T : ∀ i, OrientedTangleDiagram (ss i)) (U : OrientedTangleDiagram s),
        D.IsActOriented T U →
        C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
          OrientedTangle.mk U := by
  refine ⟨fun h d ss s D T U hU => ?_, fun h d ss s D T m J ν hJ =>
    h D T _ (OrientedPlanarArcCode.isActOriented_composite hJ ν)⟩
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing T
  exact (h D T J (Fintype.equivFin (D.SeamLoop T)).symm hJ).trans
    (mk_eq_of_iso (OrientedTangleDiagram.Iso.symm (hU.iso_composite hJ _)))

/-- The oriented planar algebra of oriented tangles sends the tangles drawn by diagrams `T i`
to the tangle drawn by every result of placing the `T i` into the holes of a record of the
planar arc diagram. -/
theorem IsPlanarAlgebra.op_mk {C : OrientedPlanarAlgebra OrientedTangle}
    (h : OrientedTangle.IsPlanarAlgebra C) {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) :
    C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
      OrientedTangle.mk U :=
  isPlanarAlgebra_iff.1 h D T U hU

/-- The operations of `planarAlgebra` on the tangles drawn by given diagrams: the tangle drawn by
any record of the diagram obtained by placing the diagrams into the holes of any record of the
planar arc diagram. -/
theorem isPlanarAlgebra_planarAlgebra : OrientedTangle.IsPlanarAlgebra planarAlgebra :=
  isPlanarAlgebra_iff.2 fun _ _ _ h => place_mk h

/-- The oriented planar algebra of oriented tangles is determined by its operations on the
tangles drawn by diagrams. -/
theorem IsPlanarAlgebra.op_eq {C C' : OrientedPlanarAlgebra OrientedTangle}
    (h : OrientedTangle.IsPlanarAlgebra C) (h' : OrientedTangle.IsPlanarAlgebra C')
    (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : ∀ i, OrientedTangle (ss i)) :
    C.op D x = C'.op D x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  choose T hT using fun i => Quot.exists_rep (x i)
  obtain rfl : (fun i => OrientedTangle.mk (T i)) = x := funext hT
  obtain ⟨U, hU⟩ := D.exists_isActOriented T
  exact (h.op_mk hU).trans (h'.op_mk hU).symm

end OrientedTangle

end BarNatan
