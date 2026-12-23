/-
The chain maps of a Reidemeister move and of its inverse are the two chain maps of one homotopy
equivalence.
-/
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.TriangleConeIdent

/-!
# The chain maps of a Reidemeister move and of its inverse

For each of the three Reidemeister moves in its local form, the entries of the chain map of the
move and the entries of the chain map of the inverse move are the two chain maps of the entries
of one homotopy equivalence between the brackets of the two sides: the morphisms `F` and `G` of
the proof of the invariance of the bracket.

## Main results

* `BarNatan.LocalStep.exists_cubeEquivData_r1`, `BarNatan.LocalStep.exists_cubeEquivData_r2`,
  `BarNatan.LocalStep.exists_cubeEquivData_r3`: the statement for the three moves.
* `BarNatan.CubeEquivData.quotient_map_bracketHom_comp`: the two chain maps of the entries of a
  homotopy equivalence between two brackets compose to the identity modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The entries of the retraction of the bracket of a diagram `L` onto the bracket of a diagram
`P` without crossings and the entries of the inclusion are the two chain maps of the entries of
a homotopy equivalence. -/
theorem LocalRetract.exists_cubeEquivData {s : List Bool} {L P : OrientedTangleDiagram s}
    [IsEmpty P.Crossing] (D : LocalRetract L P) :
    ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative P.cubeEdgeMap inferInstance
        P.numNegative, E.hom = D.toEntry ∧ E.inv = D.fromEntry := by
  let so : LinearOrder L.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder P.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact exists_cubeEquivData_of_homotopy
    (cubeComplexHom (D.comm.map_functor (Cob3l.quotient s.length))
      ((LocalRetract.isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length))
      inferInstance so L.numNegative inferInstance so' P.numNegative D.toEntry
      D.isChainMap_toEntry)
    (cubeComplexHom ((LocalRetract.isCommCube_point (P := P)).map_functor
        (Cob3l.quotient s.length))
      (D.comm.map_functor (Cob3l.quotient s.length)) inferInstance so' P.numNegative
      inferInstance so L.numNegative D.fromEntry D.isChainMap_fromEntry)
    ((Homotopy.ofEq (by rw [LocalRetract.homotopyEquiv_inv, LocalRetract.homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyInvHomId)
    ((Homotopy.ofEq (by rw [LocalRetract.homotopyEquiv_inv, LocalRetract.homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyHomInvId)
    D.toEntry (fun _ => rfl) D.fromEntry (fun _ => rfl)

/-- **The two chain maps of the first Reidemeister move**: for two oriented tangle diagrams
whose underlying diagrams are the curl `kink b` and the strand, the entries `kinkEntry b` and
`kinkEntryInv b` are the two chain maps of the entries of a homotopy equivalence between their
brackets. -/
theorem exists_cubeEquivData_kinkEntry {a c : Bool} (b : Bool) (L L' : OrientedTangleDiagram [a, c])
    (hL : L.toTangleDiagram = kink b) (hL' : L'.toTangleDiagram = strand) :
    ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
        L'.numNegative, HEq E.hom (kinkEntry b) ∧ HEq E.inv (kinkEntryInv b) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D, h, h'⟩ := exists_localRetract_kink b L L' hL hL'
  obtain ⟨E, hE, hE'⟩ := D.exists_cubeEquivData
  exact ⟨E, hE ▸ h, hE' ▸ h'⟩

/-- **The two chain maps of the second Reidemeister move**: for two oriented tangle diagrams
whose underlying diagrams are the bigon and the parallel strands, the entries `bigonEntry` and
`bigonEntryInv` are the two chain maps of the entries of a homotopy equivalence between their
brackets. -/
theorem exists_cubeEquivData_bigonEntry {a b c d : Bool} (L L' : OrientedTangleDiagram [a, b, c, d])
    (hL : L.toTangleDiagram = bigon) (hL' : L'.toTangleDiagram = parallel) :
    ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
        L'.numNegative, HEq E.hom bigonEntry ∧ HEq E.inv bigonEntryInv := by
  have hn := OrientedTangleDiagram.numNegative_of_bigon L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero L'
    (congrArg TangleDiagram.numCrossings hL')
  have e : ((L'.numNegative : ℕ) : ℤ) - L.numNegative = -1 := by
    rw [hn, hn']
    rfl
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨CubeEquivData.ofMatReduction (e ▸ isMatReduction_bigon), HEq.rfl, HEq.rfl⟩

/-- **The two chain maps of the third Reidemeister move**: for two oriented tangle diagrams
whose underlying diagrams are the two triangles, the entries `triangleEntry h` and
`triangleEntryInv h` are the two chain maps of the entries of a homotopy equivalence between
their brackets. -/
theorem exists_cubeEquivData_triangleEntry {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
    (hL : L.toTangleDiagram = triangle h) (hL' : L'.toTangleDiagram = triangle' h) :
    ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
        L'.numNegative, HEq E.hom (triangleEntry h) ∧ HEq E.inv (triangleEntryInv h) := by
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have e0 : ((L'.numNegative : ℕ) : ℤ) - L.numNegative = 0 := by
    rw [hn]
    exact sub_self _
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  exact ⟨CubeEquivData.ofMatReduction (e0 ▸ isMatReduction_triangle h),
    heq_of_eq (triangleEntry_eq h).symm, HEq.rfl⟩

/-- **The two chain maps of the entries of a homotopy equivalence are inverse to each other
modulo homotopy.**  For the entries of a homotopy equivalence between the formal complexes of
the cubes of two tangle diagrams, the chain map with the entries `hom` between the brackets,
followed by the chain map with the entries `inv`, is the identity of the bracket of the first
diagram modulo homotopy, for all orders of the states. -/
theorem CubeEquivData.quotient_map_bracketHom_comp {s : List Bool}
    {X Y : OrientedTangleDiagram s}
    (E : CubeEquivData X.cubeEdgeMap inferInstance X.numNegative Y.cubeEdgeMap inferInstance
      Y.numNegative) (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' E.hom) ≫
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom Y X so' so E.inv) = 𝟙 _ := by
  have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
  have hY := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Y.toTangleDiagram
  obtain ⟨H⟩ := E.nonempty_homotopy (hX.map_functor (Cob3l.quotient s.length))
    (hY.map_functor (Cob3l.quotient s.length)) so so'
  exact quotient_map_bracketHom_comp_eq_id X Y so so' E.hom E.inv hX hY E.hom_comm E.inv_comm H

namespace LocalStep

/-- The entries of the first Reidemeister move and of its inverse are the two chain maps of the
entries of a homotopy equivalence between the brackets of the curl and of the strand. -/
theorem exists_cubeEquivData_r1 (b a : Bool) :
    ∃ E : CubeEquivData (OrientedTangleDiagram.kink b a).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.kink b a).numNegative
        (OrientedTangleDiagram.strand a).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.strand a).numNegative,
      E.hom = (LocalStep.r1 b a).entry ∧ E.inv = (LocalStep.r1Inv b a).entry :=
  let ⟨E, h, h'⟩ := exists_cubeEquivData_kinkEntry b (OrientedTangleDiagram.kink b a)
    (OrientedTangleDiagram.strand a) rfl rfl
  ⟨E, eq_of_heq h, eq_of_heq h'⟩

/-- The entries of the second Reidemeister move and of its inverse are the two chain maps of
the entries of a homotopy equivalence between the brackets of the bigon and of the parallel
strands. -/
theorem exists_cubeEquivData_r2 (a c : Bool) :
    ∃ E : CubeEquivData (OrientedTangleDiagram.bigon a c).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.bigon a c).numNegative
        (OrientedTangleDiagram.parallel a c).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.parallel a c).numNegative,
      E.hom = (LocalStep.r2 a c).entry ∧ E.inv = (LocalStep.r2Inv a c).entry :=
  let ⟨E, h, h'⟩ := exists_cubeEquivData_bigonEntry (OrientedTangleDiagram.bigon a c)
    (OrientedTangleDiagram.parallel a c) rfl rfl
  ⟨E, eq_of_heq h, eq_of_heq h'⟩

/-- The entries of the third Reidemeister move and of its inverse are the two chain maps of the
entries of a homotopy equivalence between the brackets of the two triangles. -/
theorem exists_cubeEquivData_r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ∃ E : CubeEquivData (OrientedTangleDiagram.triangle h a b c).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.triangle h a b c).numNegative
        (OrientedTangleDiagram.triangle' h a b c).cubeEdgeMap inferInstance
        (OrientedTangleDiagram.triangle' h a b c).numNegative,
      E.hom = (LocalStep.r3 h a b c).entry ∧ E.inv = (LocalStep.r3Inv h a b c).entry :=
  let ⟨E, h, h'⟩ := exists_cubeEquivData_triangleEntry h (OrientedTangleDiagram.triangle h a b c)
    (OrientedTangleDiagram.triangle' h a b c) rfl rfl
  ⟨E, eq_of_heq h, eq_of_heq h'⟩

end LocalStep

end BarNatan
