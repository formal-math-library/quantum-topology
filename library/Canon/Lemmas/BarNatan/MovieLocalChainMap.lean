/-
The entries of an elementary string interaction commute with the differentials.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.ReidemeisterOneEntry
import Canon.Lemmas.BarNatan.ReidemeisterThreeEntry
import Canon.Lemmas.BarNatan.ReidemeisterTwoEntry

/-!
# The entries of an elementary string interaction commute with the differentials

The entries `BarNatan.LocalStep.entry` of the chain map of an elementary string interaction in
its local form commute with the differentials of the brackets of its two sides.

* `BarNatan.LocalStep.exists_localEquiv_r1` and the following: the entries of each of the three
  Reidemeister moves, in either direction, are the entries of a homotopy equivalence of degree
  `0` between the brackets of its two sides.
* `BarNatan.LocalStep.exists_localEquiv_or_numCrossings_eq_zero`: an elementary string
  interaction is a Reidemeister move, whose entries are those of a homotopy equivalence of
  degree `0`, or its two sides have no crossing.
* `BarNatan.isChainMap_of_numCrossings_eq_zero`: between two diagrams without crossings all
  entries commute with the differentials, as the two brackets sit in one degree.
* `BarNatan.LocalStep.isChainMap_entry`: the entries of an elementary string interaction commute
  with the differentials.
-/

open CategoryTheory

namespace BarNatan

/-- Entries between two diagrams without crossings commute with the differentials: the two
brackets have one state each, in the same degree. -/
theorem isChainMap_of_numCrossings_eq_zero {s : List Bool} (X Y : OrientedTangleDiagram s)
    (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (m : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) : IsChainMap X Y m := by
  intro j a ha a' ha'
  exfalso
  have : IsEmpty (Fin X.numCrossings) := by rw [hX]; infer_instance
  have : IsEmpty (Fin Y.numCrossings) := by rw [hY]; infer_instance
  have h1 : ((cubeHeight a : ℕ) : ℤ) = j + X.numNegative := (Finset.mem_filter.1 ha).2
  have h2 : ((cubeHeight a' : ℕ) : ℤ) = j + 1 + Y.numNegative := (Finset.mem_filter.1 ha').2
  have e1 : cubeHeight a = 0 := by
    unfold cubeHeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  have e2 : cubeHeight a' = 0 := by
    unfold cubeHeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  have e3 : X.numNegative = 0 := by
    unfold OrientedTangleDiagram.numNegative
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  have e4 : Y.numNegative = 0 := by
    unfold OrientedTangleDiagram.numNegative
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  push_cast at h1 h2
  omega

namespace LocalStep

/-- The entries of the first Reidemeister move are those of a homotopy equivalence of degree
`0` from the bracket of the curl to the bracket of the strand. -/
theorem exists_localEquiv_r1 (b a : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.kink b a) (OrientedTangleDiagram.strand a),
      E.entry = (LocalStep.r1 b a).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_kink b (OrientedTangleDiagram.kink b a)
    (OrientedTangleDiagram.strand a) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- The entries of the inverse of the first Reidemeister move are those of a homotopy
equivalence of degree `0` from the bracket of the strand to the bracket of the curl. -/
theorem exists_localEquiv_r1Inv (b a : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.strand a) (OrientedTangleDiagram.kink b a),
      E.entry = (LocalStep.r1Inv b a).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_kink_inv b (OrientedTangleDiagram.kink b a)
    (OrientedTangleDiagram.strand a) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- The entries of the second Reidemeister move are those of a homotopy equivalence of degree
`0` from the bracket of the bigon to the bracket of the parallel strands. -/
theorem exists_localEquiv_r2 (a c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.bigon a c) (OrientedTangleDiagram.parallel a c),
      E.entry = (LocalStep.r2 a c).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_bigon (OrientedTangleDiagram.bigon a c)
    (OrientedTangleDiagram.parallel a c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- The entries of the inverse of the second Reidemeister move are those of a homotopy
equivalence of degree `0` from the bracket of the parallel strands to the bracket of the
bigon. -/
theorem exists_localEquiv_r2Inv (a c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.parallel a c) (OrientedTangleDiagram.bigon a c),
      E.entry = (LocalStep.r2Inv a c).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_bigon_inv (OrientedTangleDiagram.bigon a c)
    (OrientedTangleDiagram.parallel a c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- The entries of the third Reidemeister move are those of a homotopy equivalence of degree
`0` between the brackets of the two triangles. -/
theorem exists_localEquiv_r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.triangle h a b c)
        (OrientedTangleDiagram.triangle' h a b c),
      E.entry = (LocalStep.r3 h a b c).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_triangle h (OrientedTangleDiagram.triangle h a b c)
    (OrientedTangleDiagram.triangle' h a b c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- The entries of the inverse of the third Reidemeister move are those of a homotopy
equivalence of degree `0` between the brackets of the two triangles. -/
theorem exists_localEquiv_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.triangle' h a b c)
        (OrientedTangleDiagram.triangle h a b c),
      E.entry = (LocalStep.r3Inv h a b c).entry :=
  let ⟨E, hE⟩ := exists_localEquiv_triangle_inv h (OrientedTangleDiagram.triangle h a b c)
    (OrientedTangleDiagram.triangle' h a b c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- **An elementary string interaction is a Reidemeister move, with the entries of a homotopy
equivalence of degree `0` between the brackets of its two sides, or its two sides have no
crossing**, as for a birth, a death and a saddle. -/
theorem exists_localEquiv_or_numCrossings_eq_zero : ∀ {s : List Bool}
    {L L' : OrientedTangleDiagram s} (σ : LocalStep L L'),
    (∃ E : LocalEquiv L L', E.entry = σ.entry) ∨ (L.numCrossings = 0 ∧ L'.numCrossings = 0)
  | _, _, _, .r1 b a => Or.inl (exists_localEquiv_r1 b a)
  | _, _, _, .r1Inv b a => Or.inl (exists_localEquiv_r1Inv b a)
  | _, _, _, .r2 a c => Or.inl (exists_localEquiv_r2 a c)
  | _, _, _, .r2Inv a c => Or.inl (exists_localEquiv_r2Inv a c)
  | _, _, _, .r3 h a b c => Or.inl (exists_localEquiv_r3 h a b c)
  | _, _, _, .r3Inv h a b c => Or.inl (exists_localEquiv_r3Inv h a b c)
  | _, _, _, .birth _ => Or.inr ⟨rfl, rfl⟩
  | _, _, _, .death _ => Or.inr ⟨rfl, rfl⟩
  | _, _, _, .saddle _ => Or.inr ⟨rfl, rfl⟩

/-- The entries of the chain map of an elementary string interaction commute with the
differentials of the brackets of its two sides. -/
theorem isChainMap_entry {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L') :
    IsChainMap L L' σ.entry := by
  rcases σ.exists_localEquiv_or_numCrossings_eq_zero with ⟨E, hE⟩ | ⟨h, h'⟩
  · exact hE ▸ E.comm
  · exact isChainMap_of_numCrossings_eq_zero _ _ h h' _

end LocalStep

end BarNatan
