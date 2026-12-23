/-
The entries of the chain map of an elementary string interaction inside a diagram, written on the
wiring diagram of the planar arc diagram around it.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.WireAct

/-!
# The entries of a step of a movie on the wiring diagram

The entries `BarNatan.OrientedPlanarArcCode.actEntry` of the chain map of an elementary string
interaction inside a diagram are morphisms between the smoothings of two composite diagrams,
which only depend on the crossings, the arcs and the over strands of the composites.  This file
writes them on a tangle diagram with these crossings, arcs and over strands, for a wiring
diagram that can be drawn in the disk (`BarNatan.ArcDiagram.wireAct`), where the proofs that
they commute with the differentials take place, and shows that they are the same entries.

* `BarNatan.ArcDiagram.pieceState`, `BarNatan.ArcDiagram.SameCurve`, `BarNatan.wireActEntry`:
  the
  state of a piece, the identification of the closed curves, and the entries on the wiring
  diagram;
* `BarNatan.OrientedPlanarArcCode.sameCurve_eq`, `BarNatan.OrientedPlanarArcCode.actEntry_eq`:
  the identification and the entries between the records of the composites are these.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) {hD : D.IsDrawable}
  (P : ∀ i, TangleDiagram (ks i))

/-- The state of the piece `i` of a composite tangle diagram in a state of the whole diagram:
the `c`-th crossing of the piece `i` is the crossing of the composite diagram with the number
of the pair `(i, c)`. -/
def pieceState (s : (D.wireAct hD P).State) (i : Fin d) : (P i).State :=
  fun c => s (finSigmaFinEquiv ⟨i, c⟩)

variable (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃
  D.SubstLoop fun i => (P i).arcs)

/-- A closed curve of the smoothing of a composite diagram without ends in the state `s`, and a
closed curve of the smoothing that `D` composes from the smoothings of the pieces, are the same
curve.

* The closed arcs of the composite diagram are numbered in this order: the closed arcs of `D`,
  the closed arcs of the piece `0`, of the piece `1` and so on, and the closed curves made of
  arcs of `D` and of the pieces in the order given by `ν`; the last ones are matched with the
  composed curve through a common marked point of `D`.
* A curve through crossings is matched with the closed curve of the smoothing of a piece that
  passes through one of its darts, or with the composed curve through a marked point of `D`
  that lies, in the composite diagram, on the arc that starts at one of its darts. -/
def SameCurve (s : (D.wireAct hD P).State) : ((D.wireAct hD P).smoothing s).Loop →
    (D.smoothing fun i => (P i).smoothing (D.pieceState P s i)).Loop → Prop
  | Sum.inl n =>
    Sum.elim (fun l => (n : ℕ) = l)
      (Sum.elim
        (fun u => Sum.elim
          (fun m => (n : ℕ) =
            D.loops + (finSigmaFinEquiv (⟨u.1, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ))
          (fun _ => False) u.2)
        (fun δ => ∃ (q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)))
          (z : ArcEnd (Fin d) ks 0), (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q ∧
            Quotient.mk _ (Sum.inl z) = (ν q).1 ∧ Quotient.mk _ (Sum.inl z) = δ.1))
  | Sum.inr (Sum.inl u) => u.2.elim0
  | Sum.inr (Sum.inr γ) =>
    Sum.elim (fun _ => False)
      (Sum.elim
        (fun u => Sum.elim (fun _ => False)
          (Sum.elim (fun _ => False)
            (fun δ => ∃ c p,
              Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨u.1, c⟩, p⟩)) = γ.1 ∧
                Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1)) u.2)
        (fun δ => ∃ (i : Fin d) (c : Fin (P i).numCrossings) (p : Fin 4)
          (z : ArcEnd (Fin d) ks 0),
          Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) = γ.1 ∧
            (curveSetoid (substArc_involutive D fun i => (P i).arcs) substSeam_involutive).r
              (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) (Sum.inl z) ∧
            Quotient.mk _ (Sum.inl z) = δ.1))

end ArcDiagram

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}

variable (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- The entries of the chain map that a planar arc diagram `D` induces from entries `m` between
the smoothings of two diagrams `L` and `L'` placed into its hole `0`, the other holes containing
the diagrams `T j`: the entry from a state `a` of the composite diagram with `L` to a state `a'`
of the composite diagram with `L'`.

The smoothing in the state `a` is identified with the smoothing that `D` composes from the
smoothings of the pieces, by the product cobordism between the same curves; then comes the
morphism that `D` composes from the entry of `m` in the hole `0` and, in every other hole, from
the identity if `a` and `a'` agree there and from zero if not; and the result is identified
with the smoothing in the state `a'`.  The entry carries
the sign `(-1)^(n * h)`, where `n` is the sum of the numbers of negative crossings of `L` and
`L'` and `h` is the number of crossings outside the hole `0` with their `1`-smoothing in `a`. -/
noncomputable def wireActEntry (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State) :
    Cob3l.of ((D.wireAct hD (pieces L T)).smoothing a) ⟶
      Cob3l.of ((D.wireAct hD (pieces L' T)).smoothing a') :=
  ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (D.pieceState (pieces L T) a j.succ))) •
    (Cob3l.homMk (Cobordism.ofRel (D.SameCurve (pieces L T) ν a)) ≫
      D.coblMap hD
        (X := fun j => Cob3l.of ((pieces L T j).smoothing (D.pieceState (pieces L T) a j)))
        (Y := fun j => Cob3l.of ((pieces L' T j).smoothing (D.pieceState (pieces L' T) a' j)))
        (Fin.cases
          (motive := fun j =>
            Cob3l.of ((pieces L T j).smoothing (D.pieceState (pieces L T) a j)) ⟶
              Cob3l.of ((pieces L' T j).smoothing (D.pieceState (pieces L' T) a' j)))
          (m (D.pieceState (pieces L T) a 0) (D.pieceState (pieces L' T) a' 0))
          (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
            (D.pieceState (pieces L T) a j.succ) (D.pieceState (pieces L' T) a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel fun y x => D.SameCurve (pieces L' T) ν' a' x y))

end Act

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The identification of the closed curves of a smoothing of the record of a composite diagram
with those of the smoothing composed from the smoothings of the pieces is the identification
written on the wiring diagram of `D`. -/
theorem sameCurve_eq (a : (D.composite T J ν hJ).State) :
    D.SameCurve T J ν hJ a =
      D.toPlanarArcCode.toArcDiagram.SameCurve (hD := D.toPlanarArcCode.isRegions.1)
        (fun i => (T i).toTangleDiagram) ν a := by
  funext x y
  rcases x with n | u | γ
  · rcases y with l | ⟨i, l | v | δ⟩ | δ <;> rfl
  · exact u.2.elim0
  · rcases y with l | ⟨i, l | v | δ⟩ | δ <;> rfl

end OrientedPlanarArcCode

section Bridge

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The entries that `D` induces between the records of the two composite diagrams are the
entries written on the wiring diagram of `D`. -/
theorem OrientedPlanarArcCode.actEntry_eq (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' =
      wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 f T ν ν' a a' := by
  unfold OrientedPlanarArcCode.actEntry wireActEntry
  rw [D.sameCurve_eq (withActive L T) J ν hJ a, D.sameCurve_eq (withActive L' T) J' ν' hJ' a']
  rfl

end Bridge

end BarNatan
