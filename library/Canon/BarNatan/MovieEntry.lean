/-
The entries of the chain maps that the Khovanov bracket attaches to the steps of a movie of link
diagrams.
-/
import Canon.BarNatan.Movie
import Canon.BarNatan.ReidemeisterEntry

/-!
# The chain maps of the steps of a movie, by their entries

Every step of a movie of oriented link diagrams induces a chain map between the Khovanov
brackets of the two diagrams, regarded within `Kob`.  This file gives its matrix entries, from
the smoothings of the first diagram to the smoothings of the second one; the chain maps
themselves, and their composites along a movie, are in `Canon/BarNatan/MovieMap.lean`.

An elementary string interaction takes place in the hole `0` of a planar arc diagram `D` whose
other holes contain the rest of the diagram.  A smoothing of the whole diagram is the smoothing
that `D` composes from the smoothings of the pieces, up to the numbering of its closed curves;
the entry of the chain map between two states is the cobordism that `D` composes from the entry
of the interaction in the hole `0` and from product cobordisms in the other holes.

## Main definitions

* `BarNatan.LocalEquiv`: a chain map of degree `0` between the brackets of two tangle diagrams
  in a small disk that is a homotopy equivalence, given by its entries.
* `BarNatan.Cobordism.ofRel`, `BarNatan.OrientedPlanarArcCode.SameCurve`: the product
  cobordisms between the smoothing of a composite diagram and the smoothing composed from the
  smoothings of its pieces.
* `BarNatan.LocalStep.entry`: the entries of the chain map of an elementary string interaction.
* `BarNatan.OrientedPlanarArcCode.actEntry`: the entries of the morphism that a planar arc
  diagram induces between the brackets of two composite diagrams from a morphism between the
  brackets of the diagrams in its hole `0`.
* `BarNatan.MovieStep.entry`: the entries of the chain map of a step of a movie.
-/

open CategoryTheory

namespace BarNatan

/-- A **homotopy equivalence of degree `0`** between the brackets of two oriented tangle diagrams
`L` and `L'` in the same disk, given by its entries: the morphism `entry a a'` of `Cob3l` from
the smoothing of `L` in the state `a` to the smoothing of `L'` in the state `a'`.

* `comm`: the entries commute with the differentials of the two brackets, the crossings being
  ordered by their numbers.
* `degree`: every entry is a combination of cobordisms whose degree, the Euler characteristic
  minus half the number of ends, makes up for the difference of the degree shifts of the two
  smoothings.
* `support`: a chain map has components between chain objects of the same homological degree
  only: the entry from `a` to `a'` is zero unless the number of crossings with their
  `1`-smoothing, minus the number of negative crossings, is the same for `L` in the state `a`
  and for `L'` in the state `a'`.
* `isEquiv`: the chain map with these entries, `BarNatan.bracketMap`, is a homotopy
  equivalence, that is an isomorphism modulo homotopy, for all orders of the states.

By Lemmas 8.6 to 8.9 of the source, for the two sides of a Reidemeister move such a chain map
is the one built in the proof of the invariance theorem, up to sign and up to homotopy.

See more: bar-natan-tangles-cobordisms p.27
Convention: a chain map is recorded by its entries between all smoothings, zero between different homological degrees; its degree is read on them with the shifts of the source's Section 6, `Cob3l` being ungraded. -/
structure LocalEquiv {s : List Bool} (L L' : OrientedTangleDiagram s) where
  /-- The entry from a state of `L` to a state of `L'`. -/
  entry : ∀ (a : L.State) (a' : L'.State),
    Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L'.smoothing a')
  /-- The entries commute with the differentials. -/
  comm : IsChainMap L L' entry
  /-- The entries are of degree `0`, the degree shifts being taken into account. -/
  degree : ∀ a a', entry a a' ∈
    Cob3l.homogeneous (L.smoothing a) (L'.smoothing a')
      (LocalEquiv.grade L a - LocalEquiv.grade L' a')
  /-- The entries between states of different homological degrees are zero. -/
  support : ∀ a a', (cubeHeight a : ℤ) - L.numNegative ≠ cubeHeight a' - L'.numNegative →
    entry a a' = 0
  /-- The chain map is a homotopy equivalence. -/
  isEquiv : ∀ (so : LinearOrder L.State) (so' : LinearOrder L'.State),
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketMap L L' so so' entry comm))

/-- The cobordism between two smoothings without boundary points made of the surfaces of genus
`0` that the relation `R` generates: a loop `l` of the first smoothing and a loop `l'` of the
second one bound the same component as soon as `R l l'` holds.  When `R` matches the loops of
the two smoothings one to one, it is the product cobordism made of a cylinder from each loop to
its match. -/
noncomputable def Cobordism.ofRel {O O' : Smoothing 0} (R : O.Loop → O'.Loop → Prop) :
    Cobordism O O' where
  rel := Relation.EqvGen.setoid fun x y =>
    ∃ l l', x = Sum.inr (Sum.inl l) ∧ y = Sum.inr (Sum.inr l') ∧ R l l'
  decRel := Classical.decRel _
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The state of the piece `T i` in a state `a` of a composite of the diagrams `T i`, whose
crossings are those of `T 0`, followed by those of `T 1`, and so on: the `c`-th crossing of the
piece `i` is the crossing of the composite diagram with the number of the pair `(i, c)`. -/
def pieceState {d : ℕ} {ss : Fin d → List Bool} (T : ∀ i, OrientedTangleDiagram (ss i))
    (a : Fin (∑ i, (T i).numCrossings) → Bool) (i : Fin d) : (T i).State :=
  fun c => a (finSigmaFinEquiv ⟨i, c⟩)

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- A closed curve of the smoothing of a composite diagram without ends in the state `a`, and a
closed curve of the smoothing that `D` composes from the smoothings of the pieces, are the same
curve.

* The closed curves without crossings of the composite diagram are numbered in this order: the
  closed arcs of `D`, the closed curves without crossings of the piece `0`, of the piece `1`
  and so on, and the closed curves made of arcs of `D` and of the pieces in the order given by
  `ν`; the last ones are matched with the composed curve through a common marked point of `D`.
* A curve through crossings is matched with the closed curve of the smoothing of a piece that
  passes through one of its darts, or with the composed curve through a marked point of `D`
  that lies, in the composite diagram, on the arc that starts at one of its darts. -/
def SameCurve (a : (D.composite T J ν hJ).State) : ((D.composite T J ν hJ).smoothing a).Loop →
    (D.toPlanarArcCode.toArcDiagram.smoothing
      fun i => (T i).smoothing (pieceState T a i)).Loop → Prop
  | Sum.inl n, Sum.inl l => (n : ℕ) = l
  | Sum.inl n, Sum.inr (Sum.inl ⟨i, Sum.inl l⟩) =>
    (n : ℕ) = D.toPlanarArcCode.toArcDiagram.loops +
      (finSigmaFinEquiv (⟨i, l⟩ : Σ i, Fin (T i).arcs.loops) : ℕ)
  | Sum.inl _, Sum.inr (Sum.inl ⟨_, Sum.inr _⟩) => False
  | Sum.inl n, Sum.inr (Sum.inr δ) =>
    ∃ (q : Fin (Fintype.card (D.SeamLoop T))) (z : ArcEnd (Fin d) (fun i => (ss i).length) 0),
      (n : ℕ) = D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops + q ∧
        Quotient.mk _ (Sum.inl z) = (ν q).1 ∧ Quotient.mk _ (Sum.inl z) = δ.1
  | Sum.inr (Sum.inl _), _ => False
  | Sum.inr (Sum.inr _), Sum.inl _ => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl ⟨_, Sum.inl _⟩) => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl ⟨_, Sum.inr (Sum.inl _)⟩) => False
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩) =>
    ∃ c p, Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) = γ.1 ∧
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inr δ) =>
    ∃ (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4)
      (z : ArcEnd (Fin d) (fun i => (ss i).length) 0),
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) = γ.1 ∧
        (curveSetoid
          (ArcDiagram.substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
          ArcDiagram.substSeam_involutive).r (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) (Sum.inl z) ∧
        Quotient.mk _ (Sum.inl z) = δ.1

end OrientedPlanarArcCode

/-- The **entries of the chain map of an elementary string interaction** in its local form,
from the smoothings of the first diagram to the smoothings of the second one: the morphism
between the brackets of the two pictures of the interaction, each in its small disk.  Inside a
larger diagram, the entries of the interaction are those that the planar arc diagram of the rest
of the diagram induces from these; they are given by `BarNatan.MovieStep.entry`.

* A Reidemeister move has the entries of the chain map that the proof of the invariance of the
  bracket builds for it, in the direction of the move: `kinkEntry` and `kinkEntryInv` for the
  first move (Figure 5 of the source), `bigonEntry` and `bigonEntryInv` for the second move
  (Figure 6), `triangleEntry` and `triangleEntryInv` for the third move (Lemma 4.5 and
  Figure 8).
* The birth of a circle has the disk bounded by the new circle (a cup), and the death of a
  circle the disk bounded by the circle that disappears (a cap).
* A saddle has the saddle cobordism: the connected surface of genus `0` that is bounded by the
  two arcs before the saddle, the two arcs after it and the four vertical lines.

See more: bar-natan-tangles-cobordisms p.30
Convention: the value is the morphism between the brackets of the two local pictures, each a tangle diagram in the small disk of the interaction, as the source draws them; the skein-theoretic reading inside a larger diagram is the notion `BarNatan.MovieStep.entry`, which places these entries into the hole of a planar arc diagram; the chain maps of the Reidemeister moves are those of the invariance proof of the source's Section 4.3, written by their entries with the signs of the cubes whose crossings are ordered by their numbers; for the third move, the composite of the two homotopy equivalences of Lemma 4.5 with the identification of the two cones. -/
noncomputable def LocalStep.entry : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s},
    LocalStep L L' → ∀ (a : L.State) (a' : L'.State),
      Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L'.smoothing a')
  | _, _, _, .r1 b _, a, a' => kinkEntry b a a'
  | _, _, _, .r1Inv b _, a, a' => kinkEntryInv b a a'
  | _, _, _, .r2 _ _, a, a' => bigonEntry a a'
  | _, _, _, .r2Inv _ _, a, a' => bigonEntryInv a a'
  | _, _, _, .r3 h _ _ _, a, a' => triangleEntry h a a'
  | _, _, _, .r3Inv h _ _ _, a, a' => triangleEntryInv h a a'
  | _, _, _, .birth _, _, _ =>
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
  | _, _, _, .death _, _, _ =>
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
  | _, _, _, .saddle _, _, _ =>
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))

section Act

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

/-- **The morphism `D(Ψ, I, …, I)`** that an oriented planar arc diagram `D` without marked
points on its outer circle induces from a morphism `Ψ` between the brackets of two diagrams `L`
and `L'` placed into its hole `0`, the other holes containing the diagrams `T j`, written by
its entries.  Here `f` are the entries of `Ψ` between the smoothings of `L` and of `L'`, and the
value is the entry from a state `a` of the composite diagram with `L` to a state `a'` of the
composite diagram with `L'`, the brackets of the composite diagrams being the complexes that `D`
composes from the brackets of the pieces.  This is how the source's Section 8 reads a morphism
of a small neighbourhood within a larger link diagram, by the operation of its Section 5.

The smoothing in the state `a` is identified with the smoothing that `D` composes from the
smoothings of the pieces, by the product cobordism between the same curves; then comes the
morphism that `D` composes from the entry of `f` in the hole `0` and, in every other hole, from
the identity if `a` and `a'` agree there and from zero if not; and the result is identified
with the smoothing in the state `a'`.  The entry carries the sign `(-1)^(n * h)`, where `n` is
the sum of the numbers of negative crossings of `L` and `L'` and `h` is the number of crossings
outside the hole `0` with their `1`-smoothing in `a`: the product of the signs that, at the two
ends, turn the differential of the bracket of a composite diagram, its crossings ordered piece
by piece, into that of the source's formula (3).

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.24
Convention: read within a larger link diagram, a morphism of a small neighbourhood is the morphism D(Ψ, I, …, I) of the source's Section 5, D the planar arc diagram of the rest, by its entries; crossings of a composite are ordered piece by piece and its bracket is re-signed to formula (3): sign (-1)^(n*h). -/
noncomputable def OrientedPlanarArcCode.actEntry
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing a) ⟶
      Cob3l.of ((D.composite (withActive L' T) J' ν' hJ').smoothing a') :=
  ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) •
    (Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
      D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
        (X := fun j => Cob3l.of
          ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
        (Y := fun j => Cob3l.of
          ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (Fin.cases
          (motive := fun j =>
            Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
              Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
          (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
          (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
            (pieceState (withActive L T) a j.succ)
            (pieceState (withActive L' T) a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a'))))

end Act

section Relabel

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)

/-- A closed curve of a smoothing of the code `X` of a link diagram and a closed curve of a
smoothing of its relabelled code `Y` are the same curve: closed arcs that `π` matches, or curves
through crossings that pass through the same dart, the dart `p` of the crossing `c` of `X` being
the dart `p + r c` of the crossing `e c` of `Y`. -/
def RelabelCurve (a : X.State) (a' : Y.State) :
    (X.smoothing a).Loop → (Y.smoothing a').Loop → Prop
  | Sum.inl n, Sum.inl n' => π n = n'
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr (Sum.inl _), _ => False
  | Sum.inr (Sum.inr _), Sum.inl _ => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inr γ') =>
    ∃ c p, Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 ∧
      Quotient.mk _ (Sum.inl (Sum.inr ⟨e c, p + r c⟩)) = γ'.1

/-- The entries of the chain map of a relabelling of the code of a link diagram, the crossings
being renumbered by `e`, the darts at the crossing `c` rotated by `r c`, and the closed arcs
renumbered by `π`.  The entry from a state `a` to a state `a'` is zero unless `a'` is the state
`a` read through `e`; then it is the product cobordism, a cylinder from each closed curve to
the same curve in the relabelled code, with the sign `(-1)^k`, where `k` is the number of pairs
of crossings with their `1`-smoothing in `a` whose order is reversed by `e`. -/
noncomputable def relabelEntry (a : X.State) (a' : Y.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a') :=
  open Classical in
  if ∀ c, a' (e c) = a c then
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
      Cob3l.homMk (Cobordism.ofRel (RelabelCurve e r π a a'))
  else 0

end Relabel

/-- The **entries of the chain map of a step** of a movie of oriented link diagrams, from the
smoothings of the diagram before the step to the smoothings of the diagram after it.

* For an elementary string interaction in a small disk inside the diagram, the entry between
  two states is obtained by applying the entry of the interaction in the small disk, the rest
  of the two smoothings being the same: it is zero unless the two states agree outside the
  disk, and then it is the cobordism, or the combination of cobordisms, of the interaction
  inside the cylinder over the disk and the product cobordism outside it, with a sign.
* For a relabelling of the code, the entry is zero unless the two states correspond, and then
  it is the product cobordism, with a sign.

See more: bar-natan-tangles-cobordisms p.30
Convention: the sign of an entry of an interaction is (-1)^(n*h), n the number of negative crossings of the two local diagrams together, h the number of crossings outside the disk with their 1-smoothing; that of a relabelling is the sign of the reordering of the crossings with their 1-smoothing. -/
noncomputable def MovieStep.entry : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y →
    ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a' => D.actEntry σ.entry T J ν hJ J' ν' hJ' a a'
  | _, _, .relabel e r π _, a, a' => relabelEntry e r π a a'

end BarNatan
