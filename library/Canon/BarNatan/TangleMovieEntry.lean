/-
The entries of the chain maps that the Khovanov bracket attaches to the movies of tangle diagrams.
-/
import Canon.BarNatan.MovieEntry
import Canon.BarNatan.TangleMovie

/-!
# The entries of the chain maps of movies of tangle diagrams

The construction of the chain maps of movies of link diagrams is local, and so it gives, without
change, a chain map for every movie of tangle diagrams with the same ends.  Here are its entries
between the smoothings of the first and of the last frame.  A smoothing of such a diagram has arcs
between its ends besides its closed curves, and the product cobordism of two pictures of one
smoothing has a curtain over every arc.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.tangleActEntry`: the morphism `D(Ψ, I, …, I)` that a planar arc
  diagram `D` induces from a morphism `Ψ` in its hole `0`, by its entries.
* `BarNatan.TangleStep.entry`: the entries of the chain map of a step of a movie.
* `BarNatan.TangleMovie.entry`: the entries of the chain map of a movie.
-/

open CategoryTheory

namespace BarNatan

/-- The cobordism between two smoothings with the same arcs, whose components are the curtains
over the arcs and the surfaces of genus `0` that the relation `R` generates: a loop `l` of the
first smoothing and a loop `l'` of the second one bound one component as soon as `R l l'` holds.
When `R` matches the loops one to one, it is the product cobordism, with a cylinder from each loop
to its match. -/
noncomputable def Cobordism.ofMatching {k : ℕ} {O O' : Smoothing k}
    (R : O.Loop → O'.Loop → Prop) : Cobordism O O' where
  rel := Relation.EqvGen.setoid fun x y =>
    (∃ i, x = Sum.inl i ∧ (y = Sum.inl (O.pair i) ∨ y = Sum.inl (O'.pair i))) ∨
      ∃ l l', x = Sum.inr (Sum.inl l) ∧ y = Sum.inr (Sum.inr l') ∧ R l l'
  decRel := Classical.decRel _
  rel_pair := fun i => .rel _ _ (Or.inl ⟨i, rfl, Or.inl rfl⟩)
  rel_pair' := fun i => .rel _ _ (Or.inl ⟨i, rfl, Or.inr rfl⟩)
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- A closed curve of the smoothing of a composite diagram in the state `a`, and a closed curve of
the smoothing that `D` composes from the smoothings of the pieces, are the same curve: the closed
curves without crossings of the composite diagram are the closed arcs of `D`, those of the pieces
and, in the order `ν`, those through the seams, which share a marked point of `D` with the composed
curve; a curve through crossings shares a dart with a closed curve of a piece, or leads from a dart
to a marked point of `D` on the composed curve. -/
def SameClosedCurve (a : (D.composite T J ν hJ).State) :
    ((D.composite T J ν hJ).smoothing a).Loop →
    (D.toPlanarArcCode.toArcDiagram.smoothing
      fun i => (T i).smoothing (pieceState T a i)).Loop → Prop
  | Sum.inl n, Sum.inl l => (n : ℕ) = l
  | Sum.inl n, Sum.inr (Sum.inl ⟨i, Sum.inl l⟩) =>
    (n : ℕ) = D.toPlanarArcCode.toArcDiagram.loops +
      (finSigmaFinEquiv (⟨i, l⟩ : Σ i, Fin (T i).arcs.loops) : ℕ)
  | Sum.inl _, Sum.inr (Sum.inl ⟨_, Sum.inr _⟩) => False
  | Sum.inl n, Sum.inr (Sum.inr δ) =>
    ∃ (q : Fin (Fintype.card (D.SeamLoop T)))
      (z : ArcEnd (Fin d) (fun i => (ss i).length) s.length),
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
      (z : ArcEnd (Fin d) (fun i => (ss i).length) s.length),
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) = γ.1 ∧
        (curveSetoid
          (ArcDiagram.substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
          ArcDiagram.substSeam_involutive).r (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) (Sum.inl z) ∧
        Quotient.mk _ (Sum.inl z) = δ.1

end OrientedPlanarArcCode

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **The morphism `D(Ψ, I, …, I)`** that an oriented planar arc diagram `D` induces from a
morphism `Ψ` between the brackets of two tangle diagrams `L` and `L'` in its hole `0`, the other
holes containing the tangle diagrams `T j`.  Both are given by their entries between smoothings,
`Ψ` by `f`.  It is what the operation of `D` on formal complexes makes of `Ψ` in the hole `0` and of
the identities in the other holes
(`BarNatan.OrientedPlanarArcCode.bracketMap_tangleActEntry_eq_complexOperationMap`).  If the two
composite diagrams are drawn so that they agree outside the hole `0`, it underlies the surfaces in
the cylinder over the disk that are those of `Ψ` over the hole `0` and vertical elsewhere
(`BarNatan.OrientedPlanarArcCode.underlying_diskActEntry`).

Convention: the brackets of the composites are the complexes that `D` composes from those of the pieces; the crossings are ordered piece by piece, which costs the sign; without marked points on the outer circle of `D` this is `BarNatan.OrientedPlanarArcCode.actEntry`. 

From the smoothing of the composite diagram in the state `a` a product cobordism leads to the
smoothing composed of those of the pieces; there `D` acts on the entry of `f` in the hole `0` and
on the identities in the other holes, where `a` and `a'` have to agree; and a product cobordism
leads on to the smoothing of the composite diagram in the state `a'`.  The sign is `(-1)^(n * h)`:
`n` counts the negative crossings of `L` and of `L'`, and `h` the crossings outside the hole `0`
with their `1`-smoothing in `a`.  For link diagrams these are the entries of `actEntry`:
`BarNatan.OrientedPlanarArcCode.tangleActEntry_eq_actEntry`.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.33 -/
noncomputable def OrientedPlanarArcCode.tangleActEntry
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing a) ⟶
      Cob3l.of ((D.composite (withActive L' T) J' ν' hJ').smoothing a') :=
  ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) •
    (Cob3l.homMk (Cobordism.ofMatching (D.SameClosedCurve (withActive L T) J ν hJ a)) ≫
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
      Cob3l.homMk (Cobordism.ofMatching
        (Function.swap (D.SameClosedCurve (withActive L' T) J' ν' hJ' a'))))

end Act

section Relabel

variable {s : List Bool} {X Y : OrientedTangleDiagram s}
  (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
  (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)

/-- A closed curve of a smoothing of the record `X` of a tangle diagram and a closed curve of a
smoothing of its relabelled record `Y` are the same curve: closed curves without crossings that `π`
matches, or curves through the same dart, the dart `p` of the crossing `c` of `X` being the dart
`p + r c` of the crossing `e c` of `Y`. -/
def SameRelabelledCurve (a : X.State) (a' : Y.State) :
    (X.smoothing a).Loop → (Y.smoothing a').Loop → Prop
  | Sum.inl n, Sum.inl n' => π n = n'
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr (Sum.inl _), _ => False
  | Sum.inr (Sum.inr _), Sum.inl _ => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inr γ') =>
    ∃ c p, Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 ∧
      Quotient.mk _ (Sum.inl (Sum.inr ⟨e c, p + r c⟩)) = γ'.1

/-- The entries of the chain map of a relabelling of the record of a tangle diagram, from a state
`a` to a state `a'`: zero unless `a'` is the state `a` read through `e`, and then the product
cobordism, with the sign `(-1)^k` for the `k` pairs of crossings with their `1`-smoothing in `a`
whose order `e` reverses. -/
noncomputable def tangleRelabelEntry (a : X.State) (a' : Y.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a') :=
  open Classical in
  if ∀ c, a' (e c) = a c then
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
      Cob3l.homMk (Cobordism.ofMatching (SameRelabelledCurve e r π a a'))
  else 0

end Relabel

/-- The **entries of the chain map of a step** of a movie of tangle diagrams, from the smoothings of
the frame before the step to those of the frame after it. They underlie the surfaces in the cylinder
over the disk that one sees in the step (`BarNatan.exists_diskTangleMovieMap`).

* For an elementary string interaction `σ` in the hole `0` of `D` they are the entries of
  `D(Ψ, I, …, I)`, where `Ψ` is the chain map of `σ` in its small disk.
* For a relabelling the entry is zero unless the two states correspond, and then it is the product
  cobordism, with a sign.

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.30
Convention: the sign of an entry of an interaction is (-1)^(n*h), n the number of negative crossings of the two local diagrams together, h the number of crossings outside the disk with their 1-smoothing; that of a relabelling is the sign of the reordering of the crossings with their 1-smoothing. -/
noncomputable def TangleStep.entry {s : List Bool} : ∀ {X Y : OrientedTangleDiagram s},
    TangleStep X Y → ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a' => D.tangleActEntry σ.entry T J ν hJ J' ν' hJ' a a'
  | _, _, .relabel e r π _, a, a' => tangleRelabelEntry e r π a a'

/-- The **entries of the chain map of a movie** of tangle diagrams, from the smoothings of its first
frame to those of its last: the product of the matrices of the steps, and the unit matrix for the
movie without steps.

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.30 -/
noncomputable def TangleMovie.entry {s : List Bool} {X : OrientedTangleDiagram s} :
    ∀ {Y : OrientedTangleDiagram s}, TangleMovie X Y → ∀ (a : X.State) (b : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ => cubeDelta fun u => Cob3l.of (X.smoothing u)
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m σ => fun a c =>
    ∑ b, TangleMovie.entry m a b ≫ TangleStep.entry σ b c

end BarNatan
