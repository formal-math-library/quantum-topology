/-
Tests for cut cables.
-/
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.ColouredHomology
import Canon.Khovanov.ColouredHomology.CutPoints.Sanity
import Canon.Khovanov.ColouredHomology.KauffmanLins.Sanity
import Canon.Khovanov.ColouredHomology.Sanity
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherNotions.CutCable.Bracket
import Canon.Lemmas.FurtherNotions.CutCable.PictureComplex
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.Models.FurtherTheory.ColouredLink.LinkComplex
import Canon.Models.FurtherTheory.CutCable.Mirror
import Canon.Models.FurtherNotions.CurveCount
import Canon.Models.FurtherNotions.CutCable.ColouredMarks

/-!
# Tests for cut cables

Every coloured link diagram has a picture, and for every collection of marked points this can be
drawn in the plane.  Boxes on one arc of the kink or on the circle are joined in series, in the
order of their numbers, boxes on both arcs of the kink are not, and a component of the Hopf link
with the colour zero disappears together with its crossings.

With one box on each component the bottom points of a box are joined to the parallel arcs that leave
the crossing of the cut point, the leftmost first, and if every box is filled with straight strands
the arcs of the cable come back; the arcs that are not cut are those of the cable.  The boxes of
round circles, and all arcs of the kink with two strands, are computed.

At a crossing of the cable the strand is on top that is on top in the diagram.  The mirror image has
the same arcs, with the other strands on top.

With straight strands in its boxes the circle of colour `c` becomes `c` circles, wherever and
however often it is marked, and every diagram has in each state the circles of its cable.  With
Jones–Wenzl idempotents in the boxes the bracket of the picture is the quantum integer `c + 1` for
the circle of colour `c`, and the coloured Jones polynomial for the trefoil of colour two and for
the Hopf link with the colours one and two.

With categorified projectors in the boxes the picture represents the coloured complex.  Neither the
places of the boxes nor their number matter for it, its homology depends on the coloured framed link
alone, and colour one gives the complex of the link.  For the circle of colour two it is the trace
of Cooper and Krushkal's projector.
-/

namespace Diagram

namespace PD

namespace CutCableSanity

open BarNatan Example FurtherTheory.CutCable FurtherNotions.CutCable
open FurtherNotions.CurveCount (circleCount loopCount_cut loopCount_smoothing)
open ColouredHomologySanity (circleComponents circleCut kinkCut kinkEquiv two)
open KauffmanLinsSanity (hopfEquiv hopfPosCut trefoilEquiv)

/-! ### The points of the picture -/

/-- The point `q` of the box number `j` of a cut cable. -/
def boxPoint {c k : ℕ} (n : Fin k → ℕ) (j : Fin k) (q : Fin (n j + n j)) :
    ArcEnd (Fin c ⊕ₗ Fin k) (ArcDiagram.cutSizes (fun _ : Fin c => 4) n) 0 :=
  Sum.inr ⟨toLex (Sum.inr j), q⟩

/-- The point `i` of the crossing number `x` of a cut cable. -/
def crossingPoint {c k : ℕ} (n : Fin k → ℕ) (x : Fin c) (i : Fin 4) :
    ArcEnd (Fin c ⊕ₗ Fin k) (ArcDiagram.cutSizes (fun _ : Fin c => 4) n) 0 :=
  Sum.inr ⟨toLex (Sum.inl x), i⟩

/-! ### Collections of marked points -/

section Collections

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ) {r : ℕ}
  {l : Fin r → ℕ}

/-- **The picture is planar**, for every collection of marked points. -/
theorem isDrawable_marks (Ω : MarkedPoints o (colourMult e n) l) :
    ((cutCable e n).1 Ω).IsDrawable :=
  isDrawable Ω

/-- No circle is kept beside the boxes. -/
theorem loops_marks : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (r : ℕ) (l : Fin r → ℕ) (Ω : MarkedPoints o (colourMult e n) l),
    ((cutCable e n).1 Ω).loops = 0 :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Every link diagram has a collection of marked points, whatever the colours are. -/
theorem exists_marks : ∀ (P : PD) (o : P.Orientation) (m : P.Component → ℕ),
    ∃ (r : ℕ) (l : Fin r → ℕ), Nonempty (MarkedPoints o m l) := by
  intro P o m
  let e := Fintype.equivFin P.Component
  obtain ⟨r, l, Ω, -⟩ := exists_isDrawable o e fun j => m (e.symm j)
  have h : colourMult e (fun j => m (e.symm j)) = m :=
    funext fun i => congrArg m (e.symm_apply_apply i)
  exact ⟨r, l, ⟨h ▸ Ω⟩⟩

/-- **Every coloured link diagram has a picture**, whatever its colours are, and this is planar. -/
theorem exists_picture : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ), ∃ (r : ℕ) (l : Fin r → ℕ) (Ω : MarkedPoints o (colourMult e n) l),
      ((cutCable e n).1 Ω).IsDrawable :=
  fun _ o _ e n => exists_isDrawable o e n

/-- There is a marked point on each component, even if it has the colour zero. -/
theorem exists_mark : ∀ (P : PD) (o : P.Orientation) (m : P.Component → ℕ) (r : ℕ) (l : Fin r → ℕ)
    (Ω : MarkedPoints o m l) (i : P.Component), ∃ j, bandComponent (Ω.1 j) = i ∧ l j = m i :=
  fun _ _ _ _ _ Ω i => (Ω.2.2 i).imp fun j hj => ⟨hj, by rw [← Ω.2.1, hj]⟩

/-- Only the empty link needs no marked point. -/
theorem isEmpty_component : ∀ (P : PD) (o : P.Orientation) (m : P.Component → ℕ)
    (l : Fin 0 → ℕ), MarkedPoints o m l → IsEmpty P.Component :=
  fun _ _ _ _ Ω => ⟨fun i => (Ω.2.2 i).elim fun j _ => j.elim0⟩

end Collections

/-- The circle of colour `c` with `r` marked points. -/
def circleMarks (c r : ℕ) (hr : 0 < r) : MarkedPoints (unlinkOrientation 1 fun _ => true)
    (colourMult circleComponents fun _ => c) (fun _ : Fin r => c) :=
  ⟨fun _ => Sum.inr ⟨circleComponents.symm 0, fun d => d.1.elim0⟩, fun _ => rfl,
    fun _ => ⟨⟨0, hr⟩, circleComponents.injective (Subsingleton.elim _ _)⟩⟩

/-- **Boxes on a circle** are joined in series, and the last one to the first: the top point `q` of
each to the bottom point opposite on the next. -/
theorem pair_circle_marks : ∀ (c r : ℕ) (hr : 0 < r) (j : Fin r) (q : Fin c),
    ((cutCable circleComponents fun _ => c).1 (circleMarks c r hr)).pair
      (boxPoint (fun _ => c) j (Fin.natAdd c q)) =
        boxPoint (fun _ => c) (finRotate r j) (Fin.castAdd c q.rev) :=
  fun c r hr j q =>
    haveI : IsEmpty (unlink 1).Crossing := inferInstanceAs (IsEmpty (Fin 0))
    pair_circleMarks c r hr j q

/-- Three marked points on the kink with one strand, each on the arc that leaves its crossing along
the dart `1` or on the one that leaves it along the dart `2`. -/
def kinkMarks (b : Fin 3 → Bool) : MarkedPoints Example.kinkOrientation
    (colourMult kinkEquiv fun _ => 1) (fun _ : Fin 3 => 1) :=
  ⟨fun j => Sum.inl ⟨(⟨0, Nat.one_pos⟩, if b j then 2 else 1), by cases b j <;> decide,
      inCable_colourMult _ _ (fun _ => Nat.one_pos) _⟩, fun _ => rfl,
    fun _ => ⟨0, kinkEquiv.injective (Subsingleton.elim _ _)⟩⟩

/-- The crossing of the kink. -/
def kinkCrossing : Fin (kink.cable (colourMult kinkEquiv fun _ => 1)).numCrossings :=
  ⟨0, by decide +kernel⟩

/-- **Boxes on one arc** follow each other from the crossing, in the order of their numbers. -/
theorem pair_kink_series :
    let A := (cutCable kinkEquiv fun _ => 1).1 (kinkMarks fun _ => false)
    A.pair (crossingPoint _ kinkCrossing 1) = boxPoint _ 0 0 ∧
      A.pair (boxPoint _ 0 1) = boxPoint _ 1 0 ∧ A.pair (boxPoint _ 1 1) = boxPoint _ 2 0 ∧
      A.pair (boxPoint _ 2 1) = crossingPoint _ kinkCrossing 0 := by
  decide +kernel

/-- Boxes on both arcs: on the first those with the numbers `0` and `2`. -/
theorem pair_kink_first :
    let A := (cutCable kinkEquiv fun _ => 1).1 (kinkMarks ![false, true, false])
    A.pair (crossingPoint _ kinkCrossing 1) = boxPoint _ 0 0 ∧
      A.pair (boxPoint _ 0 1) = boxPoint _ 2 0 ∧
      A.pair (boxPoint _ 2 1) = crossingPoint _ kinkCrossing 0 := by
  decide +kernel

/-- On the second arc the box with the number `1` is alone. -/
theorem pair_kink_second :
    let A := (cutCable kinkEquiv fun _ => 1).1 (kinkMarks ![false, true, false])
    A.pair (crossingPoint _ kinkCrossing 2) = boxPoint _ 1 0 ∧
      A.pair (boxPoint _ 1 1) = crossingPoint _ kinkCrossing 3 := by
  decide +kernel

/-- One marked point on each component of the Hopf link with the colours `0` and `2`. -/
def hopfMarks : MarkedPoints hopfOrientation (colourMult hopfEquiv ![0, 2]) ![0, 2] :=
  ⟨fun j => Sum.inr ⟨hopfEquiv.symm j, fun d _ => (by decide +kernel :
      ∀ d : hopf.Dart, ¬ hopf.InCable (colourMult hopfEquiv ![0, 2]) d.1) d⟩,
    by decide +kernel, fun i => ⟨hopfEquiv i, Equiv.symm_apply_apply _ _⟩⟩

/-- **A component of colour zero** disappears with its crossings, and the other component of the
Hopf link becomes a circle with a box. -/
theorem pair_hopf_zero : (hopf.cable (colourMult hopfEquiv ![0, 2])).numCrossings = 0 ∧
    ∀ q : Fin 4, ((cutCable hopfEquiv ![0, 2]).1 hopfMarks).pair (boxPoint _ 1 q) =
      boxPoint _ 1 q.rev := by
  decide +kernel

/-! ### One box on each component -/

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- A bottom point of a box is joined to a parallel arc of the cable that leaves, along the
orientation, the crossing of the cut point. -/
theorem pair_bottom {j : Fin k} {q : Quotient P.componentSetoid} (hq : e.symm j = Sum.inl q)
    (p : Fin (n j)) :
    ∃ x : (P.cable (colourMult e n)).Dart,
      (cutCable e n hn cut).pair (boxPoint n j (Fin.castAdd (n j) p)) =
          crossingPoint n x.1 x.2 ∧
        ((P.cableTriple (colourMult e n) x.1).1, x.2) = cut.dart q ∧
        o.out ((P.cableTriple (colourMult e n) x.1).1, x.2) = true := by
  obtain ⟨hp, hb⟩ := cutBand_of_inl e n hn cut hq
  have h := ArcDiagram.cutPair_boxBottom (isParallel_cutBand e n hn cut).isCut hb p.rev
  rw [ArcDiagram.boxBottom, Fin.rev_rev, ← cutCable_pair] at h
  refine ⟨cutDart e n hn (cut.dart q) p.rev (hp _), h, ?_⟩
  have hx : ((P.cableTriple (colourMult e n)
      (cutDart e n hn (cut.dart q) p.rev (hp _)).1).1,
      (cutDart e n hn (cut.dart q) p.rev (hp _)).2) = cut.dart q := by
    rw [cutDart, cableTriple_cableDart, cableEntry_fst]
    exact Prod.ext rfl (P.cableEntry_snd _ _ _)
  exact ⟨hx, by rw [hx, cut.out_dart]⟩

/-- With straight strands in a box, its bottom point `p` and the top point above it, the arcs of
the cable come back. -/
theorem pair_straight {j : Fin k} {q : Quotient P.componentSetoid} (hq : e.symm j = Sum.inl q)
    (p : Fin (n j)) :
    ∃ x : (P.cable (colourMult e n)).Dart,
      (cutCable e n hn cut).pair (boxPoint n j (Fin.castAdd (n j) p)) =
          crossingPoint n x.1 x.2 ∧
        (cutCable e n hn cut).pair (boxPoint n j (Fin.castAdd (n j) p).rev) =
          crossingPoint n ((P.cable (colourMult e n)).edge x).1
            ((P.cable (colourMult e n)).edge x).2 := by
  obtain ⟨hp, hb⟩ := cutBand_of_inl e n hn cut hq
  have h := ArcDiagram.cutPair_boxBottom (isParallel_cutBand e n hn cut).isCut hb p.rev
  rw [ArcDiagram.boxBottom, Fin.rev_rev, ← cutCable_pair] at h
  refine ⟨cutDart e n hn (cut.dart q) p.rev (hp _), h, ?_⟩
  rw [Fin.rev_castAdd]
  have h' := ArcDiagram.cutPair_boxTop (isParallel_cutBand e n hn cut).isCut hb p.rev
  rw [← cutCable_pair] at h'
  refine Eq.trans ?_ h'
  exact congrArg (fun x => (cutCable e n hn cut).pair (boxPoint n j x))
    (Fin.ext (Nat.add_comm _ _))

/-- **The arcs that are not cut are those of the cable**: a dart of the cable at neither end of a
cut arc is joined, after the cuts, to the dart to which the cable joins it. -/
theorem pair_uncut (x : (P.cable (colourMult e n)).Dart)
    (h : ∀ z, ArcDiagram.cutPoint (cutBand e n hn cut) z ≠ some (dartEnd x))
    (h' : ∀ z, ArcDiagram.cutPoint (cutBand e n hn cut) z ≠
      some (dartEnd ((P.cable (colourMult e n)).edge x))) :
    (cutCable e n hn cut).pair (crossingPoint n x.1 x.2) =
      crossingPoint n ((P.cable (colourMult e n)).edge x).1
        ((P.cable (colourMult e n)).edge x).2 := by
  have hc := (isParallel_cutBand e n hn cut).isCut
  have h₁ := (ArcDiagram.cutIndex_eq_none_iff hc).2 h
  have h₂ := (ArcDiagram.cutIndex_eq_none_iff hc).2 h'
  rw [cutCable_pair]
  show ArcDiagram.cutPairOld hc (dartEnd x) = _
  simp only [ArcDiagram.cutPairOld, h₁, ofPD_pair_dartEnd, h₂]
  rfl

/-- The darts of the crossings are cut exactly at the cut points: the strand `p` of the band `j`
is cut where it leaves along the chosen dart of that component. -/
theorem eq_cutDart_of_cut {z : Σ j, Fin (n j)} {x : (P.cable (colourMult e n)).Dart}
    (h : ArcDiagram.cutPoint (cutBand e n hn cut) z = some (dartEnd x)) :
    ∃ q, e.symm z.1 = Sum.inl q ∧ ((P.cableTriple (colourMult e n) x.1).1, x.2) = cut.dart q := by
  obtain ⟨q, hq, hp, he⟩ := exists_of_cutPoint_cutBand h
  obtain rfl := dartEnd_injective he
  refine ⟨q, hq, ?_⟩
  rw [cutDart, cableTriple_cableDart, cableEntry_fst]
  exact Prod.ext rfl (P.cableEntry_snd _ _ _)

/-! ### Round circles -/

/-- Two round circles. -/
def circlesComponents : (unlink 2).Component ≃ Fin 2 where
  toFun
    | Sum.inl q => (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
    | Sum.inr i => i
  invFun i := Sum.inr i
  left_inv
    | Sum.inl q => (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
    | Sum.inr _ => rfl
  right_inv _ := rfl

/-- The cut points of the round circles: there is nothing to choose. -/
def circlesCut : (unlink 2).CutPoints (unlinkOrientation 2 fun _ => true) where
  dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  mk_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  out_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim

/-- **A component without crossings has a box as well**: it joins each bottom point to the top point
above it, around the circle. -/
theorem pair_loop : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) (j : Fin k) (l : Fin P.loops),
    e.symm j = Sum.inr l → ∀ q : Fin (n j + n j),
      (cutCable e n hn cut).pair (boxPoint n j q) = boxPoint n j q.rev :=
  fun _ _ _ _ _ _ _ _ _ hl => cutCable_pair_box_none hl

/-- So do two round circles. -/
theorem pair_circles (n : Fin 2 → ℕ) (hn : ∀ i, 0 < n i) (j : Fin 2) (q : Fin (n j + n j)) :
    (cutCable circlesComponents n hn circlesCut).pair (boxPoint n j q) =
      boxPoint n j q.rev :=
  pair_loop _ _ _ _ n hn circlesCut j j rfl q

/-- Every closed arc has become a box: none is left. -/
theorem loops_circles (n : Fin 2 → ℕ) (hn : ∀ i, 0 < n i) :
    (cutCable circlesComponents n hn circlesCut).loops = 0 ∧
      ((unlink 2).cable (colourMult circlesComponents n)).numCrossings = 0 :=
  ⟨rfl, rfl⟩

/-- No circle is kept beside the boxes, for any diagram. -/
theorem loops_eq_zero : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o),
    (cutCable e n hn cut).loops = 0 :=
  fun _ _ _ _ _ _ _ => rfl

/-! ### The strands on top -/

/-- At a crossing of the cable a copy of the strand is on top that is on top in the diagram, at the
crossing in whose place it is. -/
theorem over_cable : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (x : (P.cable (colourMult e n)).Crossing),
    (cutCable (o := o) e n).2 x = P.oddOver (P.cableTriple (colourMult e n) x).1 :=
  fun _ _ _ _ _ _ => rfl

/-- **The mirror image** has the same arcs, and at every crossing the other strand on top. -/
theorem cutCable_mirror_eq :
    atCutPoints (cutCable (P := P.mirror) e n) hn (mirrorCut cut) = cutCable e n hn cut ∧
      (cutCable (P := P.mirror) (o := mirrorOrientation o) e n).2 =
        fun x => !(cutCable (o := o) e n).2 x :=
  ⟨cutCable_mirror e n hn cut, rfl⟩

/-! ### The kink with two strands -/

theorem two_pos' : ∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i := by decide

/-- The crossing of the cable of the kink with two strands with the triple `(0, a, b)`. -/
def gridCrossing (a b : Fin 2) : Fin (kink.cable (colourMult kinkEquiv ![2])).numCrossings :=
  (kink.cableCode _).symm
    ⟨⟨0, Nat.one_pos⟩, Fin.cast (by decide +kernel) a, Fin.cast (by decide +kernel) b⟩

/-- All ends of the box of the kink with two strands: the bottom points take the two strands that
leave the side `1`, the left one first, and the top points, read backwards, lead on to the side
`0` into which they arrive. -/
theorem pair_kink :
    let A := cutCable kinkEquiv ![2] two_pos' kinkCut
    A.pair (boxPoint ![2] 0 ⟨0, by decide⟩) = crossingPoint ![2] (gridCrossing 1 1) 1 ∧
      A.pair (boxPoint ![2] 0 ⟨1, by decide⟩) = crossingPoint ![2] (gridCrossing 0 1) 1 ∧
      A.pair (boxPoint ![2] 0 ⟨2, by decide⟩) = crossingPoint ![2] (gridCrossing 0 1) 0 ∧
      A.pair (boxPoint ![2] 0 ⟨3, by decide⟩) = crossingPoint ![2] (gridCrossing 0 0) 0 := by
  decide +kernel

/-- The arcs of the kink that are not cut stay. -/
theorem pair_kink_side :
    let A := cutCable kinkEquiv ![2] two_pos' kinkCut
    A.pair (crossingPoint ![2] (gridCrossing 0 1) 3) =
        crossingPoint ![2] (gridCrossing 0 0) 1 ∧
      A.pair (crossingPoint ![2] (gridCrossing 1 1) 2) =
        crossingPoint ![2] (gridCrossing 0 0) 3 := by
  decide +kernel

/-! ### The circles and the bracket of the picture -/

section Bracket

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ} {r : ℕ}
  {l : Fin r → ℕ}

/-- The number of circles of a picture when each crossing is smoothed as the state `s` says for the
strand on top there, and the box number `j` holds the flat diagram `E j`. -/
def circles (D : BoxedDiagram o e n) (Ω : MarkedPoints o (colourMult e n) l)
    (s : (P.cable (colourMult e n)).State) (E : ∀ j, TemperleyLiebB.Diagram (l j) (l j)) : ℕ :=
  ((D.1 Ω).smoothing fun
    | Sum.inl x => crossingSmoothing (D.2 x) (s x)
    | Sum.inr j => Smoothing.ofDiagram (E j)).loopCount

/-- The bracket of a picture: a crossing is its `0`-smoothing minus `q` times its `1`-smoothing, a
box holds the Jones–Wenzl idempotent on its strands, and a circle counts `q + q⁻¹`. -/
noncomputable def bracket (D : BoxedDiagram o e n) (Ω : MarkedPoints o (colourMult e n) l) :
    RatFunc ℚ :=
  ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (l j) (l j),
    (-RatFunc.X) ^ (Finset.univ.filter fun x => s x = true).card *
      (∏ j, (TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (l j)).repr
        (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (l j)) (E j)) *
      (RatFunc.X + RatFunc.X⁻¹) ^ circles D Ω s E

theorem circles_eq (D : BoxedDiagram o e n) (Ω : MarkedPoints o (colourMult e n) l)
    (s : (P.cable (colourMult e n)).State) (E : ∀ j, TemperleyLiebB.Diagram (l j) (l j)) :
    circles D Ω s E = ((D.1 Ω).smoothing (stateHoles D s E)).loopCount :=
  congrArg (fun f => ((D.1 Ω).smoothing f).loopCount) (funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl)

theorem bracket_eq (D : BoxedDiagram o e n) (Ω : MarkedPoints o (colourMult e n) l) :
    bracket D Ω = pictureBracket D Ω := by
  simp only [bracket, pictureBracket, circles_eq]

end Bracket

/-- **The circle of colour `c`** becomes `c` circles, wherever and however often it is marked. -/
theorem circles_circle : ∀ (c r : ℕ) (l : Fin r → ℕ) (Ω : MarkedPoints (unlinkOrientation 1
      fun _ => true) (colourMult circleComponents fun _ => c) l) (s : ((unlink 1).cable _).State),
    circles (cutCable circleComponents fun _ => c) Ω s (fun j => TemperleyLiebB.Diagram.id (l j)) =
      c := fun c r l Ω s =>
  haveI : IsEmpty (unlink 1).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  (circles_eq _ _ _ _).trans (numStateCircles_circle c r l Ω s)

section Straight

open KauffmanLinsSanity

/-- **With straight strands in all boxes** the picture has in every state the circles of the cable:
the parallel strands go on through the boxes, none is lost and none is left beside them, and the
right strands are on top. -/
theorem circles_straight : ∀ (P : PD) (o : P.Orientation) (k : ℕ) (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (s : (P.cable (colourMult e n)).State),
    circles (cutCable e n) (cutMarks e n hn cut) s (fun j => TemperleyLiebB.Diagram.id (n j)) =
      (P.cable (colourMult e n)).numCircles s := by
  intro P o k e n hn cut s
  let Q := P.cable (colourMult e n)
  let D := ArcDiagram.cutBands _ _ (isParallel_cutBand e n hn cut).isCut
  let E := ArcDiagram.boxParts (fun _ : Fin Q.numCrossings => 4) n
  let G := strandParts (k := k) Q s
  let S := stateHoles (cutCable (o := o) e n) s fun j => TemperleyLiebB.Diagram.id (n j)
  have hE : ∀ i : Fin Q.numCrossings ⊕ₗ Fin k,
      ∃ f : (Σ _ : Fin (ArcDiagram.holeCount _ _ i), Fin 0) ≃ Fin 0,
        ((E i).subst (G i)).reindex f = (S i).toArcDiagram
    | Sum.inl _ => ⟨emptyHoles 1, ArcDiagram.subst_reindex_radial _ _⟩
    | Sum.inr _ => ⟨emptyHoles 0, ArcDiagram.subst_reindex_closed _ _ _⟩
  choose f hf using hE
  have h1 : (D.smoothing S).loopCount = ((D.subst E).subst fun x => G x.1 x.2).loops := by
    rw [← ArcDiagram.subst_loops_toArcDiagram, show (fun i => (S i).toArcDiagram) =
      fun i => ((E i).subst (G i)).reindex (f i) from funext fun i => (hf i).symm]
    exact (congrArg ArcDiagram.loops
        (ArcDiagram.subst_reindex f D fun i => (E i).subst (G i))).trans
      (congrArg ArcDiagram.loops (ArcDiagram.subst_assoc D E G)).symm
  have h2 : (D.subst E).reindex (ArcDiagram.boxSlot _ _) = ArcDiagram.ofPD Q :=
    ArcDiagram.eq_reindex_subst_of_joinEnd D E _ _ ArcDiagram.joinEnd_pair_boxParts
      ((cable_loops_eq_sum_cutBand e _ _ cut).trans ArcDiagram.subst_loops_boxParts.symm)
  have h3 : ((ArcDiagram.ofPD Q).subst fun c =>
      (ArcDiagram.stateSmoothings Q s c).toArcDiagram).loops =
        ((D.subst E).subst fun x => G x.1 x.2).loops := by
    rw [← h2]
    exact congrArg ArcDiagram.loops
      (ArcDiagram.reindex_subst (ArcDiagram.boxSlot _ _) (D.subst E) fun x => G x.1 x.2)
  rw [circles_eq]
  change ((atCutPoints (cutCable e n) hn cut).smoothing S).loopCount = _
  rw [cutCable_eq]
  refine h1.trans (h3.symm.trans ?_)
  rw [ArcDiagram.subst_loops_toArcDiagram, ← CircleSanity.card_circle]
  exact (Fintype.card_congr (ArcDiagram.circleLoopEquiv Q s)).symm

end Straight

/-! ### Values -/

section Values

open LaurentPolynomial

/-- The bracket without the shifts by the signs of the crossings of the cable. -/
theorem bracket_cutMarks {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) {a : ℕ}
    (ha : cableNumPositive P o (colourMult e n) = a)
    (hb : cableNumNegative P o (colourMult e n) = 0) :
    bracket (cutCable e n) (cutMarks e n hn cut) = RatFunc.X⁻¹ ^ a * kauffmanLins e n hn cut := by
  rw [kauffmanLins_eq_pictureBracket, ha, hb, bracket_eq, pow_zero, one_mul, Nat.cast_zero,
    mul_zero, sub_zero, zpow_natCast, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero,
    one_pow, one_mul]

/-- One marked point on the circle is the default. -/
theorem cutMarks_circle {m : ℕ} (hm : 0 < m) :
    cutMarks circleComponents (fun _ => m) (fun _ => hm) circleCut = circleMarks m 1 Nat.one_pos :=
  Subtype.ext (funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl)

/-- **The circle of colour `c`** has the quantum integer `c + 1`,
`q ^ c + q ^ (c - 2) + ⋯ + q ^ (-c)`. -/
theorem bracket_circle (c : ℕ) (hc : 0 < c) :
    bracket (cutCable circleComponents fun _ => c) (circleMarks c 1 Nat.one_pos) =
      ∑ i ∈ Finset.range (c + 1), RatFunc.X ^ ((c : ℤ) - 2 * i) := by
  rw [← cutMarks_circle hc, bracket_cutMarks (a := 0) _ _ _ _ rfl rfl, pow_zero, one_mul]
  exact KauffmanLinsSanity.kauffmanLins_circle_colour c hc

/-- The right-handed trefoil cut on one arc. -/
def trefoilCut : trefoilRight.CutPoints trefoilRightOrientation :=
  ColouredHomologySanity.oneCut trefoilRight _ (⟨0, by decide⟩, 2) (by decide +kernel) (by decide)

/-- **The right-handed trefoil of colour two**: in `t = q ^ 2`, up to a power of `t`, the value
`t + 1 + t⁻¹` of the circle times the reduced coloured Jones polynomial. -/
theorem bracket_trefoil :
    let t : RatFunc ℚ := RatFunc.X ^ 2
    bracket (cutCable trefoilEquiv fun _ => 2)
        (cutMarks trefoilEquiv (fun _ => 2) (fun _ => Nat.two_pos) trefoilCut) =
      t⁻¹ ^ 3 * ((t + 1 + t⁻¹) * (t ^ 2 + t ^ 5 - t ^ 7 + t ^ 8 - t ^ 9 - t ^ 10 + t ^ 11)) := by
  intro t
  obtain ⟨p, h1, h2⟩ := KauffmanLinsSanity.exists_kauffmanLins_eq_multiColoredJones trefoilEquiv
    trefoilCut 2 Nat.two_pos
  rw [LinkPoly.KauffmanBracketSanity.writhe_trefoilRight,
    LinkPoly.MultiColoredJonesSanity.multiColoredJones_eq_mul_coloredJones _ _
      (Fintype.card_congr trefoilEquiv),
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilRight_three] at h2
  have h3 : p = (T 2 + 1 + T (-2)) *
      (T 10 + T 16 - T 20 + T 22 - T 24 - T 26 + T 28) :=
    KauffmanLinsSanity.eval₂_neg_inv_sq_injective (h2.trans (by
      have hu : -(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 =
          ((-1) ^ 1 * (isUnit_T (R := ℤ) 1).unit ^ 2)⁻¹ := by
        rw [pow_one, neg_one_mul, inv_neg, inv_pow]
      simp only [map_mul, map_add, map_sub, map_one, eval₂_T, hu, inv_zpow',
        LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow]
      norm_num only [Int.natAbs_neg, one_mul, Nat.cast_ofNat, pow_one]
      norm_num only [mul_add, add_mul, mul_sub, sub_mul, ← T_add, mul_one, one_mul, T_zero]
      abel))
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [bracket_cutMarks (a := 12) _ _ _ _ (by decide +kernel) (by decide +kernel), h1, h3]
  simp only [map_mul, map_add, map_sub, map_one, eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  simp only [zpow_neg, zpow_ofNat, t]
  field_simp

/-- **The positive Hopf link with the colours one and two**: `q ^ 2` times the quantum integer
six. -/
theorem bracket_hopf :
    bracket (cutCable hopfEquiv ![1, 2]) (cutMarks hopfEquiv ![1, 2] (by decide) hopfPosCut) =
      RatFunc.X ^ 2 * ∑ i ∈ Finset.range 6, RatFunc.X ^ (2 * (i : ℤ) - 5) := by
  rw [bracket_cutMarks (a := 4) _ _ _ _ (by decide +kernel) (by decide +kernel),
    KauffmanLinsSanity.hopf_one_two, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hX,
    ← zpow_add₀ hX]
  exact congrArg _ (by push_cast; ring)

end Values

/-! ### The complex that the picture represents -/

section Complexes

open CategoryTheory

section Boxes

variable (R : Type) [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
  {n : Fin k → ℕ} {c : ComplexShape ℤ} (hc : StepsByOne c) {r r' : ℕ} {l : Fin r → ℕ}
  {l' : Fin r' → ℕ}

variable {e} in
/-- What is put into the holes of a picture: into that of a crossing its two smoothings with their
saddle, as the strand on top says, and into a box the projector on its strands. -/
noncomputable def pictureHoles (D : BoxedDiagram o e n) (l : Fin r → ℕ) :
    ∀ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r,
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) l i))) c
  | Sum.inl x => crossingHole R (rel_next_of_stepsByOne hc 0) (D.2 x)
  | Sum.inr j => categorifiedProjector R hc (l j)

variable {e} in
/-- They are bounded above. -/
theorem boundedAbove_pictureHoles (D : BoxedDiagram o e n) (l : Fin r → ℕ) :
    ∀ i, boundedAbove (pictureHoles R hc D l i)
  | Sum.inl _ => boundedAbove_crossingHole R _ _
  | Sum.inr _ => boundedAbove_categorifiedProjector R hc _

/-- The complex that the picture at the marked points `Ω` represents. -/
noncomputable def picture (Ω : MarkedPoints o (colourMult e n) l) :
    HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  ((cutCable e n).1 Ω).aboveComplexOp (isDrawable_marks e n Ω) hc
    (pictureHoles R hc (cutCable (o := o) e n) l) (boundedAbove_pictureHoles R hc _ l)

/-- The complex of the cable: the crossings are replaced by their smoothings and saddles. -/
noncomputable def cableComplex (n : Fin k → ℕ) : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  (ArcDiagram.ofPD (P.cable (colourMult e n))).aboveComplexOp (ArcDiagram.isDrawable_ofPD _) hc
    (fun x => crossingHole R (rel_next_of_stepsByOne hc 0) ((P.cable (colourMult e n)).oddOver x))
    fun _ => boundedAbove_crossingHole R _ _

/-- **The complex that the picture represents** is the coloured complex: nothing else of the cable
enters into that. -/
theorem colouredComplex_eq_picture (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (Ω : MarkedPoints o (colourMult e n) l) :
    colouredComplex R e n hn cut hc ⟨r, l, Ω⟩ = picture R e hc Ω :=
  (pictureComplex_eq R e n hn cut hc Ω).symm

/-- **Projector isotopy**: neither the places of the boxes nor their number matter.  A projector
slides over and under the other strands and absorbs the others on its component. -/
theorem nonempty_homotopyEquiv_picture (hn : ∀ i, 0 < n i) (Ω : MarkedPoints o (colourMult e n) l)
    (Ω' : MarkedPoints o (colourMult e n) l') :
    Nonempty (HomotopyEquiv (picture R e hc Ω) (picture R e hc Ω')) := by
  obtain ⟨cut⟩ := CutPointsSanity.nonempty_cutPoints P o
  rw [← colouredComplex_eq_picture R e hc hn cut Ω, ← colouredComplex_eq_picture R e hc hn cut Ω']
  exact nonempty_homotopyEquiv_colouredComplex_marks hn cut ⟨r, l, Ω⟩ hc ⟨r', l', Ω'⟩

/-- With one colour on all components their numbering does not matter either. -/
theorem nonempty_homotopyEquiv_numbering {m : ℕ} (hm : 0 < m) (e' : P.Component ≃ Fin k)
    (Ω : MarkedPoints o (colourMult e fun _ => m) l)
    (Ω' : MarkedPoints o (colourMult e' fun _ => m) l') :
    Nonempty (HomotopyEquiv (picture R e hc Ω) (picture R e' hc Ω')) := by
  have hn : ∀ _ : Fin k, 0 < m := fun _ => hm
  obtain ⟨cut⟩ := CutPointsSanity.nonempty_cutPoints P o
  obtain ⟨f⟩ := nonempty_homotopyEquiv_picture R e hc hn Ω (cutMarks e _ hn cut)
  obtain ⟨f'⟩ := nonempty_homotopyEquiv_picture R e' hc hn (cutMarks e' _ hn cut) Ω'
  have h := FurtherTheory.ColouredLink.nonempty_homotopyEquiv_colouredComplex_cutPoints R hm e e'
    cut cut hc
  rw [colouredComplex_eq_picture, colouredComplex_eq_picture] at h
  obtain ⟨g⟩ := h
  exact ⟨f.trans (g.trans f')⟩

/-- **Straight strands in all boxes give the cable back**, when the crossings of the cable are put
into the other holes, with the strands above and below that they have there. -/
theorem nonempty_iso_cableComplex (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    Nonempty ((cutCable e n hn cut).aboveComplexOp (isDrawable_cutCable e n hn cut) hc
        (cableHoles R (P.cable (colourMult e n)) n (rel_next_of_stepsByOne hc 0) fun j =>
          diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (n j))))
        (boundedAbove_cableHoles R _ n _ fun _ => boundedAbove_diagramComplex R c _) ≅
      cableComplex R e hc n) :=
  FurtherNotions.CutCable.nonempty_iso_cableComplex R e n hn cut hc

/-- **Colour one is the link itself**: the projector on one strand is the strand, so with projectors
in the boxes the complex is that of the cable with one strand for each component. -/
theorem nonempty_homotopyEquiv_colour_one [Nontrivial R]
    (Ω : MarkedPoints o (colourMult e fun _ => 1) l) :
    Nonempty (HomotopyEquiv (picture R e hc Ω) (cableComplex R e hc fun _ => 1)) := by
  have hn : ∀ _ : Fin k, 0 < 1 := fun _ => Nat.one_pos
  obtain ⟨cut⟩ := CutPointsSanity.nonempty_cutPoints P o
  obtain ⟨f⟩ := nonempty_homotopyEquiv_picture R e hc hn Ω (cutMarks e _ hn cut)
  obtain ⟨g⟩ := nonempty_homotopyEquiv_cableComplex R e cut hc hn
  exact ⟨f.trans g⟩

/-- **The two directions of differentials**: with falling ones the complex of the mirror image is
the dual of that with rising ones, up to shifts by the number of crossings of the cable. -/
theorem nonempty_homotopyEquiv_mirror (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (hd : StepsByOne (ComplexShape.down ℤ)) (hu : StepsByOne (ComplexShape.up ℤ)) :
    Nonempty (HomotopyEquiv
      (FurtherTheory.CobordismDual.dualComplex (picture (P := P.mirror) R e hd
        (cutMarks (P := P.mirror) e n hn (mirrorCut cut))) : CochainComplex _ ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R 0 (-(P.cable (colourMult e n)).numCrossings))
        (-(P.cable (colourMult e n)).numCrossings) hu (picture R e hu (cutMarks e n hn cut)))) :=
  (congrArg₂ (fun K L => Nonempty (HomotopyEquiv
      (FurtherTheory.CobordismDual.dualComplex K : CochainComplex _ ℤ) (shiftedComplex _ _ hu L)))
    (colouredComplex_eq_picture (P := P.mirror) R e hd hn (mirrorCut cut) _)
    (colouredComplex_eq_picture R e hu hn cut _)).mp
      (nonempty_homotopyEquiv_dualComplex_mirror e n hn cut hd hu)

end Boxes

/-- **The picture belongs to the coloured framed link**: for diagrams of isotopic framed links, with
boxes anywhere, the complexes have the same homology after the shifts by the signs. -/
theorem nonempty_homologyPart_iso_of_isotopic {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {k : ℕ} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin k}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsotopicB L')
    (hP : P.IsBlackboardDiagramOf o L e) (hP' : P'.IsBlackboardDiagramOf o' L' e')
    {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {r r' : ℕ} {l : Fin r → ℕ} {l' : Fin r' → ℕ}
    (Ω : MarkedPoints o (colourMult e n) l) (Ω' : MarkedPoints o' (colourMult e' n) l')
    (hu : StepsByOne (ComplexShape.up ℤ)) (i j : ℤ) :
    Nonempty (homologyPart (o := o) e n (picture ℚ e hu Ω) id i j ≃ₗ[ℚ]
      homologyPart (o := o') e' n (picture ℚ e' hu Ω') id i j) := by
  obtain ⟨cut⟩ := CutPointsSanity.nonempty_cutPoints P o
  obtain ⟨cut'⟩ := CutPointsSanity.nonempty_cutPoints P' o'
  have hf := nonempty_homotopyEquiv_picture ℚ e hu hn Ω (cutMarks e n hn cut)
  have hf' := nonempty_homotopyEquiv_picture ℚ e' hu hn (cutMarks e' n hn cut') Ω'
  rw [← colouredComplex_eq_picture ℚ e hu hn cut (cutMarks e n hn cut)] at hf
  rw [← colouredComplex_eq_picture ℚ e' hu hn cut' (cutMarks e' n hn cut')] at hf'
  obtain ⟨f⟩ := hf
  obtain ⟨f'⟩ := hf'
  have hd : ((ComplexShape.up ℤ).next 0 * ·) = id := funext fun x => by
    rw [(ComplexShape.up ℤ).next_eq' (j := 1) (by simp), one_mul, id]
  have h := ColouredHomologySanity.nonempty_homologyPart_colouredComplex_iso hn hL hP hP' cut cut' i
    j
  rw [hd] at h
  obtain ⟨g⟩ := h
  obtain ⟨a⟩ := ColouredHomologySanity.nonempty_homologyPart_iso (o := o) e n f id i j
  obtain ⟨a'⟩ := ColouredHomologySanity.nonempty_homologyPart_iso (o := o') e' n f' id i j
  exact ⟨a.toLinearEquiv ≪≫ₗ g ≪≫ₗ a'.toLinearEquiv⟩

/-- **A second box changes nothing**: with projectors at two marked points the circle has the
complex of the circle with one, up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_two_marks (R : Type) [CommRing R] {m : ℕ} (hm : 0 < m)
    {c : ComplexShape ℤ} (hc : StepsByOne c) :
    Nonempty (HomotopyEquiv (picture R circleComponents hc (circleMarks m 2 Nat.two_pos))
      (picture R circleComponents hc (circleMarks m 1 Nat.one_pos))) :=
  nonempty_homotopyEquiv_picture R circleComponents hc (fun _ => hm) _ _

/-- **The circle of colour two** represents the trace of Cooper and Krushkal's projector: two
circles, then one circle shifted by `1`, `3`, `5` and so on. -/
theorem nonempty_homotopyEquiv_circle_two (R : Type) [CommRing R]
    (hd : StepsByOne (ComplexShape.down ℤ)) :
    Nonempty (HomotopyEquiv (picture R circleComponents hd (circleMarks 2 1 Nat.one_pos))
      (Mat_.sequenceComplex (FurtherTheory.ColouredCircle.loopObj R)
        (FurtherTheory.ColouredCircle.loopDiff R)
        (FurtherTheory.ColouredCircle.loopDiff_comp R))) := by
  rw [← cutMarks_circle Nat.two_pos, ← colouredComplex_eq_picture R _ hd (fun _ => Nat.two_pos)
    circleCut]
  exact ColouredHomologySanity.nonempty_homotopyEquiv_circle_two_falling R

end Complexes

/-! ### The closed case of the coloured tangle category -/

/-- The kink as an oriented tangle diagram without ends, an object of
`BarNatan.OrientedTangleDiagram.ColouredTangleCategory`, directed as `Example.kinkOrientation`. -/
def closedKink : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![1, 0, 3, 2] (fun _ => true) 3 ![0, 1, 0, 2] 0
  start := OrientedTangleDiagram.tableStart 0 1 ![false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The holes of the cable in that category, the small crossings of the one grid smoothed by `σ`
and the boxes filled with straight strands. -/
def tangleFilling (σ : Fin 2 → Fin 2 → Bool) :
    ∀ c, Smoothing (closedKink.colouredSizes 2 c)
  | Sum.inl x => (gridArcs 2).smoothing fun c =>
      crossingSmoothing (closedKink.oddOver x) (σ (ofLex c).1 (ofLex c).2)
  | Sum.inr _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 2)

/-- The holes of the cut cable of the kink, filled alike. -/
def cutFilling (σ : Fin 2 → Fin 2 → Bool) :
    ∀ i : Fin (kink.cable (colourMult kinkEquiv ![2])).numCrossings ⊕ₗ Fin 1,
      Smoothing (ArcDiagram.cutSizes (fun _ => 4) ![2] i)
  | Sum.inl x => crossingSmoothing ((kink.cable (colourMult kinkEquiv ![2])).oddOver x)
      (σ ⟨(kink.cableTriple _ x).2.1 % 2, Nat.mod_lt _ Nat.two_pos⟩
        ⟨(kink.cableTriple _ x).2.2 % 2, Nat.mod_lt _ Nat.two_pos⟩)
  | Sum.inr _ => Smoothing.ofDiagram (TemperleyLiebB.Diagram.id _)

/-- The holes of the grid. -/
def gridHoles : List (Fin 2 ×ₗ Fin 2) :=
  [toLex (0, 0), toLex (0, 1), toLex (1, 0), toLex (1, 1)]

/-- The holes of the cable in that category: the grid and a box on each arc. -/
def tangleHoles : List (Fin closedKink.numCrossings ⊕ₗ closedKink.ArcBox) :=
  [Sum.inlₗ ⟨0, Nat.one_pos⟩, Sum.inrₗ (Sum.inlₗ ⟨⟨1, by decide⟩, rfl⟩),
    Sum.inrₗ (Sum.inlₗ ⟨⟨2, by decide⟩, rfl⟩)]

/-- The number of circles of the cable in that category, computed from the circles in the grid. -/
theorem loopCount_tangle (σ : Fin 2 → Fin 2 → Bool) :
    ((closedKink.colouredArcs 2).smoothing (tangleFilling σ)).loopCount =
      circleCount tangleHoles (closedKink.colouredArcs 2) (tangleFilling σ) (Sum.elim
        (fun x => circleCount gridHoles (gridArcs 2) (fun c =>
          crossingSmoothing (closedKink.oddOver x) (σ (ofLex c).1 (ofLex c).2)) fun _ => 0)
        fun _ => 0) := by
  have h : ∀ i, ∃ j : Fin 3, tangleHoles[j] = i := by decide +kernel
  refine loopCount_smoothing (fun i => ?_) (by decide +kernel) _ _ fun i => ?_
  · obtain ⟨j, rfl⟩ := h i
    exact List.getElem_mem _
  · rcases i with i | i
    · exact loopCount_smoothing (by decide +kernel) (by decide +kernel) _ _ fun _ => rfl
    · rfl

/-- The crossing `(0, a, b)` of the cable is the small crossing in the column `a` and the row `b`
of the grid: with straight boxes the cut cable, with its one box, and the tangle cable, with one
box on each arc, close up into equally many circles in mixed and in pure states. -/
theorem loopCount_closedKink :
    ∀ σ ∈ [fun _ _ => false, fun (a b : Fin 2) => decide (a ≠ b),
        fun (a b : Fin 2) => decide (a = 0 ∧ b = 1)],
      ((cutCable kinkEquiv ![2] two_pos' kinkCut).smoothing (cutFilling σ)).loopCount =
        ((closedKink.colouredArcs 2).smoothing (tangleFilling σ)).loopCount := by
  simp only [loopCount_cut, loopCount_tangle]
  decide +kernel

end CutCableSanity

end PD

end Diagram
