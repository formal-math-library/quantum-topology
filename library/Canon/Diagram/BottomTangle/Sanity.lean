/-
Tests for sliced diagrams of bottom tangles.
-/
import Canon.Diagram.BottomTangle
import Canon.Diagram.Linking
import Canon.Diagram.Sliced
import Canon.Lemmas.Diagram.BottomLinkingSymm
import Canon.Lemmas.Diagram.BottomWords
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Canon.Lemmas.Checks.Diagram.BottomTangleArcs
import Canon.Lemmas.Links3.Diagram.ClosureLinkingMatrix

/-!
# Tests for sliced diagrams of bottom tangles

* examples of diagrams of bottom tangles: the trivial ones, the curls, the clasp;
* words that are not diagrams of bottom tangles: a wrong number of components, arcs that join the
  wrong end points (nested or crossed), a closed component, ends at the top;
* a word is a diagram of a bottom tangle exactly when its drawn curve consists of arcs that join
  the end points `2 * i` and `2 * i + 1`;
* the beads read along the components of the curls and of the clasp;
* the linking matrices of these examples: the framing `±1` of a curl and the linking number `∓1`
  of the two arcs of a clasp, and, for a curl or a clasp drawn beside a trivial arc, the place of
  these entries in the matrix, which shows that the components are counted from the left; two
  clasps side by side, whose rows contain two crossings, of different arcs; the linking numbers `2`,
  `0`, `0` of three arcs, two of which cross four times with the same sign;
* the curl that runs through a minimum, whose arc passes its crossing once upwards and once
  downwards: a `crossPos` crossing that is negative, so that the framing is not the number of
  `crossPos` minus the number of `crossNeg`;
* the linking matrix of every word is symmetric;
* the closure of a diagram of a bottom tangle is a sliced link diagram with `n` more pieces, and the
  linking matrix of the word is that of the closure as a framed link in the 3-sphere;
* on the closures of the clasp and of the curls, directed as the tangle, the entries of the
  linking matrix are the linking numbers and writhes that `Diagram.PD.linking` reads off the code
  `Diagram.Sliced.toPD` of the closure, also for the curl through a minimum; the direction induced
  by the tangle is an orientation of these codes, and every dart of the closed clasp lies on
  exactly one of its two arcs.
-/

namespace Diagram.Sliced.BottomTangleSanity

open Elementary BottomWord

/-! ### Examples and non-examples of diagrams of bottom tangles -/

/-- The empty word is the diagram of the bottom tangle without components. -/
theorem isBottomTangle_nil : IsBottomTangle [] 0 := by decide

/-- One maximum is a diagram of the trivial one-component bottom tangle. -/
theorem isBottomTangle_trivial_one : IsBottomTangle (trivial 1) 1 := by decide

/-- Two maxima side by side form a diagram of a two-component bottom tangle. -/
theorem isBottomTangle_trivial_two : IsBottomTangle (trivial 2) 2 := by decide

/-- Three maxima side by side form a diagram of a three-component bottom tangle. -/
theorem isBottomTangle_trivial_three : IsBottomTangle (trivial 3) 3 := by decide

/-- The arc with a positive curl is a diagram of a one-component bottom tangle. -/
theorem isBottomTangle_kink : IsBottomTangle kink 1 := by decide

/-- The arc with a negative curl is a diagram of a one-component bottom tangle. -/
theorem isBottomTangle_kinkNeg : IsBottomTangle kinkNeg 1 := by decide

/-- The clasp is a diagram of a two-component bottom tangle. -/
theorem isBottomTangle_clasp : IsBottomTangle clasp 2 := by decide

/-- The arc with three crossings, whose closure is a trefoil, is a diagram of a one-component
bottom tangle. -/
theorem isBottomTangle_trefoil : IsBottomTangle trefoil 1 := by decide

/-- The number of components is determined by the word: a diagram of an `n`-component bottom
tangle has `2 * n` ends at the bottom. -/
theorem isBottomTangle_components {w : List (List Elementary)} {n m : ℕ}
    (h : IsBottomTangle w n) (h' : IsBottomTangle w m) : n = m := by
  have h1 : IsSliced w (2 * n) 0 := h.1
  have h2 : IsSliced w (2 * m) 0 := h'.1
  have key : ∀ (w : List (List Elementary)) (a b t : ℕ),
      IsSliced w a t → IsSliced w b t → a = b := by
    intro w
    induction w with
    | nil =>
      intro a b t ha hb
      have ha' : a = t := ha
      have hb' : b = t := hb
      omega
    | cons r w ih =>
      intro a b t ha hb
      exact ih a b _ ha.2 hb.2
  have := key w _ _ _ h1 h2
  omega

/-- The clasp has two components, not one. -/
theorem not_isBottomTangle_clasp_one : ¬ IsBottomTangle clasp 1 := by decide

/-- Two nested arcs, the outer one joining the end points `0` and `3`, do not form a bottom
tangle: each arc of a bottom tangle joins two neighbouring end points. -/
theorem not_isBottomTangle_nested : ¬ IsBottomTangle [[max], [id, max, id]] 2 := by decide

/-- The first arc joins the neighbouring end points `0` and `1`, but the other two are nested: they
join `2` to `5` and `3` to `4`.  This is not a bottom tangle, for the condition concerns every arc
and not only the first. -/
theorem not_isBottomTangle_nested_right :
    ¬ IsBottomTangle [[max, max], [id, id, id, max, id]] 3 := by decide

/-- Two arcs that cross once, joining the end points `0`, `2` and `1`, `3`, do not form a bottom
tangle. -/
theorem not_isBottomTangle_crossed : ¬ IsBottomTangle [[max, max], [id, crossPos, id]] 2 := by
  decide

/-- An arc together with a closed circle is not a bottom tangle: a bottom tangle consists of arcs
only. -/
theorem not_isBottomTangle_circle : ¬ IsBottomTangle [[max], [min], [max]] 1 := by decide

/-- Two vertical strands are not a bottom tangle: all end points lie on the bottom line. -/
theorem not_isBottomTangle_strands : ¬ IsBottomTangle [[id, id]] 1 := by decide

/-- A word whose rows do not fit together is not a diagram of a bottom tangle. -/
theorem not_isBottomTangle_misfit : ¬ IsBottomTangle [[max], [id, id, id]] 1 := by decide

open Checks.BottomTangleArcs in
/-- A word with `2 * n` ends at the bottom and none at the top is a diagram of a bottom tangle
exactly when, for every `i < n`, the ends `2 * i` and `2 * i + 1` lie on one component of the drawn
curve, and every piece lies on one of these components. -/
theorem isBottomTangle_iff_joined (w : List (List Elementary)) (n : ℕ) :
    IsBottomTangle w n ↔ IsSliced w (2 * n) 0 ∧
      (∀ i < n, Joined w (w.length - 1, false, 2 * i) (w.length - 1, false, 2 * i + 1)) ∧
      ∀ z, IsEnd w z → ∃ i < n, Joined w (w.length - 1, false, 2 * i) z :=
  isBottomTangle_iff w n

/-! ### Beads along the components -/

/-- There is one list of beads for each component. -/
theorem length_bottomBeads (w : List (List Elementary)) (n : ℕ) : (bottomBeads w n).length = n := by
  simp [bottomBeads]

/-- The trivial bottom tangle carries no beads. -/
theorem bottomBeads_trivial_two : bottomBeads (trivial 2) 2 = [[], []] := by decide

/-- Followed against its direction, the arc with a positive curl runs upwards through the
crossing as the undercrossing strand, over a maximum from left to right, and upwards through the
same crossing as the overcrossing strand. -/
theorem bottomBeads_kink :
    bottomBeads kink 1 =
      [[Sum.inl ((1, 1), false, false, true), Sum.inr true,
        Sum.inl ((1, 1), true, false, true)]] := by
  decide

/-- In the arc with a negative curl the strand met first is the overcrossing one. -/
theorem bottomBeads_kinkNeg :
    bottomBeads kinkNeg 1 =
      [[Sum.inl ((1, 1), true, true, true), Sum.inr true,
        Sum.inl ((1, 1), false, true, true)]] := by
  decide

/-- In the clasp the first component, followed against its direction, runs upwards under the
second one and then upwards over it; the second component runs downwards under the first one and
then downwards over it.  Each crossing is met once by each component. -/
theorem bottomBeads_clasp :
    bottomBeads clasp 2 =
      [[Sum.inl ((1, 1), false, false, true), Sum.inl ((2, 1), true, false, true)],
        [Sum.inl ((2, 1), false, false, false), Sum.inl ((1, 1), true, false, false)]] := by
  decide

/-! ### Linking matrices -/

/-- The trivial bottom tangle has zero linking matrix. -/
theorem bottomLinkingMatrix_trivial_two : bottomLinkingMatrix (trivial 2) 2 = 0 := by decide

/-- A positive curl gives the framing `1`. -/
theorem bottomLinkingMatrix_kink : bottomLinkingMatrix kink 1 = !![1] := by decide

/-- A negative curl gives the framing `-1`. -/
theorem bottomLinkingMatrix_kinkNeg : bottomLinkingMatrix kinkNeg 1 = !![-1] := by decide

/-- The framing of a curl does not depend on the side on which the curl is drawn. -/
theorem bottomLinkingMatrix_kink_left :
    bottomLinkingMatrix [[max, max], [id, crossPos, id], [min, id, id]] 1 = !![1] := by decide

/-- The arc with a curl that runs through a minimum is a diagram of a one-component bottom
tangle. -/
theorem isBottomTangle_curl : IsBottomTangle curl 1 := by decide

/-- Followed against its direction, the arc with a curl through a minimum is directed upwards at
its first passage through the crossing, runs through the minimum from left to right, and is
directed downwards at its second passage through the same crossing. -/
theorem bottomBeads_curl :
    bottomBeads curl 1 =
      [[Sum.inl ((1, 1), false, false, true), Sum.inr false,
        Sum.inl ((1, 1), true, false, false)]] := by
  decide

/-- A `crossPos` crossing through which one arc runs once upwards and once downwards is a negative
crossing: the curl through a minimum has the framing `-1`, although its word has one `crossPos`
and no `crossNeg`.  The sign of a crossing of a component with itself depends on the two
directions, as the sign of a crossing of two components does. -/
theorem bottomLinkingMatrix_curl : bottomLinkingMatrix curl 1 = !![-1] := by decide

/-- With a `crossNeg` crossing the curl through a minimum has the framing `1`. -/
theorem bottomLinkingMatrix_curl_crossNeg :
    IsBottomTangle [[max, max], [id, crossNeg, id], [id, min, id]] 1 ∧
      bottomLinkingMatrix [[max, max], [id, crossNeg, id], [id, min, id]] 1 = !![1] := by
  decide

/-- The linking matrix of every word is symmetric: the two legs of a crossing record the same
kind of crossing and the two directions enter the sign symmetrically, so a crossing counts the
same whichever of its two strands is named first. -/
theorem isSymm_bottomLinkingMatrix (w : List (List Elementary)) (n : ℕ) :
    (bottomLinkingMatrix w n).IsSymm :=
  Matrix.IsSymm.ext fun i j => bottomLinkingMatrix_symm w n j i

/-- In the clasp both components are `0`-framed and their linking number is `-1`: the two
crossings are `crossPos` crossings of an upward strand with a downward strand, hence negative. -/
theorem bottomLinkingMatrix_clasp : bottomLinkingMatrix clasp 2 = !![0, -1; -1, 0] := by decide

/-- Changing both crossings of the clasp changes the sign of the linking number. -/
theorem bottomLinkingMatrix_claspNeg : bottomLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] := by decide

/-- The arc with three `crossNeg` crossings of two downward strands has the framing `-3`, the
writhe of the standard diagram of the left-handed trefoil. -/
theorem bottomLinkingMatrix_trefoil : bottomLinkingMatrix trefoil 1 = !![-3] := by decide

/-- Changing one crossing of the clasp gives two arcs with linking number `0`, each of them still
`0`-framed. -/
theorem bottomLinkingMatrix_clasp_changed :
    bottomLinkingMatrix [[max, max], [id, crossPos, id], [id, crossNeg, id]] 2 = 0 := by decide

/-- A curl on the first arc beside a trivial second arc: the framing `1` stands in the entry
`(0, 0)`.  The components are counted from the left, so the entry of the curl is the first
diagonal entry and not the last one. -/
theorem isBottomTangle_kink_trivial :
    IsBottomTangle [[max, max, max], [id, crossPos, id, id, id], [id, id, min, id, id]] 2 ∧
      bottomLinkingMatrix [[max, max, max], [id, crossPos, id, id, id], [id, id, min, id, id]] 2 =
        !![1, 0; 0, 0] := by
  decide

/-- A trivial first arc beside a curl on the second arc: the framing `1` stands in the entry
`(1, 1)`. -/
theorem isBottomTangle_trivial_kink :
    IsBottomTangle [[max, max, max], [id, id, id, crossPos, id], [id, id, id, id, min]] 2 ∧
      bottomLinkingMatrix [[max, max, max], [id, id, id, crossPos, id], [id, id, id, id, min]] 2 =
        !![0, 0; 0, 1] := by
  decide

/-- The clasp beside a trivial third arc: the linking number `-1` stands in the entries `(0, 1)`
and `(1, 0)`, those of the two arcs on the left. -/
theorem isBottomTangle_clasp_trivial :
    IsBottomTangle [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]] 3 ∧
      bottomLinkingMatrix [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]]
        3 = !![0, -1, 0; -1, 0, 0; 0, 0, 0] := by
  decide

/-- A trivial first arc beside the clasp: the linking number `-1` stands in the entries `(1, 2)`
and `(2, 1)`, those of the two arcs on the right. -/
theorem isBottomTangle_trivial_clasp :
    IsBottomTangle [[max, max, max], [id, id, id, crossPos, id], [id, id, id, crossPos, id]] 3 ∧
      bottomLinkingMatrix [[max, max, max], [id, id, id, crossPos, id], [id, id, id, crossPos, id]]
        3 = !![0, 0, 0; 0, 0, -1; 0, -1, 0] := by
  decide

/-- Two clasps side by side, with two crossings in each row: the linking number `-1` stands in the
entries of the two arcs of each clasp, and arcs of different clasps are not linked.  Two crossings
of one row are different crossings. -/
theorem isBottomTangle_clasp_clasp :
    IsBottomTangle [[max, max, max, max], [id, crossPos, id, id, crossPos, id],
        [id, crossPos, id, id, crossPos, id]] 4 ∧
      bottomLinkingMatrix [[max, max, max, max], [id, crossPos, id, id, crossPos, id],
          [id, crossPos, id, id, crossPos, id]] 4 =
        !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0] := by
  decide

/-- A diagram of a three-component bottom tangle: the first two arcs cross four times, all four
crossings being `crossNeg` crossings of an upward strand with a downward strand, hence positive;
the third arc crosses the second one twice, with opposite signs, and does not meet the first. -/
def twistedThree : List (List Elementary) :=
  [[max, max, max], [id, crossNeg, id, id, id], [id, crossNeg, id, id, id],
    [id, crossNeg, id, id, id], [id, crossNeg, id, id, id], [id, id, id, crossPos, id],
    [id, id, id, crossNeg, id]]

/-- Four positive crossings between two components give the linking number `2`; two crossings of
opposite signs give the linking number `0`, as do two components without a common crossing; and
the three components are `0`-framed. -/
theorem bottomLinkingMatrix_twistedThree :
    IsBottomTangle twistedThree 3 ∧
      bottomLinkingMatrix twistedThree 3 = !![0, 2, 0; 2, 0, 0; 0, 0, 0] := by
  decide

/-! ### The closure -/

/-- The closure of one maximum is the circle drawn as a maximum above a minimum. -/
theorem closure_trivial_one : closure (trivial 1) 1 = [[max], [min]] := rfl

/-- The closure of a diagram of a bottom tangle is a sliced link diagram: it has no ends. -/
theorem isSliced_closure {w : List (List Elementary)} {n : ℕ} (h : IsBottomTangle w n) :
    IsSliced (closure w n) 0 0 :=
  isSliced_append_singleton h.1 (simpleEnds_replicate_min_true n) 0
    (simpleEnds_replicate_min_false n)

/-- The closure has one piece of strand more for each component. -/
theorem numStrands_closure (w : List (List Elementary)) (n : ℕ) :
    numStrands (closure w n) = numStrands w + n := by
  simp [numStrands, closure, Elementary.isCross]

/-- The closure of the clasp closes both arcs: each of them runs through five pieces of the
clasp, and followed in the closure it runs through one minimum more and comes back to its starting
point, so that the twelve pieces of strands of the closure form two closed components. -/
theorem orbit_closure_clasp :
    (orbit (closure clasp 2) (2, false, 0)).length = 6 ∧
      (orbit (closure clasp 2) (2, false, 2)).length = 6 ∧
      next (closure clasp 2) (3, true, 1) = (2, false, 0) ∧
      next (closure clasp 2) (3, true, 3) = (2, false, 2) ∧ numStrands (closure clasp 2) = 12 := by
  decide

open scoped Manifold ContDiff in
/-- The linking matrix of a bottom tangle is that of its closure: if the framed link `K` in the
3-sphere is the closure of the tangle drawn by `w`, the linking numbers of its components and its
framings are the entries of the linking matrix of `w`. -/
theorem linkingMatrix_eq_of_isClosureLink {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) : K.toLink.linkingMatrix K.framing = bottomLinkingMatrix w n :=
  h.linkingMatrix_eq

/-! ### The linking matrix and the linking numbers of the code of the closure

The dart `(c, i)` of the code `Diagram.Sliced.toPD` of a word is the end number `4 * c + i` in the
list `Diagram.Sliced.dartEnds` of the ends of its crossings.  The closure of a bottom tangle is
directed as the tangle: a dart is outgoing when its end lies on the path
`Diagram.Sliced.bottomPath` of a component, which is followed against its direction. -/

/-- The dart `d` of the code of the closure lies on the `i`-th arc of the bottom tangle: its end
is one of the ends at which the path of that arc enters or leaves a piece. -/
abbrev OnArc (w : List (List Elementary)) (n i : ℕ) (d : (toPD (closure w n)).Dart) : Prop :=
  (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i ∨
    (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈
      (bottomPath w i).map (exit w)

/-- The orientation `o` directs the code of the closure as the bottom tangle: a dart is outgoing
exactly when its end lies on the path of one of the components, which is followed against its
direction. -/
abbrev IsInduced (w : List (List Elementary)) (n : ℕ) (o : (toPD (closure w n)).Orientation) :
    Prop :=
  ∀ d, o.out d = true ↔ ∃ i : Fin n,
    (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i

/-- The direction that the code of the closure of a bottom tangle word gets from the tangle: a
dart is outgoing exactly when its end lies on the path of one of the components. -/
def closureOut (w : List (List Elementary)) (n : ℕ) (d : (toPD (closure w n)).Dart) : Bool :=
  decide (∃ i : Fin n,
    (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i)

/-- The orientation of the code of the closed clasp induced by the tangle. -/
def claspOrientation : (toPD (closure clasp 2)).Orientation :=
  ⟨closureOut clasp 2, by decide, by decide, fun _ => true⟩

/-- The orientation of the code of the closed clasp with both crossings changed. -/
def claspNegOrientation : (toPD (closure claspNeg 2)).Orientation :=
  ⟨closureOut claspNeg 2, by decide, by decide, fun _ => true⟩

/-- The orientation of the code of the closed positive curl induced by the tangle. -/
def kinkOrientation : (toPD (closure kink 1)).Orientation :=
  ⟨closureOut kink 1, by decide, by decide, fun _ => true⟩

/-- The orientation of the code of the closed negative curl induced by the tangle. -/
def kinkNegOrientation : (toPD (closure kinkNeg 1)).Orientation :=
  ⟨closureOut kinkNeg 1, by decide, by decide, fun _ => true⟩

/-- The orientation of the code of the closed curl through a minimum induced by the tangle. -/
def curlOrientation : (toPD (closure curl 1)).Orientation :=
  ⟨closureOut curl 1, by decide, by decide, fun _ => true⟩

/-- The direction induced by the tangle is an orientation of the code of the closed curl through
a minimum. -/
theorem isInduced_curlOrientation : IsInduced curl 1 curlOrientation :=
  fun _ => by simp [curlOrientation, closureOut]

/-- The direction induced by the tangle is an orientation of the code of each of the four
closures: the hypothesis on the orientation in the four tests below can be met. -/
theorem isInduced_orientations :
    IsInduced clasp 2 claspOrientation ∧ IsInduced claspNeg 2 claspNegOrientation ∧
      IsInduced kink 1 kinkOrientation ∧ IsInduced kinkNeg 1 kinkNegOrientation :=
  ⟨fun _ => by simp [claspOrientation, closureOut],
    fun _ => by simp [claspNegOrientation, closureOut],
    fun _ => by simp [kinkOrientation, closureOut],
    fun _ => by simp [kinkNegOrientation, closureOut]⟩

/-- Every dart of the code of the closed clasp lies on exactly one of the two arcs, and each of
the two crossings has darts on both arcs. -/
theorem onArc_closure_clasp :
    (∀ d, ∃ i : Fin 2, OnArc clasp 2 i d) ∧
      (∀ (d) (i j : Fin 2), OnArc clasp 2 i d → OnArc clasp 2 j d → i = j) ∧
      ∀ (c : (toPD (closure clasp 2)).Crossing) (i : Fin 2), ∃ k, OnArc clasp 2 i (c, k) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The linking numbers of an oriented code depend only on the outgoing darts. -/
theorem linking_congr (D : PD) (o o' : D.Orientation) (h : ∀ d, o.out d = o'.out d)
    (a b : D.Component) : D.linking o a b = D.linking o' a b := by
  unfold PD.linking PD.sign
  simp only [h]

/-- On the closed clasp, directed as the bottom tangle, the entry `(i, j)` of the linking matrix
of the bottom tangle is the linking number, read off the code by `Diagram.PD.linking`, of the
components through any darts on the `i`-th and the `j`-th arc: `-1` off the diagonal and `0` on
it. -/
theorem linking_closure_clasp (o : (toPD (closure clasp 2)).Orientation)
    (ho : IsInduced clasp 2 o) (d d' : (toPD (closure clasp 2)).Dart)
    (i j : Fin 2) (hd : OnArc clasp 2 i d) (hd' : OnArc clasp 2 j d') :
    (toPD (closure clasp 2)).linking o ((toPD (closure clasp 2)).componentOf d)
      ((toPD (closure clasp 2)).componentOf d') = bottomLinkingMatrix clasp 2 i j := by
  rw [linking_congr _ o claspOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; simp [claspOrientation, closureOut]]
  revert hd hd'
  revert d d'
  fin_cases i <;> fin_cases j <;> decide

/-- The same for the clasp with both crossings changed, where the linking number is `1`. -/
theorem linking_closure_claspNeg (o : (toPD (closure claspNeg 2)).Orientation)
    (ho : IsInduced claspNeg 2 o) (d d' : (toPD (closure claspNeg 2)).Dart)
    (i j : Fin 2) (hd : OnArc claspNeg 2 i d) (hd' : OnArc claspNeg 2 j d') :
    (toPD (closure claspNeg 2)).linking o ((toPD (closure claspNeg 2)).componentOf d)
      ((toPD (closure claspNeg 2)).componentOf d') = bottomLinkingMatrix claspNeg 2 i j := by
  rw [linking_congr _ o claspNegOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; simp [claspNegOrientation, closureOut]]
  revert hd hd'
  revert d d'
  fin_cases i <;> fin_cases j <;> decide

/-- On the closed positive curl the diagonal entry of the linking matrix, the framing `1`, is the
writhe of the component as `Diagram.PD.linking` reads it off the code. -/
theorem linking_closure_kink (o : (toPD (closure kink 1)).Orientation)
    (ho : IsInduced kink 1 o) (d d' : (toPD (closure kink 1)).Dart) :
    (toPD (closure kink 1)).linking o ((toPD (closure kink 1)).componentOf d)
      ((toPD (closure kink 1)).componentOf d') = bottomLinkingMatrix kink 1 0 0 := by
  rw [linking_congr _ o kinkOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; simp [kinkOrientation, closureOut]]
  revert d d'
  decide

/-- On the closed negative curl the framing is `-1` on both sides. -/
theorem linking_closure_kinkNeg (o : (toPD (closure kinkNeg 1)).Orientation)
    (ho : IsInduced kinkNeg 1 o) (d d' : (toPD (closure kinkNeg 1)).Dart) :
    (toPD (closure kinkNeg 1)).linking o ((toPD (closure kinkNeg 1)).componentOf d)
      ((toPD (closure kinkNeg 1)).componentOf d') = bottomLinkingMatrix kinkNeg 1 0 0 := by
  rw [linking_congr _ o kinkNegOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; simp [kinkNegOrientation, closureOut]]
  revert d d'
  decide

/-- On the closed curl through a minimum the framing `-1` is the writhe that `Diagram.PD.linking`
reads off the code: its `crossPos` crossing, passed once upwards and once downwards, is negative
for the code as well. -/
theorem linking_closure_curl (o : (toPD (closure curl 1)).Orientation)
    (ho : IsInduced curl 1 o) (d d' : (toPD (closure curl 1)).Dart) :
    (toPD (closure curl 1)).linking o ((toPD (closure curl 1)).componentOf d)
      ((toPD (closure curl 1)).componentOf d') = bottomLinkingMatrix curl 1 0 0 := by
  rw [linking_congr _ o curlOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; simp [curlOrientation, closureOut]]
  revert d d'
  decide

end Diagram.Sliced.BottomTangleSanity
