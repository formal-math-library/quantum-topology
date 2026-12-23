/-
Tests for the linking matrix of a bottom tangle.
-/
import Canon.Diagram.BottomClosure.Sanity
import Canon.Diagram.BottomTangleLinkingMatrix
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Tests for the linking matrix of a bottom tangle

* the matrix `Diagram.Sliced.bottomTangleLinkingMatrix` is the matrix
  `Diagram.Sliced.bottomLinkingMatrix` read off the sliced diagram;
* values: zero for the trivial bottom tangles; the framings `1` and `-1` of an arc with a positive
  and with a negative curl, whichever way the curl is drawn, and `-3` of the arc whose closure is
  the left-handed trefoil; the linking numbers `-1` and `1` of the two arcs of a clasp, `2` of two
  arcs that cross four times with the same sign and `0` of two arcs whose two crossings cancel;
* the components are numbered from the left: a curl on the first or on the second of two arcs,
  and three arcs of which the first two are linked;
* the matrix of every word is symmetric;
* algebraically split bottom tangles: the matrix of the clasp is not diagonal; the matrix of a
  curled arc beside a trivial arc is diagonal and not zero; the matrix of the clasp with one
  crossing changed is zero;
* the closure: for the clasp, the clasp with both crossings changed, the trivial bottom tangle
  with two components and the clasp beside a trivial arc, every framed link of the 3-sphere that
  is the closure of the bottom tangle has this matrix as its linking matrix
  `Knot.Link.linkingMatrix`, and for the first three such a link is given: off the diagonal stand
  the linking numbers of the components of the closure, on the diagonal their framings; the
  closure of the arc with a positive curl is the trivial knot with the framing `1`.
-/

namespace Diagram.Sliced.BottomTangleLinkingMatrixSanity

open scoped Manifold ContDiff

open Elementary BottomWord

/-! ### The notion unfolded -/

/-- The linking matrix of the bottom tangle drawn by a word is the matrix
`Diagram.Sliced.bottomLinkingMatrix` read off the word. -/
theorem bottomTangleLinkingMatrix_eq (w : List (List Elementary)) (n : ℕ) :
    bottomTangleLinkingMatrix w n = bottomLinkingMatrix w n :=
  rfl

/-! ### Values -/

/-- The trivial bottom tangles with one, two and three components have the zero linking matrix:
they are algebraically split and `0`-framed. -/
theorem bottomTangleLinkingMatrix_trivial :
    bottomTangleLinkingMatrix (trivial 1) 1 = 0 ∧ bottomTangleLinkingMatrix (trivial 2) 2 = 0 ∧
      bottomTangleLinkingMatrix (trivial 3) 3 = 0 := by
  decide

/-- An arc with a positive curl has the framing `1`. -/
theorem bottomTangleLinkingMatrix_kink : bottomTangleLinkingMatrix kink 1 = !![1] := by decide

/-- An arc with a negative curl has the framing `-1`. -/
theorem bottomTangleLinkingMatrix_kinkNeg : bottomTangleLinkingMatrix kinkNeg 1 = !![-1] := by
  decide

/-- The framing of a curled arc does not depend on the side on which the curl is drawn. -/
theorem bottomTangleLinkingMatrix_kinkLeft : bottomTangleLinkingMatrix kinkLeft 1 = !![1] := by
  decide

/-- A zigzag has no crossing: the arc with a zigzag is `0`-framed, as the trivial arc. -/
theorem bottomTangleLinkingMatrix_zigzag : bottomTangleLinkingMatrix zigzag 1 = 0 := by decide

/-- The sign of a crossing depends on the directions of its two strands: the curl that runs
through a minimum passes its `crossPos` crossing once upwards and once downwards, and has the
framing `-1`. -/
theorem bottomTangleLinkingMatrix_curl : bottomTangleLinkingMatrix curl 1 = !![-1] := by decide

/-- The two arcs of the clasp are `0`-framed and have the linking number `-1`. -/
theorem bottomTangleLinkingMatrix_clasp :
    bottomTangleLinkingMatrix clasp 2 = !![0, -1; -1, 0] := by
  decide

/-- With both crossings of the clasp changed the linking number is `1`. -/
theorem bottomTangleLinkingMatrix_claspNeg :
    bottomTangleLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] := by
  decide

/-- Two arcs with two crossings that cancel have the linking number `0`, as the two arcs of the
trivial bottom tangle, which these words also draw. -/
theorem bottomTangleLinkingMatrix_reidemeisterTwo :
    bottomTangleLinkingMatrix reidemeisterTwo 2 = 0 ∧
      bottomTangleLinkingMatrix reidemeisterTwoNeg 2 = 0 := by
  decide

/-- The arc with three crossings whose closure is the left-handed trefoil has the framing `-3`,
the writhe of its diagram. -/
theorem bottomTangleLinkingMatrix_trefoil : bottomTangleLinkingMatrix trefoil 1 = !![-3] := by
  decide

/-- Two arcs that cross four times with the same sign have the linking number `2`: every crossing
counts for one half.  The third arc crosses the second twice with opposite signs and has the
linking number `0` with it. -/
theorem bottomTangleLinkingMatrix_twistedThree :
    bottomTangleLinkingMatrix BottomTangleSanity.twistedThree 3 =
      !![0, 2, 0; 2, 0, 0; 0, 0, 0] := by
  decide

/-! ### The numbering of the components -/

/-- A curl on the first of two arcs: the framing `1` is the entry `(1, 1)` of the source, the
entry `(0, 0)` here. -/
theorem bottomTangleLinkingMatrix_kink_trivial :
    bottomTangleLinkingMatrix
      [[max, max, max], [id, crossPos, id, id, id], [id, id, min, id, id]] 2 = !![1, 0; 0, 0] := by
  decide

/-- A curl on the second of two arcs: the framing `1` is the entry `(2, 2)` of the source, the
entry `(1, 1)` here. -/
theorem bottomTangleLinkingMatrix_trivial_kink :
    bottomTangleLinkingMatrix
      [[max, max, max], [id, id, id, crossPos, id], [id, id, id, id, min]] 2 = !![0, 0; 0, 1] := by
  decide

/-- The clasp with a trivial arc to its right: the linking number `-1` belongs to the first two
arcs. -/
theorem bottomTangleLinkingMatrix_claspTrivial :
    bottomTangleLinkingMatrix BottomClosureSanity.claspTrivial 3 =
      !![0, -1, 0; -1, 0, 0; 0, 0, 0] := by
  decide

/-! ### Properties -/

/-- The linking matrix is symmetric. -/
theorem isSymm_bottomTangleLinkingMatrix (w : List (List Elementary)) (n : ℕ) :
    (bottomTangleLinkingMatrix w n).IsSymm :=
  BottomTangleSanity.isSymm_bottomLinkingMatrix w n

/-- The clasp is not algebraically split: its linking matrix is not diagonal. -/
theorem not_isDiag_clasp : ¬ (bottomTangleLinkingMatrix clasp 2).IsDiag := by
  intro h
  have h01 : bottomTangleLinkingMatrix clasp 2 0 1 = 0 := h (by decide)
  revert h01
  decide

/-- An arc with a curl beside a trivial arc is algebraically split, its linking matrix being
diagonal, and it is not `0`-framed: the matrix is not zero. -/
theorem isDiag_kink_trivial :
    (bottomTangleLinkingMatrix
        [[max, max, max], [id, crossPos, id, id, id], [id, id, min, id, id]] 2).IsDiag ∧
      bottomTangleLinkingMatrix
        [[max, max, max], [id, crossPos, id, id, id], [id, id, min, id, id]] 2 ≠ 0 := by
  rw [bottomTangleLinkingMatrix_kink_trivial]
  refine ⟨fun i j hij => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The clasp with one crossing changed is algebraically split and `0`-framed: its linking matrix
is zero. -/
theorem bottomTangleLinkingMatrix_clasp_changed :
    bottomTangleLinkingMatrix [[max, max], [id, crossPos, id], [id, crossNeg, id]] 2 = 0 := by
  decide

/-! ### The linking matrix of the closure

The closure of a bottom tangle drawn by a word is a framed link of the 3-sphere with numbered
and directed components, `Diagram.Sliced.IsClosureLink`.  Its linking matrix
`Knot.Link.linkingMatrix` has the linking numbers of its components off the diagonal and their
framings on the diagonal. -/

/-- On the diagonal of the linking matrix of a bottom tangle stand the framings of the components
of its closure. -/
theorem framing_closure {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) (i : Fin n) : K.framing i = bottomTangleLinkingMatrix w n i i :=
  h.2.1 i

/-- The closure of the arc with a positive curl is the trivial knot with the framing `1`, the
entry of the linking matrix of that arc. -/
theorem framing_closure_kink
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsClosureLink kink 1 K ↔
      K.toLink.IsotopicB Knot.unknot.toSphere ∧
        K.framing 0 = bottomTangleLinkingMatrix kink 1 0 0 := by
  rw [BottomClosureSanity.isClosureLink_kink_iff,
    show bottomTangleLinkingMatrix kink 1 0 0 = 1 by decide]

/-- Off the diagonal of the linking matrix of the clasp stands the linking number of the two
components of its closure. -/
theorem sphereLinkingNumber_closure_clasp
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsClosureLink clasp 2 K) {i j : Fin 2} (hij : i ≠ j) :
    K.toLink.sphereLinkingNumber i j = bottomTangleLinkingMatrix clasp 2 i j :=
  BottomClosureSanity.sphereLinkingNumber_of_isClosureLink_clasp h hij

/-- The clasp has a closure, the mirror image of the flat Hopf link with the framings `0`, and
the linking matrix of every closure of the clasp is the linking matrix of the clasp. -/
theorem linkingMatrix_closure_clasp :
    IsClosureLink clasp 2 { toLink := Kirby.flatHopf.mirror.toSphere, framing := fun _ => 0 } ∧
      ∀ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsClosureLink clasp 2 K →
          K.toLink.linkingMatrix K.framing = bottomTangleLinkingMatrix clasp 2 :=
  ⟨BottomClosureSanity.isClosureLink_clasp,
    fun _ h => (BottomClosureSanity.linkingMatrix_of_isClosureLink_clasp h).1⟩

/-- The clasp with both crossings changed has a closure, the Hopf link of the two great circles
of the 3-sphere with the framings `0`, and the linking matrix of every closure is the linking
matrix of the bottom tangle. -/
theorem linkingMatrix_closure_claspNeg :
    IsClosureLink claspNeg 2 { toLink := Kirby.complexHopf, framing := fun _ => 0 } ∧
      ∀ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsClosureLink claspNeg 2 K →
          K.toLink.linkingMatrix K.framing = bottomTangleLinkingMatrix claspNeg 2 :=
  ⟨BottomClosureSanity.isClosureLink_claspNeg_complexHopf,
    fun _ h => (BottomClosureSanity.linkingMatrix_of_isClosureLink_claspNeg h).1⟩

/-- The trivial bottom tangle with two components has a closure, the trivial link with the
framings `0`, and the linking matrix of every closure is the linking matrix of the bottom tangle,
the zero matrix. -/
theorem linkingMatrix_closure_trivial_two :
    IsClosureLink (trivial 2) 2
        { toLink := (Knot.unlink 2).toSphere, framing := fun _ => 0 } ∧
      ∀ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsClosureLink (trivial 2) 2 K →
          K.toLink.linkingMatrix K.framing = bottomTangleLinkingMatrix (trivial 2) 2 :=
  ⟨BottomClosureSanity.isClosureLink_trivial_two,
    fun _ h => BottomClosureSanity.linkingMatrix_of_isClosureLink_trivial_two h⟩

/-- The components of the closure are numbered as the arcs of the bottom tangle: the linking
matrix of every closure of the clasp with a trivial arc to its right is the linking matrix of
that bottom tangle, which no other numbering of the three components has. -/
theorem linkingMatrix_closure_claspTrivial
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : IsClosureLink BottomClosureSanity.claspTrivial 3 K) :
    K.toLink.linkingMatrix K.framing =
      bottomTangleLinkingMatrix BottomClosureSanity.claspTrivial 3 :=
  (BottomClosureSanity.linkingMatrix_of_isClosureLink_claspTrivial h).1

end Diagram.Sliced.BottomTangleLinkingMatrixSanity
