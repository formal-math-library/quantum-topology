/-
Tests for the Kirby moves on a framed link.
-/
import Canon.Kirby.KirbyMove
import Canon.Kirby.Moves.Sanity

/-!
# Tests for `KirbyCalculus.IsMove`

* Link with `Kirby.IsMove`, through which the relation is defined, and with its two kinds.
* Blow-up and blow-down: a circle of a standard trivial link is inserted exactly when its
  framing is `1` or `-1` and the other framings are kept; the standard unknot is inserted into
  the empty link, or deleted, exactly when its framing is `±1`.
* Band move: the slide of one circle of the Hopf link over the other, where the circle that has
  slid gets the framing `a + k + 2`; no other framing than `a + k ± 2` is possible.
* Non-examples: a framed link and itself; a change of labels, orientations or framings without
  a change of the link; the unknot with framing `0` and the empty link; the Hopf slide with the
  linking number left out of the framing; two framed links whose numbers of components differ
  by two or more.
* Properties: a move changes the number of components by at most one; it is a band move when
  the number is kept and a blow-up or a blow-down otherwise, and then it can be undone by a
  move; it keeps the absolute value of the determinant of the linking matrix and the values of
  its linking form; framed links related by a move are Kirby equivalent.
-/

namespace KirbyCalculus

open scoped Manifold ContDiff
open Metric Kirby

variable {m n : ℕ}

/-! ### The link with the relation of the theorem library -/

/-- The relation is the Kirby move `Kirby.IsMove` between framed links. -/
theorem isMove_iff_kirby_isMove
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ Kirby.IsMove L L' :=
  Iff.rfl

/-- The two kinds of moves: a Kirby move is a blow-up or a blow-down (`Kirby.IsStabilization`)
or a band move (`Kirby.IsHandleSlide`). -/
theorem isMove_iff_isStabilization_or_isHandleSlide
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ IsStabilization L L' ∨ IsHandleSlide L L' :=
  Iff.rfl

/-! ### Blow-up and blow-down -/

/-- The standard trivial links with `n` and `n + 1` components, with framings `f` and `g`, are
related by a Kirby move exactly when the first `n` framings agree and the last circle, the one
that is added, has framing `1` or `-1`. -/
theorem isMove_toSphere_unlink_iff (n : ℕ) (f : Fin n → ℤ) (g : Fin (n + 1) → ℤ) :
    IsMove (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, f⟩)
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink (n + 1), g⟩) ↔
      (∀ i : Fin n, g i.castSucc = f i) ∧ (g (Fin.last n) = 1 ∨ g (Fin.last n) = -1) :=
  Kirby.isMove_toSphere_unlink_iff n f g

/-- Blow-up of the empty link: the standard unknot with framing `a` is added to the empty link
by a Kirby move exactly when `a` is `1` or `-1`. -/
theorem isMove_toSphere_empty_unknot_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (a : ℤ) :
    IsMove L.toSphere (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) ↔
      a = 1 ∨ a = -1 :=
  Kirby.isMove_toSphere_empty_unknot_iff L a

/-- Blow-down to the empty link: the standard unknot with framing `a` is deleted by a Kirby move
exactly when `a` is `1` or `-1`. -/
theorem isMove_toSphere_unknot_empty_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (a : ℤ) :
    IsMove (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) L.toSphere ↔
      a = 1 ∨ a = -1 :=
  Kirby.isMove_toSphere_unknot_empty_iff L a

/-! ### The band move -/

/-- Sliding the second circle of the complex Hopf link, with framing `a`, over the first circle,
with framing `k`, is a Kirby move; the circle that has slid gets the framing `a + k + 2`, the
two circles having linking number `1`. -/
theorem isMove_complexHopf_hopfSlide (a k : ℤ) :
    IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k + 2]⟩ :=
  Kirby.isMove_complexHopf_hopfSlide a k

/-- The framings after the slide are forced: the circle that is slid over keeps its framing `k`
and the circle that slides gets `a + k + 2` or `a + k - 2`, the sign being that of the linking
number for the orientations chosen. -/
theorem isMove_complexHopf_hopfSlide_framing (a k : ℤ) (g : Fin 2 → ℤ)
    (h : IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, g⟩) : g 0 = k ∧ (g 1 = a + k + 2 ∨ g 1 = a + k - 2) :=
  Kirby.isMove_complexHopf_hopfSlide_framing a k g h

/-! ### Non-examples -/

/-- No framed link arises from itself by a Kirby move. -/
theorem not_isMove_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ¬ IsMove L L :=
  Kirby.not_isMove_self L

/-- Relabelling the components, reversing some of them and changing the framings, without moving
the link, is not a Kirby move. -/
theorem not_isMove_reindex_reorient
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (f : Fin n → ℤ) :
    ¬ IsMove L ⟨(L.toLink.reindex σ).reorient ε, f⟩ :=
  Kirby.not_isMove_reindex_reorient L σ ε f

/-- The unknot with framing `0` is not added to the empty link by a Kirby move. -/
theorem not_isMove_toSphere_empty_unknot_zero
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsMove L.toSphere (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => 0⟩) :=
  Kirby.not_isMove_toSphere_empty_unknot_zero L

/-- The Hopf slide with the framing `a + k` on the circle that slides, twice the linking number
being left out, is not a Kirby move. -/
theorem not_isMove_complexHopf_hopfSlide (a k : ℤ) :
    ¬ IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k]⟩ :=
  Kirby.not_isMove_complexHopf_hopfSlide a k

/-- Two framed links whose numbers of components differ by two or more are not related by a
Kirby move, in either direction. -/
theorem not_isMove_add_two
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + n + 2)) :
    ¬ IsMove L L' ∧ ¬ IsMove L' L :=
  Kirby.not_isMove_add_two L L'

/-! ### Properties -/

/-- A Kirby move keeps the number of components or changes it by one. -/
theorem isMove_card
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : n = m ∨ n = m + 1 ∨ m = n + 1 :=
  Kirby.isMove_card h

/-- Between framed links with the same number of components a Kirby move is a band move. -/
theorem isMove_iff_isHandleSlide
    (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ IsHandleSlide L L' :=
  Kirby.isMove_iff_isHandleSlide L L'

/-- Between framed links with different numbers of components a Kirby move is a blow-up or a
blow-down. -/
theorem isMove_iff_isStabilization
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hmn : m ≠ n) :
    IsMove L L' ↔ IsStabilization L L' :=
  Kirby.isMove_iff_isStabilization L L' hmn

/-- A blow-up is undone by a blow-down and conversely: between framed links with different
numbers of components the relation is symmetric. -/
theorem isMove_comm_of_ne
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hmn : m ≠ n) :
    IsMove L L' ↔ IsMove L' L :=
  Kirby.isMove_comm_of_ne L L' hmn

/-- A Kirby move changes the link as a subset of the sphere. -/
theorem isMove_carrier_ne
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : L.toLink.carrier ≠ L'.toLink.carrier :=
  Kirby.isMove_carrier_ne h

/-- A Kirby move keeps the absolute value of the determinant of the linking matrix, the matrix
of the linking numbers of the components with the framings on the diagonal. -/
theorem isMove_natAbs_det_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs :=
  Kirby.isMove_natAbs_det_linkingMatrix L L' h

/-- A Kirby move keeps the values of the linking form of the linking matrix. -/
theorem isMove_linkingFormValues_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues :=
  Kirby.isMove_linkingFormValues_linkingMatrix L L' h

/-- Framed links related by a Kirby move are Kirby equivalent: a move is one step of a
sequence. -/
theorem equivalent_of_isMove
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : Equivalent L L' :=
  Kirby.equivalent_of_isMove h

end KirbyCalculus
