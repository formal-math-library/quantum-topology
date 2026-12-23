/-
Tests for the Fenn–Rourke move on a framed link.
-/
import Canon.Kirby.FennRourke.Sanity
import Canon.Kirby.FennRourkeMove

/-!
# Tests for `FennRourke.IsMove`

* Link with `Kirby.IsFennRourkeMove`, through which the relation is defined.
* Removal of a component: surgery on a circle with framing `ε = ±1` of the Hopf link lowers the
  framing of the other circle by `ε`, and no other framing is possible; surgery on the great
  circle, with framing `ε`, when the other component is its `k` times twisted parallel gives the
  torus knot `T(k, 1 - ε k)` with the framing lowered by `ε k²`, for instance a trefoil with
  framing `4` from two unknots; an unknot with framing `a` goes to the empty link exactly when
  `a = ±1`.
* Insertion of a component: a circle with framing `a` becomes the Hopf link with framings `ε`
  and `a + ε`; the torus knot `T(k, 1 - ε k)` with framing `a` becomes the great circle with
  framing `ε` together with its `k` times twisted parallel with framing `a + ε k²`; the empty
  link becomes an unknot with framing `±1`.
* Non-examples: a framed link and itself; the Hopf link with both framings `0`; a trefoil cannot
  be removed; the torus knot `T(-k, 1 + ε k)`, which the twist of the other sign would give, is
  not reached.
* Properties: the relation is symmetric, it changes the number of components by one, a removal
  needs a component with framing `±1`, the framings after a removal are `n_i - ε lk(L_i, K)²` and
  after an insertion `n_i + ε lk(L_i, K)²`, the absolute value of the determinant of the linking
  matrix is kept, and the first Kirby move is a move of this kind followed by an isotopy.
-/

namespace FennRourke

open scoped Manifold ContDiff
open Metric Kirby

variable {m n : ℕ}

/-! ### The link with the relation of the theorem library -/

/-- The relation is the Fenn–Rourke move `Kirby.IsFennRourkeMove` between framed links. -/
theorem isMove_iff_isFennRourkeMove
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ Kirby.IsFennRourkeMove L L' :=
  Iff.rfl

/-! ### Removal of a component -/

/-- The Hopf link whose first circle has framing `ε = ±1` and whose second circle has framing
`a`: surgery on the first circle leaves the second circle with framing `a - ε`, the linking
number of the two circles being `±1`. -/
theorem isMove_complexHopf (a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsMove (⟨complexHopf, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨complexHopf.component 1, ![a - ε]⟩ :=
  isFennRourkeMove_complexHopf a ε hε

/-- The framing after a removal is forced: the Hopf link with framings `ε = ±1` and `a ≠ ±1`
goes to its second circle with framing `b` exactly when `b = a - ε`. -/
theorem isMove_complexHopf_iff (a b ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ha : a ≠ 1) (ha' : a ≠ -1) :
    IsMove (⟨complexHopf, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨complexHopf.component 1, ![b]⟩ ↔ b = a - ε :=
  isFennRourkeMove_complexHopf_iff a b ε hε ha ha'

/-- The great circle with framing `ε = ±1` together with its `k` times twisted parallel with
framing `a`: the parallel passes `k` times through a disc spanned by the great circle, and
surgery on the great circle turns it into the torus knot `T(k, 1 - ε k)`, the parallel with `-ε`
full twists, with framing `a - ε k²`. -/
theorem isMove_corePair_tube (k a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsMove (⟨(Knot.SphereTube.tube k).corePair 0, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot k (1 - ε * k) (gcd_one_sub_mul k ε), ![a - ε * k ^ 2]⟩ :=
  isFennRourkeMove_corePair_tube k a ε hε

/-- The framing changes by the square of the linking number: for `a ≠ ±1` the link of the
previous test goes to the torus knot `T(k, 1 - ε k)` with framing `b` exactly when
`b = a - ε k²`. -/
theorem isMove_corePair_tube_iff (k a b ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ha : a ≠ 1)
    (ha' : a ≠ -1) :
    IsMove (⟨(Knot.SphereTube.tube k).corePair 0, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot k (1 - ε * k) (gcd_one_sub_mul k ε), ![b]⟩ ↔ b = a - ε * k ^ 2 :=
  isFennRourkeMove_corePair_tube_iff k a b ε hε ha ha'

/-- A trefoil from two unknots: the great circle with framing `-1` and its doubly twisted
parallel with framing `0` go to the torus knot `T(2, 3)` with framing `4`. -/
theorem isMove_torusKnot_two_three :
    IsMove (⟨(Knot.SphereTube.tube 2).corePair 0, ![-1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot 2 3 (by decide), ![4]⟩ :=
  isFennRourkeMove_torusKnot_two_three

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` with framing `a` goes to the empty link exactly
when `a` is `1` or `-1`. -/
theorem isMove_greatCircle_empty_iff (f : Fin 1 → ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsMove (⟨Knot.SphereTube.greatCircle, f⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) L₀ ↔
      f 0 = 1 ∨ f 0 = -1 :=
  isFennRourkeMove_greatCircle_empty_iff f L₀

/-! ### Insertion of a component -/

/-- A circle with framing `a` becomes the Hopf link whose new circle has framing `ε = ±1` and
whose old circle has framing `a + ε`: the old circle passes once through a disc spanned by the
new one. -/
theorem isMove_component_complexHopf (a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsMove (⟨complexHopf.component 1, ![a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (⟨complexHopf, ![ε, a + ε]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  have h := isFennRourkeMove_complexHopf (a + ε) ε hε
  rw [add_sub_cancel_right] at h
  exact (isFennRourkeMove_comm _ _).1 h

/-- The torus knot `T(k, 1 - ε k)` with framing `a` becomes the great circle with framing
`ε = ±1` together with its `k` times twisted parallel, whose framing is `a + ε k²`. -/
theorem isMove_torusKnot_corePair_tube (k a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsMove (⟨Knot.torusKnot k (1 - ε * k) (gcd_one_sub_mul k ε), ![a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (⟨(Knot.SphereTube.tube k).corePair 0, ![ε, a + ε * k ^ 2]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  have h := isFennRourkeMove_corePair_tube k (a + ε * k ^ 2) ε hε
  rw [add_sub_cancel_right] at h
  exact (isFennRourkeMove_comm _ _).1 h

/-- The empty link becomes the great circle with framing `a` exactly when `a` is `1` or `-1`. -/
theorem isMove_empty_greatCircle_iff (f : Fin 1 → ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsMove L₀ (⟨Knot.SphereTube.greatCircle, f⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ↔
      f 0 = 1 ∨ f 0 = -1 :=
  (isFennRourkeMove_comm _ _).trans (isFennRourkeMove_greatCircle_empty_iff f L₀)

/-! ### Non-examples -/

/-- No framed link arises from itself by a Fenn–Rourke move. -/
theorem not_isMove_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ IsMove L L :=
  not_isFennRourkeMove_self L

/-- The Hopf link with both framings `0` goes to no knot: neither circle has framing `±1`. -/
theorem not_isMove_complexHopf_zero
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsMove (⟨complexHopf, ![0, 0]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) L' :=
  not_isFennRourkeMove_complexHopf_zero L'

/-- A knotted component cannot be removed: the torus knot `T(3, 2)`, a trefoil, does not go to
the empty link, whatever its framing. -/
theorem not_isMove_torusKnot_three_two (f : Fin 1 → ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬ IsMove (⟨Knot.torusKnot 3 2 (by decide), f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) L₀ :=
  not_isFennRourkeMove_torusKnot_three_two f L₀

/-- The sign of the twist matters: the great circle with framing `ε` together with its `k` times
twisted parallel, `|k| ≥ 2`, with framing `a ≠ ±1` does not go to the torus knot
`T(-k, 1 + ε k)`, whatever its framing; for `k = 2` and `ε = 1` the move gives an unknot and
this knot is a trefoil. -/
theorem not_isMove_corePair_tube_neg (k a b ε : ℤ) (hk : 2 ≤ |k|) (ha : a ≠ 1) (ha' : a ≠ -1) :
    ¬ IsMove (⟨(Knot.SphereTube.tube k).corePair 0, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot (-k) (1 + ε * k) (gcd_neg_one_add_mul k ε), ![b]⟩ :=
  not_isFennRourkeMove_corePair_tube_neg k a b ε hk ha ha'

/-! ### Properties -/

/-- The relation is symmetric: an insertion read backwards is a removal. -/
theorem isMove_comm
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ IsMove L' L :=
  isFennRourkeMove_comm L L'

/-- A Fenn–Rourke move changes the number of components by exactly one. -/
theorem isMove_card
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') : m = n + 1 ∨ n = m + 1 :=
  isFennRourkeMove_card L L' h

/-- The framings after a removal.  If `L'` has fewer components than `L`, then `L'` consists of
the components of `L` other than one component `k`, whose framing `ε` is `1` or `-1`, and the
framing of each of them has been lowered by `ε` times the square of its linking number with
the component `k`. -/
theorem IsMove.exists_framing_sub
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') (hn : n < m) :
    ∃ (k : Fin m) (ι : Fin n ↪ Fin m), Set.range ι = {k}ᶜ ∧
      (L.framing k = 1 ∨ L.framing k = -1) ∧
      ∀ i, L'.framing i =
        L.framing (ι i) - L.framing k * L.toLink.sphereLinkingNumber (ι i) k ^ 2 := by
  obtain ⟨k, ι, ψ, hι, hk, -, -, hL⟩ := IsFennRourkeMove.isFennRourkeBlowDown h hn
  exact ⟨k, ι, hι, hk, fun i => (hL i).2⟩

/-- The framings after an insertion.  If `L'` has more components than `L`, then `L'` consists
of the components of `L` and one more component `k`, whose framing `ε` is `1` or `-1`, and the
framing of each old component has been raised by `ε` times the square of its linking number
with the component `k`. -/
theorem IsMove.exists_framing_add
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') (hn : m < n) :
    ∃ (k : Fin n) (ι : Fin m ↪ Fin n), Set.range ι = {k}ᶜ ∧
      (L'.framing k = 1 ∨ L'.framing k = -1) ∧
      ∀ i, L'.framing (ι i) =
        L.framing i + L'.framing k * L'.toLink.sphereLinkingNumber (ι i) k ^ 2 := by
  obtain ⟨k, ι, hι, hk, hL⟩ := ((isMove_comm L L').1 h).exists_framing_sub hn
  exact ⟨k, ι, hι, hk, fun i => by rw [hL i]; ring⟩

/-- A removal needs a component with framing `1` or `-1`. -/
theorem isMove_exists_framing
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') (hn : n < m) : ∃ k, L.framing k = 1 ∨ L.framing k = -1 :=
  isFennRourkeMove_exists_framing L L' h hn

/-- A Fenn–Rourke move keeps the absolute value of the determinant of the linking matrix, the
matrix of the linking numbers of the components with the framings on the diagonal. -/
theorem IsMove.natAbs_det_linkingMatrix
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs :=
  IsFennRourkeMove.natAbs_det_linkingMatrix h

/-- The first Kirby move is a Fenn–Rourke move followed by an isotopy: when `L'` is `L` with an
unknotted component with framing `±1` inserted that is unlinked from the others, a Fenn–Rourke
move takes `L'` to a framed link isotopic to `L`. -/
theorem exists_isMove_of_isBlowUp
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsBlowUp L L') :
    ∃ N : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
      IsMove L' N ∧ N.IsotopicB L :=
  h.exists_isFennRourkeMove

end FennRourke
