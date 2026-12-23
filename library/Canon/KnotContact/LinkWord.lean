/-
The words of discs on the link of a conormal torus and a fibre sphere.
-/
import Canon.KnotContact.DiscWeight
import Canon.KnotContact.Enhanced.Triple
import Canon.KnotContact.LinkOrientation

/-!
# Words of discs

A point of `Λ_K` has the coordinates `(s, θ)` of a Seifert normal field; the base point has the
coordinates `(0, 0)`, and a capping path of an end of a chord on `Λ_K` is given by coordinates of
that end, standing for the straight path to it.  An arc of the boundary of a disc on `Λ_K` then
closes up to a loop, whose class is read from a continuous lift of the arc to the coordinates.
The fibre sphere is simply connected and its arcs carry no class.

## Main definitions

* `KnotContact.IsEndCoordinates K N p coord`: capping paths of the ends of chords.
* `KnotContact.LinkDisc.HasArcClass`: the class of a boundary arc.
* `KnotContact.LinkDisc.HasKnotWord`: the classes and chords along consecutive arcs on `Λ_K`.
-/

open scoped Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The end of a chord where it ends (`true`) or begins (`false`). -/
def LinkChord.endAt (c : LinkChord K p) (b : Bool) : Phase :=
  bif b then c.finish else c.start

/-- Capping paths of the ends of the chords that lie on `Λ_K`.  Its points have the coordinates
`(s, θ)` of a normal field `N` of the Seifert framing, a smooth periodic field of unit vectors normal
to the knot, and a path is given by coordinates of its end, standing for the straight path to them
from the base point `(0, 0)`.

See more: ens-complete-knot-invariant p.7
Convention: the base point of the torus has the coordinates `(0, 0)`, lifted to the origin, so a homotopy class of paths from it is a point over the end in the universal cover; the values at ends on the fibre are not used. -/
structure IsEndCoordinates (K : SpaceKnot) (N : ℝ → Space) (p : Space)
    (coord : LinkChord K p → Bool → ℝ × ℝ) : Prop where
  /-- The coordinates of the torus are those of a Seifert normal field. -/
  isSeifertNormal : IsSeifertNormal K N
  /-- The pairs are coordinates of the ends on the torus. -/
  torusPoint_eq : ∀ (c : LinkChord K p) (b : Bool), c.endAt b ∈ unitConormal K →
    torusPoint K N (coord c b).1 (coord c b).2 = c.endAt b

namespace LinkDisc

variable {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)

/-- The open boundary arc that follows `j` finite punctures. -/
def arc (j : Fin (D.arity + 1)) : Set ℝ :=
  {s | ∀ i : Fin D.arity, ((i : ℕ) < j → D.puncture i < s) ∧ ((j : ℕ) ≤ i → s < D.puncture i)}

/-- The limit at the beginning of an arc: from the right of the puncture before it, or from
`-∞`. -/
def arcBegin (j : Fin (D.arity + 1)) : Filter ℝ :=
  if h : 0 < (j : ℕ) then 𝓝[>] D.puncture ⟨(j : ℕ) - 1, by omega⟩ else Filter.atBot

/-- The limit at the end of an arc: from the left of the puncture after it, or from `+∞`. -/
def arcEnd (j : Fin (D.arity + 1)) : Filter ℝ :=
  if h : (j : ℕ) < D.arity then 𝓝[<] D.puncture ⟨j, h⟩ else Filter.atTop

/-- The chord end where an arc begins: after a negative puncture the beginning of its chord,
after a positive one its end, and after `-∞` the end of the chord at infinity. -/
def arcSource (j : Fin (D.arity + 1)) : LinkChord K p × Bool :=
  if h : 0 < (j : ℕ) then
    (D.chord ⟨(j : ℕ) - 1, by omega⟩, D.isPositive ⟨(j : ℕ) - 1, by omega⟩)
  else (D.top, true)

/-- The chord end where an arc ends: before a negative puncture the end of its chord, before a
positive one its beginning, and before `+∞` the beginning of the chord at infinity. -/
def arcTarget (j : Fin (D.arity + 1)) : LinkChord K p × Bool :=
  if h : (j : ℕ) < D.arity then (D.chord ⟨j, h⟩, !D.isPositive ⟨j, h⟩) else (D.top, false)

/-- For a Seifert normal field `N` and capping paths `coord`, the arc `j` of the boundary lies on
the cone over `Λ_K` and, closed up by the capping paths of its two ends, has the class `γ`: the
exponents of the longitude and of the meridian.

See more: ens-complete-knot-invariant p.7
See more: ens-complete-knot-invariant p.8
Convention: a lift of the arc that begins at the coordinates of its first end ends at those of its last end moved by `2π γ`; only arcs on the cone over `Λ_K` are given classes, in `H₁(Λ_K) = ℤ²`, since the fibre sphere is simply connected and the classes of its arcs are trivial. -/
def HasArcClass (N : ℝ → Space) (coord : LinkChord K p → Bool → ℝ × ℝ) (j : Fin (D.arity + 1))
    (γ : Multiplicative (ℤ × ℤ)) : Prop :=
  IsSeifertNormal K N ∧ IsEndCoordinates K N p coord ∧
  ∃ lift : ℝ → ℝ × ℝ, ContinuousOn lift (D.arc j) ∧
    (∀ s ∈ D.arc j,
      torusPoint K N (lift s).1 (lift s).2 = ((D.toFun s).1, direction (D.toFun s))) ∧
    Filter.Tendsto lift (D.arcBegin j) (𝓝 (coord (D.arcSource j).1 (D.arcSource j).2)) ∧
    Filter.Tendsto lift (D.arcEnd j) (𝓝 (coord (D.arcTarget j).1 (D.arcTarget j).2 +
      (2 * Real.pi) • (((Multiplicative.toAdd γ).1 : ℝ), ((Multiplicative.toAdd γ).2 : ℝ))))

/-- The arcs `lo, …, lo + m` lie on `Λ_K` with the classes `β` for `N` and `coord`, and the
punctures between them are negative at the pure chords `b`. -/
def HasKnotWord (N : ℝ → Space) (coord : LinkChord K p → Bool → ℝ × ℝ) (lo : ℕ) {m : ℕ}
    (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin m → {c : LinkChord K p // c.IsPure}) : Prop :=
  ∃ h : lo + m ≤ D.arity,
    (∀ i : Fin m, D.isPositive ⟨lo + i, by omega⟩ = false ∧
      D.chord ⟨lo + i, by omega⟩ = (b i : LinkChord K p)) ∧
    ∀ i : Fin (m + 1), D.HasArcClass N coord ⟨lo + i, by omega⟩ (β i)

end LinkDisc

end KnotContact
