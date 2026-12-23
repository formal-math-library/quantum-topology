/-
Curves of a free neck model that are near pairs at the crossings.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.FreePolynomial

/-!
# Curves near pairs at the crossings

A disc of the diagram with a small pair is read on the closed quadrant, the end `t = -∞` of the
strip at the centre and the other at infinity, the edge of the lower circles on the real axis.
Off small discs about the crossings of a disc of the diagram it has one point inside
`‖ζ‖ < t ^ 6`, and that one inside `‖ζ‖ ≤ t ^ 26`; in larger discs about them it has two points
in the unit disc, one of them close to the point of the disc of the diagram.

## Main definitions

* `FloerAnalysis.Link.quadrantDisc`: the map of the closed quadrant to the closed disc.
* `FloerAnalysis.Link.IsNearPairs`: the curves.
-/

open Set Metric Topology SymmetricProductSpace

noncomputable section

namespace FloerAnalysis.Link

/-- The map of the closed quadrant to the closed unit disc with `0` at `-i` and `∞` at `i`: the
composite of the exponential to the strip and `HeegaardFloer.stripMap`. -/
def quadrantDisc (z : ℂ) : ℂ := -Complex.I * (1 + Complex.I * z ^ 2) / (1 - Complex.I * z ^ 2)

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k} {c : ℕ}

open Classical in
/-- A curve on the closed quadrant is near pairs at the points `p` with the functions `g`: off the
discs of radius `r` one point is inside `‖ζ‖ < t ^ 6`, indeed `‖ζ‖ ≤ t ^ 26`; in those of radius
`ρ` two points are in the unit disc and none on its circle, the others with the centre form tuples
of `O`, and on the annuli one of the two is within `ε` of `g`. -/
structure IsNearPairs (S : FreeSetup P A J j₀)
    (O : Set (SymmetricProductSpace P.D.Surface P.D.d)) (t : ℝ)
    (v : ℂ → SymmetricProductSpace P.D.Surface (P.D.d + 1)) (p : Fin c → ℂ)
    (g : Fin c → ℂ → ℂ) (ρ r ε : ℝ) : Prop where
  /-- One point inside. -/
  countP_inner : ∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r,
    (points (v z)).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1
  /-- It is inside the smaller radius. -/
  norm_inner_le : ∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r, ∀ a ∈ points (v z),
    a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26
  /-- Two points in the unit disc near a crossing. -/
  countP_pair : ∀ i, ∀ z ∈ closedBall (p i) ρ,
    (points (v z)).countP (· ∈ coordDisc S.coord 1) = 2
  /-- None on its circle. -/
  notMem_circle : ∀ i, ∀ z ∈ closedBall (p i) ρ, ∀ a ∈ points (v z),
    a ∈ coordDisc S.coord 1 ∨ a ∉ closure (coordDisc S.coord 1)
  /-- The others with the centre form a tuple of `O`. -/
  others_mem : ∀ i, ∀ z ∈ closedBall (p i) ρ,
    ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ (points (v z)).filter (· ∉ coordDisc S.coord 1) → x ∈ O
  /-- On the annulus the point outside `t ^ 6` is close to `g`. -/
  near : ∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ → ∀ a ∈ points (v z),
    a ∈ coordDisc S.coord 1 → a ∉ coordDisc S.coord (t ^ 6) →
      ‖S.coord.coord 0 a - g i z‖ ≤ ε

end FloerAnalysis.Link

end
