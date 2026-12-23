import Canon.FockGoncharov.CanonicalX
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Common language of the proof of the duality

Laurent polynomials in the coordinates of one chart, weights of their monomials, the shear
vector of a point of the `A`-space, the words of positive and of negative flips, and the two
segment criteria under which the monomial of the coordinates carries the tropical value of a
canonical function.

## Main definitions

* `LPoly`, `evalLP`: Laurent polynomials over the integers and their value at a point.
* `pairing`, `IsTopWeight`: the weight of an exponent, the largest weight of a polynomial.
* `shear`: the tropical form of the map from the `A`-space to the `X`-space.
* `PosWord`: flip words along which the shear stays positive at the flipped edge.
* `LeftRightNonneg`, `RightLeftNonpos`: the segment criteria.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov TrivalentRibbonGraph

variable {E : Type*}

/-- Laurent polynomials with integer coefficients in variables indexed by `E`. -/
abbrev LPoly (E : Type*) : Type _ :=
  AddMonoidAlgebra ℤ (E → ℤ)

/-- The weight of the exponent `m` at the tropical point `v`. -/
def pairing [Fintype E] (v m : E → ℤ) : ℤ :=
  ∑ e, v e * m e

/-- The value of a Laurent polynomial at a point without zero coordinates. -/
noncomputable def evalLP [Fintype E] {K : Type*} [Field K] (x : E → K) (P : LPoly E) : K :=
  P.coeff.sum fun m c => (c : K) * ∏ e, x e ^ m e

/-- The largest weight at `v` of a monomial of `P` is `t`. -/
def IsTopWeight [Fintype E] (v : E → ℤ) (P : LPoly E) (t : ℤ) : Prop :=
  (∀ m ∈ P.coeff.support, pairing v m ≤ t) ∧ ∃ m ∈ P.coeff.support, pairing v m = t

/-- The shear vector of the coordinates `a` of a point of the `A`-space: the sum of the
coordinates at the ends after the two ends of an edge minus the sum at the ends before them. -/
def shear (Γ : TrivalentRibbonGraph E) (a : E → ℤ) (e : E) : ℤ :=
  a (Γ.rot (e, false)).1 + a (Γ.rot (e, true)).1 -
    (a (Γ.rot (Γ.rot (e, false))).1 + a (Γ.rot (Γ.rot (e, true))).1)

/-- A word of flips at edges that are not loops and where the shear of the transported
`A`-point is positive. -/
def PosWord [DecidableEq E] (Γ : TrivalentRibbonGraph E) (a : E → ℤ) : List E → Prop
  | [] => True
  | k :: w => ¬ Γ.IsLoop k ∧ 0 < shear Γ a k ∧ PosWord (Γ.flip k) (tropAFlip Γ k a) w

/-- The piece after `s` on the leaves of the `X`-point with coordinates `x`. -/
def leafNext [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (x : E → ℤ)
    (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (XTropicalPoint.ofCoord x : XTropicalPoint Γ).next s

/-- The sum of `v` along the `n + 1` pieces from `s` on, of the leaves of `x`. -/
def segmentSum [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (x v : E → ℤ)
    (s : (E × Bool) × ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), v ((leafNext Γ x)^[i] s).1.1

/-- The sum of `v` along every segment of a leaf of `x` that is entered by a left turn and left
by a right turn is non-negative. -/
def LeftRightNonneg [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (x v : E → ℤ) :
    Prop :=
  ∀ s : (E × Bool) × ℤ, s.2 < x s.1.1 → ∀ n : ℕ, 0 ≤ ((leafNext Γ x)^[n] s).2 →
    0 ≤ segmentSum Γ x v s n

/-- The sum of `v` along every segment of a leaf of `x` that is entered by a right turn and left
by a left turn is not positive. -/
def RightLeftNonpos [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (x v : E → ℤ) :
    Prop :=
  ∀ s : (E × Bool) × ℤ, x s.1.1 ≤ s.2 → ∀ n : ℕ, ((leafNext Γ x)^[n] s).2 < 0 →
    segmentSum Γ x v s n ≤ 0

end ConjectureProofs.FGDuality
