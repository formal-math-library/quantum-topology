/-
The braiding of relative cobordisms.
-/
import Canon.StatementNotions.RelativeCobordismCat

/-!
# The braiding of relative cobordisms

The identity cobordisms of `F_s` and `F_t` stand side by side at the bottom and change places on the
way to the top.  Together they form a cobordism, the braiding of `F_s` and `F_t`.

## Main definitions

* `FurtherTheory.handleCrossing s t`: two identity cobordisms that cross each other.
* `FurtherTheory.IsCobordismBraiding s t c`: the morphism `c` is the braiding of `F_s` and `F_t`.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open RelativeCobordismCat

/-- The time in the part `k` of a motion in three parts: it runs from `0` to `1` while `τ` runs from
`k / 3` to `(k + 1) / 3`, and is constant before and after. -/
def partTime (k : ℕ) (τ : I) : ℝ :=
  max 0 (min 1 (3 * τ - k))

/-- The paths along which the first `s` of `s + t` handles pass **in front of** the last `t`, on the
side of negative second coordinates.  The first `s` handles move forwards, then to the right end
while the others move to the left end, and then backwards into the row. -/
def exchangePath (s t : ℕ) (i : Fin (s + t)) (τ : I) : ℝ × ℝ :=
  if (i : ℕ) < s then (t * partTime 1 τ, (partTime 2 τ - partTime 0 τ) / 2)
  else (-(s * partTime 1 τ), 0)

/-- The vector with the coordinates `v` in the plane of the square, the first one being stretched so
that neighbouring handles of `F_n` have distance `1`. -/
def handleVector (n : ℕ) (v : ℝ × ℝ) : Space :=
  !₂[2 / ((n : ℝ) + 1) * v.1, v.2, 0]

/-- The surface `F_n` with its handles in other places: handle `i` is moved by the vector `d i`. -/
def movedSurface {n : ℕ} (d : Fin n → ℝ × ℝ) : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ 0 ≤ q 2 ∧
    ((q 2 = 0 ∧ ∀ i, (1 / 12) ^ 2 ≤ coreDistSq n i (q - handleVector n (d i))) ∨
      ∃ i, coreDistSq n i (q - handleVector n (d i)) = (1 / 12) ^ 2)}

/-- The identity cobordisms of `F_s` and `F_t` **cross each other** while the height runs from `-1`
to `1`: at the time `τ` the first `s` handles of `F_(s + t)` are on their way in front of the last
`t`. -/
def handleCrossing (s t : ℕ) : Set (Space × ℝ) :=
  {p | ∃ τ : I, p.2 = 2 * τ - 1 ∧ p.1 ∈ movedSurface fun i => exchangePath s t i τ}

/-- The morphism `c` is the **braiding** of the surfaces `F_s` and `F_t`: the class of two identity
cobordisms that cross each other, the first passing in front.

See more: habiro-claspers p.63
Convention: cobordisms are read upwards and seen from the side of negative second coordinates, so that a handle of `F_s` crosses over a handle of `F_t` on its way from the lower left to the upper right: a positive crossing. -/
def IsCobordismBraiding (s t : ℕ) (c : of s ⊗ of t ⟶ of t ⊗ of s) : Prop :=
  ∃ (N : Cobordism (t + s) (s + t)) (H : N.carrier ≃ₜ handleCrossing s t),
    (∀ x, (H (N.bottom x) : Space × ℝ) = (x.1, -1)) ∧
      (∀ x, (H (N.top x) : Space × ℝ) = (x.1, 1)) ∧
      (∀ p, (H (N.side p) : Space × ℝ) = (!₂[p.1 0, p.1 1, 0], p.1 2)) ∧
      CobordismClass.mk N = c

end FurtherTheory

end
