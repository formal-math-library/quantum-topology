/-
Sliding the handles of a standard surface about in its square.
-/
import Canon.FurtherTheory.CobordismBraiding

/-!
# Sliding the handles of a surface

The handles of the surface `F_n` stand in a row on a square.  An isotopy of the square which fixes
its boundary and moves the feet of every handle by translations slides the handles about; when the
feet end at standard places, it gives a homeomorphism of `F_n`.

## Main definitions

* `FurtherTheory.SlidesHandles d φ`: the homeomorphism `φ` slides the handles along the paths `d`.
-/

open FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace FurtherTheory

/-- The rectangle in the plane of the square that contains the two feet of handle `i` of `F_n`,
with a margin. -/
def footRegion (n : ℕ) (i : Fin n) : Set (ℝ × ℝ) :=
  {p | |handleCoord n i !₂[p.1, p.2, 0]| ≤ 5 / 12 ∧ |p.2| ≤ 1 / 6}

/-- The homeomorphism `φ` of `F_n` **slides the handles** along the paths `d`.  It is the end of an
isotopy of the plane which is constant outside the interior of the square and translates the feet of
handle `i` by the vector `d i τ` at the time `τ`, the first coordinate being stretched so that
neighbouring handles have distance `1`. -/
def SlidesHandles {n : ℕ} (d : Fin n → I → ℝ × ℝ) (φ : standardSurface n ≃ₜ standardSurface n) :
    Prop :=
  ∃ Φ : C(I × (ℝ × ℝ), ℝ × ℝ),
    (∀ τ, Function.Bijective fun p => Φ (τ, p)) ∧ (∀ p, Φ (0, p) = p) ∧
    (∀ τ p, 1 ≤ max |p.1| |p.2| → Φ (τ, p) = p) ∧
    (∀ τ i, ∀ p ∈ footRegion n i, Φ (τ, p) = p + (2 / ((n : ℝ) + 1) * (d i τ).1, (d i τ).2)) ∧
    ∀ q : standardSurface n, (φ q : Space) =
      !₂[(Φ (1, ((q : Space) 0, (q : Space) 1))).1, (Φ (1, ((q : Space) 0, (q : Space) 1))).2,
        (q : Space) 2]

end FurtherTheory

end
