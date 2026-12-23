/-
The weights of crossings of two bands of parallel oriented strands.
-/
import Canon.Lemmas.ColoredJones.Tail.CrossingWeight
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Crossings of bands

A band is a list of colours, one for each of its parallel strands, from the left to the right
with respect to its direction.  Two bands cross in a grid, whose weight is composed of the
weights of its crossings.

## Main definitions

* `Diagram.PD.BandState`, `Diagram.PD.bandCharge`: the states of a band and their weight
  `∑ (2 x - j)`.
* `Diagram.PD.strandKernel`, `Diagram.PD.bandKernel`: a strand across a band, and a band across
  a band.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

/-- The states of a band: an out count for each of its strands, from the left to the right. -/
@[reducible] def BandState : List ℕ → Type
  | [] => Unit
  | j :: L => Fin (j + 1) × BandState L

instance instFintypeBandState : ∀ L, Fintype (BandState L)
  | [] => inferInstanceAs (Fintype Unit)
  | j :: L =>
    haveI := instFintypeBandState L
    inferInstanceAs (Fintype (Fin (j + 1) × BandState L))

instance instDecidableEqBandState : ∀ L, DecidableEq (BandState L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | j :: L =>
    haveI := instDecidableEqBandState L
    inferInstanceAs (DecidableEq (Fin (j + 1) × BandState L))

/-- The weight `∑ (2 x - j)` of a state of a band. -/
def bandCharge : ∀ L, BandState L → ℤ
  | [], _ => 0
  | j :: L, s => 2 * (s.1 : ℕ) - j + bandCharge L s.2

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- An under strand of colour `i` across the band `M`: it meets the left strand first at one kind
of crossing and the right one first at the other.  The pairs are the arriving and the leaving
states. -/
noncomputable def strandKernel (pos : Bool) (i : ℕ) :
    ∀ M, Fin (i + 1) → BandState M → Fin (i + 1) → BandState M → R
  | [], u, _, x, _ => if u = x then 1 else 0
  | l :: M, u, v, x, y => ∑ c : Fin (i + 1),
    cond pos (crossingKernel η A φ pos i l u v.1 c y.1 * strandKernel pos i M c v.2 x y.2)
      (strandKernel pos i M u v.2 c y.2 * crossingKernel η A φ pos i l c v.1 x y.1)

/-- The band `L` under the band `M`: the over band meets the right strand of `L` first at one
kind of crossing and the left one first at the other. -/
noncomputable def bandKernel (pos : Bool) :
    ∀ L M, BandState L → BandState M → BandState L → BandState M → R
  | [], _, _, v, _, y => if v = y then 1 else 0
  | i :: L, M, u, v, x, y => ∑ c : BandState M,
    cond pos (bandKernel pos L M u.2 v x.2 c * strandKernel η A φ pos i M u.1 c x.1 y)
      (strandKernel η A φ pos i M u.1 v x.1 c * bandKernel pos L M u.2 c x.2 y)

variable {η A φ}

/-- Bands of one strand cross with the weight of a crossing. -/
theorem bandKernel_singleton (pos : Bool) (i j : ℕ) (u x : BandState [i]) (v y : BandState [j]) :
    bandKernel η A φ pos [i] [j] u v x y =
      crossingKernel η A φ pos i j u.1 v.1 x.1 y.1 := by
  have h : ∀ a b : Fin (i + 1), ∀ c d : BandState [j],
      strandKernel η A φ pos i [j] a c b d = crossingKernel η A φ pos i j a c.1 b d.1 := by
    intro a b c d
    cases pos <;> simp [strandKernel]
  cases pos <;> simp [bandKernel, h]

end PD

end Diagram
