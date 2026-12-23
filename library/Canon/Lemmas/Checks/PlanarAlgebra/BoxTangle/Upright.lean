import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic

/-!
# Drawings with upright boxes

A list of slices, read downwards, is drawn with strings that go up and down except at the cups and
caps, and with upright boxes, which have half of their marked points on their lower edge.

## Main definitions

* `Checks.BoxTangle.IsUprightDrawing`: a drawing in which the boxes are shrunk to points.
* `Checks.BoxTangle.IsUprightBoxDrawing`: a drawing with boxes in the standard box.
* `Checks.BoxTangle.IsUnwinding`: an upright box is turned until all its marked points are on top.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type}

/-- The rays from the origin to the marked points of a standard `m`-box with its centre there, and
the origin. -/
def cross (m : ℕ) : Set ℂ :=
  {w | w = 0 ∨ centre m + w ∈ spokes m}

/-- The slice `g` is what one meets at the point `z` of `S` when `S` is scanned: a cup is a minimum,
a cap is a maximum, and the box `i`, of size `m i`, is shrunk to the point `v i`, from which the
strings run to its marked points. -/
def IsUprightEvent (m : ι → ℕ) (v : ι → ℂ) (S : Set ℂ) (g : ShadedPlanar.Slice ι) (z : ℂ) : Prop :=
  z ∈ S ∧ leftCount S z = g.pos ∧
    match g with
    | .min _ => IsMinAt S z
    | .max _ => IsMaxAt S z
    | .disc _ i => v i = z ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w - z ∈ cross (m i)

/-- The set `S`, with the points `v`, is a drawing of the slices `x`, which are read downwards,
between the heights `s` and `t`. It consists of vertical half lines over the points of `A` below the
height `s` and over those of `B` above the height `t`, it lies in the strip `|re| < r`, and its
strings go up and down except at the events, which are the slices of `x` from the top to the
bottom. -/
structure IsUprightDrawing (m : ι → ℕ) (v : ι → ℂ) (s t r : ℝ) (A : Set ℝ)
    (x : List (ShadedPlanar.Slice ι)) (B : Set ℝ) (S : Set ℂ) : Prop where
  isClosed : IsClosed S
  abs_re_lt : ∀ z ∈ S, |z.re| < r
  below : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A)
  above : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B)
  events : ∃ e : List ℂ, e.Pairwise (fun a b => b.im < a.im) ∧
    List.Forall₂ (IsUprightEvent m v S) x e ∧ ∀ z ∈ S, z ∈ e ∨ IsRegularAt S z

/-- The set `S` is a drawing of the slices `x`, read downwards, in the standard `k`-box, with `k`
strings below and `k` above, which are vertical near the edges of the box and outside. The box `i`
is the standard `m i`-box made smaller by `l i`, with its centre at `v i`. In a disc about this box
the strings run to its marked points; inside the box they are to be erased. -/
structure IsUprightBoxDrawing (m : ι → ℕ) (k : ℕ) (x : List (ShadedPlanar.Slice ι)) (v : ι → ℂ)
    (l : ι → ℝ) (S : Set ℂ) : Prop where
  isDrawing : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), IsUprightDrawing m
    (fun i => v i - (((k : ℝ) + 1) / 2 : ℝ)) δ (1 - δ) (((k : ℝ) + 1) / 2) (places k) x (places k)
    ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) '' S)
  pos : ∀ i, 0 < l i
  subset : ∀ i, closedBall (v i) (l i * (m i + 2)) ⊆ interior (standardBox k)
  disjoint : Pairwise fun i j =>
    Disjoint (closedBall (v i) (l i * (m i + 2))) (closedBall (v j) (l j * (m j + 2)))
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)), z ∈ S ↔ z - v i ∈ cross (m i)

/-- A box about the origin is turned by the diffeomorphism `φ`: inside it is the turn `J`, and its
lower strings are led up on the right, so that the cross becomes the set `M`. -/
structure IsUnwinding (m : ℕ) (s : ℝ) (J φ : ℂ ≃ₜ ℂ) (ρ : ℝ) (M : Set ℂ) : Prop where
  diffeo : IsOrientedDiffeo φ
  norm_eq : ∀ w, ‖φ w‖ = ‖w‖
  eq_self : ∀ w, 1 ≤ ‖w‖ → φ w = w
  pos : 0 < ρ
  lt : 2 * ρ < 1
  inner : ∀ z, ‖J z‖ ≤ 1 → φ (ρ * s * (z - centre m)) = ρ * J z
  mem_iff : ∀ w, ρ * s / 4 ≤ ‖w‖ → (w ∈ cross m ↔ φ w ∈ M)
  isClosed : IsClosed M
  outer : ∀ w, 1 ≤ ‖w‖ → (w ∈ M ↔ w ∈ cross m)
  cone : ∀ w, ‖w‖ ≤ 2 * ρ → (w ∈ M ↔ w ∈ cone (2 * m))
  re_nonneg : ∀ w ∈ M, w.im = 0 → 0 ≤ w.re
  events : ∃ e : List ℂ, e.Pairwise (fun a b => a.im < b.im) ∧
    List.Forall₂ (fun g z => z ∈ M ∧ leftCount M z = g.pos ∧ IsMaxAt M z)
      (ShadedPlanar.maxes (ι := ℕ) m m) e ∧
    (∀ z ∈ e, 0 < z.im ∧ ∀ w ∈ M, w.im = z.im → ‖w‖ < 1) ∧
    ∀ w ∈ M, w = 0 ∨ w ∈ e ∨ IsRegularAt M w

end Checks.BoxTangle

end
