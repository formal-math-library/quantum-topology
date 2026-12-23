/-
Twist pairs in standard position.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TangleMove
import Canon.Lemmas.StatementNotions.BlowDown.TwistedTangle

/-!
# Twist pairs in standard position

A twist pair is in standard position when its circle is a small horizontal circle about a point of
the plane of the diagram, framed with `ε` turns.  It is in row position
when moreover all other components run vertically in that plane near the height of the circle,
those through its disc to the left of the others, so that the twisted ones are a turned cable.

## Main definitions

* `FiniteTypeFoundations.RelativeKirby.IsStandardTwist`
* `FiniteTypeFoundations.RelativeKirby.IsRowTwist`
-/

open Set Real

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open TangleB (Curve.graphRays Curve.graphFrames Curve.spunPath)
open StatementNotions.BlowDown

variable {a k : ℕ}

/-- A twist pair in standard position. -/
structure IsStandardTwist (S : FramedTangleB a (k + 1)) (S' : FramedTangleB a k) (j : Fin (k + 1))
    (ε : ℤ) (x₀ r z₀ h : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  pos : 0 < r ∧ r < 1 ∧ 0 < h
  inside : r < x₀ ∧ x₀ + r < S.width ∧ h < z₀ ∧ z₀ + h < S.height
  circle_eq : ∀ t, S.circle j t = ringPoint x₀ r z₀ t
  frame_eq : ∀ t, S.circleFrame j t = ringField r h ε t
  size_eq : S'.width = S.width ∧ S'.height = S.height
  arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t ∉ ringWall x₀ r z₀ h ∧
    S'.arc i t = ringTwist x₀ r z₀ h (-ε) (S.arc i t) ∧
    S'.arcFrame i t = fderiv ℝ (ringTwist x₀ r z₀ h (-ε)) (S.arc i t) (S.arcFrame i t)
  circle : ∀ l t, S.circle (j.succAbove l) t ∉ ringWall x₀ r z₀ h ∧
    S'.circle l t = ringTwist x₀ r z₀ h (-ε) (S.circle (j.succAbove l) t) ∧
    S'.circleFrame l t = fderiv ℝ (ringTwist x₀ r z₀ h (-ε)) (S.circle (j.succAbove l) t)
      (S.circleFrame (j.succAbove l) t)

/-- A twist pair in row position: within `2 h` of the circle the strands are vertical over the
increasing abscissas of `cable` and `Rc`, the turn is made between `z₀ - h` and `z₀ + h`, and
elsewhere the two tangles agree. -/
structure IsRowTwist (S : FramedTangleB a (k + 1)) (S' : FramedTangleB a k) (j : Fin (k + 1))
    (ε : ℤ) (x₀ r z₀ h : ℝ) (cable Rc : List (ℝ × Bool)) : Prop where
  sign : ε = 1 ∨ ε = -1
  pos : 0 < r ∧ r < 1 ∧ 0 < h
  inside : r < x₀ ∧ x₀ + r < S.width ∧ 2 * h < z₀ ∧ z₀ + 2 * h < S.height
  circle_eq : ∀ t, S.circle j t = ringPoint x₀ r z₀ t
  size_eq : S'.width = S.width ∧ S'.height = S.height
  sorted : (cable ++ Rc).Pairwise fun q q' => q.1 < q'.1
  cable_mem : ∀ q ∈ cable, |q.1 - x₀| < r
  right_mem : ∀ q ∈ Rc, x₀ + r < q.1 ∧ q.1 < S.width
  mem_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - z₀| ≤ 2 * h →
    (q ∈ S.toTangleB.orientedCarrier ↔ q ∈ ringRays x₀ r z₀ 1 ∪
      ⋃ b ∈ cable ++ Rc, Curve.graphRays S.height (fun _ => (b.1, 0)) b.2)
  frame_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - z₀| ≤ 2 * h →
    (q ∈ S.framing ↔ q ∈ ringFrames x₀ r z₀ h ε ∪
      ⋃ b ∈ cable ++ Rc, Curve.graphFrames S.height (fun _ => (b.1, 0)) fun _ => 0)
  twisted_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - z₀| ≤ 2 * h →
    (q ∈ S'.toTangleB.orientedCarrier ↔
      q ∈ (⋃ b ∈ Rc, Curve.graphRays S.height (fun _ => (b.1, 0)) b.2) ∪
        ⋃ b ∈ cable, Curve.graphRays S.height
          (Curve.spunPath x₀ b.1 (twistPhase (-ε) z₀ h)) b.2)
  twisted_frame_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - z₀| ≤ 2 * h →
    (q ∈ S'.framing ↔
      q ∈ (⋃ b ∈ Rc, Curve.graphFrames S.height (fun _ => (b.1, 0)) fun _ => 0) ∪
        ⋃ b ∈ cable, Curve.graphFrames S.height
          (Curve.spunPath x₀ b.1 (twistPhase (-ε) z₀ h)) (twistPhase (-ε) z₀ h))
  off_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), h ≤ |q.1.2.2 - z₀| →
    ((q ∈ S'.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier) ∧
      (q ∈ S'.framing ↔ q ∈ S.framing))

end FiniteTypeFoundations.RelativeKirby

end
