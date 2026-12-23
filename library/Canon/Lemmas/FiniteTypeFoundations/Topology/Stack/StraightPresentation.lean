/-
Surgery presentations with straight tubes at the ends of the arcs.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.EndDiscs

/-!
# Presentations with straight ends

Presentations which can be stacked without corners: near their ends the tubes of the arcs go
straight into the cube at constant speeds and the framing of the arcs is constant.  Stacking puts
one cube on another and halves the heights; a bottom arc of the upper cube and the top arc of the
lower one over the same points then close up to a circle.

## Main definitions

* `FiniteTypeFoundations.IsFilledBy`: the surgery clause of a surgery presentation, for given tubes.
* `FiniteTypeFoundations.TubesStraight`, `FiniteTypeFoundations.IsStraightPresentation`.
* `FiniteTypeFoundations.upperHalf`, `FiniteTypeFoundations.lowerHalf`: the two halves of the cube.
* `FiniteTypeFoundations.IsStackedTubes`: the tubes of one cube stacked on another.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The tangle `B` is the surgery along the tubes `J` in the cube of the tubes `K` of the arcs:
the clause on surgery of `IsSurgeryOn`, for given tubes. -/
def IsFilledBy (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space)
    (B : BottomTopTangle g f) : Prop :=
  ∃ (h : C(cubeExterior J, B.carrier))
    (ν : Fin k → C(Circle × Metric.closedBall (0 : ℂ) 1, B.carrier)),
    Function.Injective h ∧
    Function.Injective (fun p : Fin k × (Circle × Metric.closedBall (0 : ℂ) 1) => ν p.1 p.2) ∧
    (range h ∪ ⋃ j, range (ν j)) = univ ∧
    (∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1) ∧
    (∀ (q : cubeExterior J) (q' : modelSurface 0 0), (q : Space) = q' →
      h q = B.param q') ∧
    (∀ (q : cubeExterior J) (a : ArcIndex g f) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p) ∧
    ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) →
        h q = ν j (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)

/-- The vertical direction into the cube from the face of a component. -/
def inward (a : ArcIndex g f) : Space :=
  !₂[0, 0, -faceHeight (ArcIndex.isTop a)]

/-- Within the distance `δ` of the parameters `0` and `1` the tubes run straight along the
vertical through their end discs, the component `a` with the speed `c a`. -/
def TubesStraight (K : ArcIndex g f → ℝ × ℂ → Space) (c : ArcIndex g f → ℝ) (δ : ℝ) : Prop :=
  ∀ a w t, |t| < δ →
    K a (t, w) = flatEnd a false w + (c a * t) • inward a ∧
      K a (1 + t, w) = flatEnd a true w - (c a * t) • inward a

/-- A surgery presentation in a box of width `2` with straight tubes of the speeds `c` at the ends
of the arcs, where the framing of the arcs is constant. -/
def IsStraightPresentation (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f)
    (c : ArcIndex g f → ℝ) : Prop :=
  S.width = 2 ∧ (∀ a, 0 < c a) ∧
    ∃ (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (δ : ℝ),
      0 < δ ∧ AreTubesOf S K J ∧ TubesStraight K c δ ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → S.arcFrame i t = (0, -1, 0)) ∧
      IsFilledBy K J B

/-- A straight presentation is a surgery presentation. -/
theorem IsStraightPresentation.isSurgeryPresentation {S : FramedTangleB (g + f) k}
    {B : BottomTopTangle g f} {c : ArcIndex g f → ℝ} (h : IsStraightPresentation S B c) :
    IsSurgeryOn S B := by
  obtain ⟨-, -, K, J, δ, -, hT, -, -, hF⟩ := h
  exact ⟨K, J, hT, hF⟩

/-- The map of the cube onto its upper half. -/
def upperHalf (q : Space) : Space :=
  !₂[q 0, q 1, (q 2 + 1) / 2]

/-- The map of the cube onto its lower half. -/
def lowerHalf (q : Space) : Space :=
  !₂[q 0, q 1, (q 2 - 1) / 2]

theorem upperHalf_injective : Function.Injective upperHalf := fun p q h => by
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [upperHalf] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

theorem lowerHalf_injective : Function.Injective lowerHalf := fun p q h => by
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [lowerHalf] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

theorem contDiff_upperHalf : ContDiff ℝ ∞ upperHalf := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [upperHalf, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

theorem contDiff_lowerHalf : ContDiff ℝ ∞ lowerHalf := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [lowerHalf, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- **The end discs agree at the seam.** The last disc of a bottom arc of the upper cube is the
first one of the top arc of the lower cube over the same points, and conversely. -/
theorem upperHalf_flatEnd_inr {n : ℕ} (j : Fin g) (e : Bool) (w : ℂ) :
    upperHalf (flatEnd (Sum.inr j : ArcIndex n g) e w) =
      lowerHalf (flatEnd (Sum.inl j : ArcIndex g f) (!e) w) := by
  ext i
  fin_cases i <;> cases e <;>
    simp [upperHalf, lowerHalf, flatEnd, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd,
      ArcIndex.isTop, faceHeight]

variable {l m n : ℕ}

/-- The tubes `K`, `J` of a stack of two cubes with the tubes `KA`, `JA` and `KB`, `JB`: the
seam components come first, and are run first in the upper cube. -/
structure IsStackedTubes (KA : ArcIndex g k → ℝ × ℂ → Space) (JA : Fin l → ℝ × ℂ → Space)
    (KB : ArcIndex k f → ℝ × ℂ → Space) (JB : Fin m → ℝ × ℂ → Space)
    (e : Fin k ⊕ (Fin l ⊕ Fin m) ≃ Fin n)
    (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin n → ℝ × ℂ → Space) : Prop where
  /-- The top arcs are those of the upper cube. -/
  upper_arc : ∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 →
    K (.inl a) (t, w) = upperHalf (KA (.inl a) (t, w))
  /-- The bottom arcs are those of the lower cube. -/
  lower_arc : ∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 →
    K (.inr a) (t, w) = lowerHalf (KB (.inr a) (t, w))
  /-- The circles of the upper cube. -/
  upper_circle : ∀ i t w, ‖w‖ ≤ 2 → J (e (.inr (.inl i))) (t, w) = upperHalf (JA i (t, w))
  /-- The circles of the lower cube. -/
  lower_circle : ∀ i t w, ‖w‖ ≤ 2 → J (e (.inr (.inr i))) (t, w) = lowerHalf (JB i (t, w))
  /-- The first half of a seam circle. -/
  upper_seam : ∀ j t w, t ∈ Icc (0 : ℝ) (1 / 2) → ‖w‖ ≤ 2 →
    J (e (.inl j)) (t, w) = upperHalf (KA (.inr j) (2 * t, w))
  /-- The second half of a seam circle. -/
  lower_seam : ∀ j t w, t ∈ Icc (1 / 2 : ℝ) 1 → ‖w‖ ≤ 2 →
    J (e (.inl j)) (t, w) = lowerHalf (KB (.inl j) (2 * t - 1, w))
  /-- The circles close. -/
  periodic : ∀ i t w, ‖w‖ ≤ 2 → J i (t + 1, w) = J i (t, w)

end FiniteTypeFoundations

end
