/-
Links in bridge position with respect to the equator of the 3-sphere.
-/
import Canon.Lemmas.BranchedCover.BridgeBall
import Canon.Lemmas.Jordan.Arc
import Canon.Manifold.Models.ClosedBallDouble
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Links in bridge position

The equator of the 3-sphere is the boundary of two balls, its closed hemispheres.  A plane point
`z` gives the direction of `(re z, im z, -1)` on the lower half of the equator.  Two families of
disjoint arcs of the plane with the same ends give a link: over the upper arcs bridges in one
ball, over the lower ones bridges in the other, with one height, half the distance to the ends.

## Main definitions

* `BranchedCover.BridgeModel.dir`: the direction of a plane point.
* `BranchedCover.BridgeModel.BridgeData`: the two families of arcs.
* `BranchedCover.BridgeModel.BridgeData.carrier`: their link.
-/

open Set Metric Manifold

noncomputable section

namespace BranchedCover.BridgeModel

/-- The unit vector in the direction of `(re z, im z, -1)`. -/
def dir (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ‖(!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3))‖⁻¹ • !₂[z.re, z.im, -1]

theorem dir_lift_ne_zero (z : ℂ) : (!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp at this

theorem norm_dir (z : ℂ) : ‖dir z‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (dir_lift_ne_zero z))]

theorem dir_two_neg (z : ℂ) : dir z 2 < 0 := by
  simp [dir, norm_pos_iff.2 (dir_lift_ne_zero z)]

theorem dir_injective : Function.Injective dir := by
  intro z z' h
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  have hn : ‖(!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(!₂[z'.re, z'.im, -1] : EuclideanSpace ℝ (Fin 3))‖ := by simpa [dir] using h2
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  have hne := norm_ne_zero_iff.2 (dir_lift_ne_zero z')
  simp [dir, hn, hne] at h0 h1
  exact Complex.ext h0 h1

theorem continuous_dir : Continuous dir := by
  have h : Continuous fun z : ℂ => (!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (h.norm.inv₀ fun z => norm_ne_zero_iff.2 (dir_lift_ne_zero z)).smul h

/-- The height of the bridges with ends at the points `P`: half the distance to them, at most a
half. -/
def bridgeHeight (P : Set (EuclideanSpace ℝ (Fin 3))) (σ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min 1 (infDist σ P) / 2

theorem continuous_bridgeHeight (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Continuous (bridgeHeight P) :=
  ((continuous_const.min (continuous_infDist_pt P)).div_const 2)

theorem bridgeHeight_mem_Ico (P : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3)) : bridgeHeight P σ ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (le_min zero_le_one infDist_nonneg) zero_le_two, by
    rw [bridgeHeight]; linarith [min_le_left (1 : ℝ) (infDist σ P)]⟩

theorem bridgeHeight_eq_zero_iff {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P)
    (hne : P.Nonempty) (σ : EuclideanSpace ℝ (Fin 3)) : bridgeHeight P σ = 0 ↔ σ ∈ P := by
  rw [bridgeHeight, div_eq_zero_iff, hP.mem_iff_infDist_zero hne]
  constructor
  · rintro (h | h)
    · rcases min_choice (1 : ℝ) (infDist σ P) with h' | h' <;> rw [h'] at h
      · exact absurd h one_ne_zero
      · exact h
    · exact absurd h two_ne_zero
  · intro h
    simp [h]

/-- Two families of `k` disjoint arcs of the plane with the same ends. -/
structure BridgeData (k : ℕ) where
  /-- The upper arcs. -/
  upper : Fin k → Set ℂ
  /-- The lower arcs. -/
  lower : Fin k → Set ℂ
  /-- The ends of the upper arcs. -/
  upperEnd : Fin k → Bool → ℂ
  /-- The ends of the lower arcs. -/
  lowerEnd : Fin k → Bool → ℂ
  isArc_upper : ∀ i, Jordan.IsArc (upper i) (upperEnd i false) (upperEnd i true)
  isArc_lower : ∀ i, Jordan.IsArc (lower i) (lowerEnd i false) (lowerEnd i true)
  disjoint_upper : Pairwise fun i j => Disjoint (upper i) (upper j)
  disjoint_lower : Pairwise fun i j => Disjoint (lower i) (lower j)
  ends_eq : range (fun e : Fin k × Bool => upperEnd e.1 e.2) =
    range fun e : Fin k × Bool => lowerEnd e.1 e.2

namespace BridgeData

variable {k : ℕ} (D : BridgeData k)

/-- The points of the equator at which the link crosses it. -/
def points : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun e : Fin k × Bool => dir (D.upperEnd e.1 e.2)

/-- The bridges over the arcs `A`, in the coordinates of either ball. -/
def bridges (A : Fin k → Set ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  bridgeSet (bridgeHeight D.points) (dir '' ⋃ i, A i)

/-- The link of the data in the 3-sphere. -/
def carrier : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ClosedBall.hemisphere 1 '' {x | x.val ∈ D.bridges D.upper} ∪
    ClosedBall.hemisphere (-1) '' {x | x.val ∈ D.bridges D.lower}

end BridgeData

end BranchedCover.BridgeModel
