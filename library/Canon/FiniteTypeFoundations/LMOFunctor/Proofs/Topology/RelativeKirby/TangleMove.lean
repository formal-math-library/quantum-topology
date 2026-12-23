/-
The moves between framed tangles with closed components on which surgery is done.
-/
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist
import Canon.Tangle.StringLinkClosure

/-!
# Moves between presentations by framed tangles

Two moves: a fixed-end isotopy with any renumbering and reversal of the closed components, and the
twist move, which removes a closed component framed `ε = ±1` that is in some chart of the box the
horizontal unit circle, and gives the strands through its disc `-ε` full twists.  These are the
moves of Fenn and Rourke relative to the ends of the arcs.

## Main definitions

* `FiniteTypeFoundations.RelativeKirby.IsTwistPair`
* `FiniteTypeFoundations.RelativeKirby.TangleMove`
-/

open Set
open Canon (fullTwist twistWall twistCylinder)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {a k : ℕ}

/-- The twist of the strands in the chart `c` of a neighbourhood of the cylinder: inside the image
of the cylinder it is `n` full twists read in the chart, elsewhere the identity. -/
def chartTwist (c : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) (n : ℤ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in if h : p ∈ c '' twistCylinder then c (fullTwist n h.choose) else p

/-- `S'` is `S` after surgery on a closed component of `S` framed `±1` that bounds a disc: in a
chart of the box the component is the horizontal unit circle, every other component misses the
wall of the cylinder over the disc and gets the opposite number of full twists. -/
def IsTwistPair (S : FramedTangleB a (k + 1)) (S' : FramedTangleB a k) : Prop :=
  ∃ (j : Fin (k + 1)) (ε : ℤ) (c : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 3))) (K : Canon.SpatialFramedLink)
    (i₀ : Fin K.numComponents),
    (ε = 1 ∨ ε = -1) ∧ IsOpen W ∧ twistCylinder ⊆ W ∧ ContDiffOn ℝ ∞ c W ∧ InjOn c W ∧
    MapsTo c W (TangleB.openBox S.width S.height) ∧
    (∀ x ∈ W, 0 < (fderiv ℝ (fun y => TangleB.toSpace (c y)) x).det) ∧
    K.curve i₀ = Canon.HopfPair.horizontalCircle ∧ K.framingNumber i₀ = ε ∧
    (∀ t, S.circle j t = c (K.curve i₀ t) ∧
      S.circleFrame j t = fderiv ℝ c (K.curve i₀ t) (K.framing i₀ t)) ∧
    S'.width = S.width ∧ S'.height = S.height ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t ∉ c '' twistWall ∧
      S'.arc i t = chartTwist c (-ε) (S.arc i t) ∧
      S'.arcFrame i t = fderiv ℝ (chartTwist c (-ε)) (S.arc i t) (S.arcFrame i t)) ∧
    ∀ l t, S.circle (j.succAbove l) t ∉ c '' twistWall ∧
      S'.circle l t = chartTwist c (-ε) (S.circle (j.succAbove l) t) ∧
      S'.circleFrame l t = fderiv ℝ (chartTwist c (-ε)) (S.circle (j.succAbove l) t)
        (S.circleFrame (j.succAbove l) t)

/-- The moves between framed tangles with some closed components: a fixed-end isotopy, the
closed components renumbered or run backwards, or a twist move. -/
inductive TangleMove : (Σ k, FramedTangleB a k) → (Σ k, FramedTangleB a k) → Prop
  | isotopy {k : ℕ} {S S' : FramedTangleB a k} (r : Fin k → Bool) :
      (S.reverse (fun _ => false) r).FixedEndIsotopic S' → TangleMove ⟨k, S⟩ ⟨k, S'⟩
  | twist {k : ℕ} {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k} :
      IsTwistPair S S' → TangleMove ⟨k + 1, S⟩ ⟨k, S'⟩

/-- In the chart the twist is the full twist. -/
theorem chartTwist_apply {c : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : twistCylinder ⊆ W) (hc : InjOn c W) (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ W) :
    chartTwist c n (c x) = c (fullTwist n x) := by
  by_cases h : c x ∈ c '' twistCylinder
  · rw [chartTwist, dif_pos h, hc (hW h.choose_spec.1) hx h.choose_spec.2]
  · rw [chartTwist, dif_neg h, Canon.fullTwist_of_notMem_twistCylinder n fun hm => h
      (mem_image_of_mem c hm)]

/-- Off the image of the cylinder the twist is the identity. -/
theorem chartTwist_of_notMem {c : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ} (n : ℤ) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ c '' twistCylinder) : chartTwist c n p = p :=
  dif_neg hp

end FiniteTypeFoundations.RelativeKirby

end
