/-
A vertical string beside the hole of an annulus.
-/
import Canon.Lemmas.AnnularIsotopy.Examples.Pair

/-!
# A vertical string beside the hole

The annulus `A_{0,1}` has two marked points, one on the upper and one on the lower edge.  The tangle
`upright` is the vertical segment between them, on the right of the hole.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-- The marked points of the annulus `A_{0,1}`. -/
theorem mem_annulusMarks_zero_one {z : ℂ} :
    z ∈ annulusMarks 0 1 ↔ z.re = 3 / 2 ∧ (z.im = -(1 / 2) ∨ z.im = 3 / 2) := by
  rw [mem_annulusMarks]
  constructor
  · rintro (⟨⟨i, h1, h2, -⟩, -⟩ | ⟨⟨i, h1, h2, h3⟩, h⟩)
    · omega
    · obtain rfl : i = 1 := le_antisymm h2 h1
      norm_num at h3 h
      exact ⟨h3, h⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨⟨1, le_rfl, le_rfl, by rw [h1]; norm_num⟩, by simpa using h2⟩

/-- The equation of a vertical line. -/
def lineEq (x : ℝ) (z : ℂ) : ℝ := z.re - x

/-- The equation of a vertical line is a smooth function. -/
theorem contDiff_lineEq (x : ℝ) : ContDiff ℝ ∞ (lineEq x) :=
  Complex.reCLM.contDiff.sub contDiff_const

/-- The derivative of the equation of a vertical line in horizontal direction is `1`. -/
theorem fderiv_lineEq_one (x : ℝ) (p : ℂ) : fderiv ℝ (lineEq x) p 1 = 1 := by
  have h : HasFDerivAt (lineEq x) Complex.reCLM p := Complex.reCLM.hasFDerivAt.sub_const _
  rw [h.fderiv]
  simp

/-- The vertical segment between the two marked points of the annulus `A_{0,1}`. -/
noncomputable def upright : GeometricTangle (.empty false) (.marked 1) :=
  ofZeros (b := .marked 1) (lineEq (3 / 2)) (contDiff_lineEq _)
    (fun p hp => by
      change p ∈ frontier (annulus 0 1) at hp
      change _ ↔ p ∈ annulusMarks 0 1
      rw [mem_annulusMarks_zero_one, lineEq, sub_eq_zero]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rw [mem_frontier_annulus' (a := 7 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num)
        (by norm_num)] at hp
      rcases hp with ⟨-, -, h1 | h1 | h1 | h1⟩ | ⟨h1, -, -⟩
      · linarith
      · linarith
      · exact Or.inl h1
      · exact Or.inr h1
      · linarith [h1.2])
    (fun p _ _ => ⟨fun h => by simpa [fderiv_lineEq_one] using congrArg (fun L => L (1 : ℂ)) h,
      fun _ => by rw [fderiv_lineEq_one]; exact one_ne_zero⟩)
    (decide_eq_false (by norm_num [lineEq])) (decide_eq_false (by norm_num [lineEq]))

/-- The vertical segment consists of the points of the line `x = 3/2` whose height lies between
those of the two marked points. -/
theorem curve_upright :
    upright.curve = {z | z.re = 3 / 2 ∧ z.im ∈ Icc (-(1 / 2) : ℝ) (3 / 2)} := by
  ext z
  change z ∈ annulus 0 1 ∧ lineEq (3 / 2) z = 0 ↔ _
  rw [mem_annulus' (a := 7 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num),
    lineEq, sub_eq_zero]
  refine ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨?_, h.2⟩, fun h' => ?_⟩, h.1⟩⟩
  · rw [h.1]
    norm_num
  · linarith [h'.1.2, h.1]

end ComparisonTheorems.AnnularIsotopy.Examples
