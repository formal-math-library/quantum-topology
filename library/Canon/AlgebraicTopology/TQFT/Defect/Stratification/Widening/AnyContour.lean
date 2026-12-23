import Canon.AlgebraicTopology.TQFT.Defect.Stratification
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

namespace HorizontalContourWidening

open Set

/-- The jump contour in `ℂ × ℝ` at time `0`: `s ↦ (0, 0)` for `s ≤ 0` and `s ↦ (1, 0)` for
`s > 0`. The space `ℂ` is a Riemann surface, as in the source; the contour is not continuous.
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
noncomputable def jumpContour (s : ℝ) : ℂ × ℝ := (if s ≤ 0 then 0 else 1, 0)

/-- The declaration holds of the jump contour: it lies in the equal-time surface `ℂ × {0}`.
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
theorem isHorizontalContour_jumpContour : ChernSimons.IsHorizontalContour jumpContour :=
  ⟨0, by rintro _ ⟨s, rfl⟩; rfl⟩

/-- The source's assumption fails of the jump contour: it is not continuous, so it is not a
smooth contour in `ℂ × ℝ` (its space coordinate takes the values `0` and `1` and never `1/2`).
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
theorem not_continuous_jumpContour : ¬ Continuous jumpContour := by
  intro h
  have hf : Continuous fun s => (jumpContour s).1.re :=
    Complex.continuous_re.comp (continuous_fst.comp h)
  have hmem : (1 / 2 : ℝ) ∈ Icc (jumpContour 0).1.re (jumpContour 1).1.re := by
    norm_num [jumpContour]
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hf hmem
  by_cases h0 : s ≤ 0 <;> norm_num [jumpContour, h0] at hs

/-- The printed case given back: the unit circle of `ℂ` at time `t` is a continuous horizontal
contour.
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
theorem isHorizontalContour_circle (t : ℝ) :
    ChernSimons.IsHorizontalContour (fun z : Circle => ((z : ℂ), t)) ∧
      Continuous (fun z : Circle => ((z : ℂ), t)) :=
  ⟨⟨t, by rintro _ ⟨z, rfl⟩; rfl⟩, by fun_prop⟩

end HorizontalContourWidening
