/-
The critical points of the state integral of a Neumann–Zagier datum.
-/
import Canon.KnotResurgence.NeumannZagier
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Critical points of the state integral

At leading order in `ħ` the integrand of the state integral of an enhanced Neumann–Zagier datum
is stationary at the logarithmic shapes `Z` with `A Z + B Z'' = π i ν`, where `Z''` is a logarithm
of `1 - e^(-Z)`.  Such shapes solve the gluing equations, but a solution of the gluing equations
has such logarithms only when the signs fit: half of an even row may have product `-1`.
Garoufalidis, Gu and Mariño attach an exponential series to each critical point.

## Main definitions

* `NeumannZagierDatum.criticalPoints`: the stationary logarithmic points.
* `NeumannZagierDatum.criticalShapes`: their shapes.
* `NeumannZagierDatum.atCriticalPoint`: the datum moved to a critical point.
* `NeumannZagierDatum.nondegenerateCriticalPoints`: those with non-zero one-loop invariant.
-/

noncomputable section

open Finset

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The **critical points** of the state integral of an enhanced Neumann–Zagier datum: the
logarithmic shapes `Z` with `A Z + B Z'' = π i ν` for logarithms `Z''` of the numbers
`1 - e^(-Z)`, that is, where the exponent of the integrand at order `ħ⁻¹` is stationary
(`NeumannZagierDatum.mem_criticalPoints_iff_stationary_exponent`). With the principal branch alone
no logarithms in the strip `0 ≤ Im Z ≤ 2π` of the conjugate shapes of the figure-eight knot are
stationary (`NeumannZagierDatum.exists_mem_criticalPoints_other_branch`). For a triangulated knot
exterior and its meridian the shapes of the critical points are all the solutions of the gluing
equations (`FurtherTheory.CriticalSolutions.mem_criticalShapes_iff_equation`).

See more: dimofte-garoufalidis-quantum-content-gluing p.26
See more: dimofte-garoufalidis-quantum-content-gluing p.27
Convention: every branch of the dilogarithm is allowed: `Z''` is any logarithm of `1 - e^(-Z)`, as p.26 needs: p.27's branch alone loses the figure-eight conjugate point; the trivial representation is not among the points; `det B ≠ 0` is the state integral's domain, the same set is used outside. -/
def criticalPoints : Set (ι → ℂ) :=
  {Z | ∃ Z'' : ι → ℂ, (∀ j, Complex.exp (Z'' j) = 1 - Complex.exp (-Z j)) ∧
    ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * Complex.I * D.ν i}

/-- The shapes `z = e^Z` of the critical points `Z`. -/
def criticalShapes : Set (ι → ℂ) :=
  {z | ∃ Z ∈ D.criticalPoints, ∀ j, Complex.exp (Z j) = z j}

/-- The shapes of critical points in terms of pairs of logarithms. -/
theorem mem_criticalShapes_iff {z : ι → ℂ} :
    z ∈ D.criticalShapes ↔ (∀ j, z j ≠ 0 ∧ z j ≠ 1) ∧ ∃ Z Z'' : ι → ℂ,
      (∀ j, Complex.exp (Z j) = z j ∧ Complex.exp (Z'' j) = 1 - 1 / z j) ∧
        ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * Complex.I * D.ν i := by
  have hexp : ∀ x y : ℂ, Complex.exp x = y → 1 - Complex.exp (-x) = 1 - 1 / y :=
    fun x y h => by rw [Complex.exp_neg, h, one_div]
  constructor
  · rintro ⟨Z, ⟨Z'', h'', heq⟩, hZ⟩
    refine ⟨fun j => ⟨hZ j ▸ Complex.exp_ne_zero _, fun h => ?_⟩, Z, Z'',
      fun j => ⟨hZ j, (h'' j).trans (hexp _ _ (hZ j))⟩, heq⟩
    refine Complex.exp_ne_zero (Z'' j) ?_
    rw [h'' j, hexp _ _ (hZ j), h, div_one, sub_self]
  · rintro ⟨-, Z, Z'', h, heq⟩
    exact ⟨Z, ⟨Z'', fun j => (h j).2.trans (hexp _ _ (h j).1).symm, heq⟩, fun j => (h j).1⟩

/-- The shapes of a critical point solve the gluing equations. -/
theorem equation_of_mem_criticalShapes {z : ι → ℂ} (h : z ∈ D.criticalShapes) (i : ι) :
    (∏ j, z j ^ D.A i j * (1 - 1 / z j) ^ D.B i j) = (-1 : ℂ) ^ D.ν i := by
  obtain ⟨-, Z, Z'', hexp, heq⟩ := D.mem_criticalShapes_iff.1 h
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, mul_comm, ← heq i, Complex.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, (hexp j).1, (hexp j).2]

/-- The datum **at a critical point**: the same matrices and flattening with the shapes of that
point. -/
def atCriticalPoint {z : ι → ℂ} (h : z ∈ D.criticalShapes) : NeumannZagierDatum ι :=
  { D with
    z := z
    z_ne := (D.mem_criticalShapes_iff.1 h).1
    equation := D.equation_of_mem_criticalShapes h }

/-- The **non-degenerate critical points of the state integral as algebraic numbers**: the shapes
`z = e^Z` of the points `Z` at which the leading exponent of the integrand is stationary with
non-degenerate second derivative
(`NeumannZagierDatum.mem_nondegenerateCriticalPoints_iff_fderiv`), so that the state integral has an
asymptotic expansion there by formal Gaussian integration.  Equivalently, they are the shapes of the
critical points with non-zero one-loop invariant.  There are finitely many of them
(`NeumannZagierDatum.finite_nondegenerateCriticalPoints`), with algebraic numbers as coordinates
(`NeumannZagierDatum.isAlgebraic_of_mem_nondegenerateCriticalPoints`).  These are the labels `σ` of
Garoufalidis–Gu–Mariño's set of critical points; the lifts `Z` of one `σ` are told apart by the
multicovering integer and have translated series.

See more: ggm-resurgent-structure-quantum p.3 ; dimofte-garoufalidis-quantum-content-gluing p.28
See more: dimofte-garoufalidis-quantum-content-gluing p.6
Convention: a point is the algebraic vector `σ = e^Z`, as on GGM's p.3; for `det B ≠ 0`, where the determinant of the Hessian and the one-loop invariant vanish together; degenerate points have no expansion and are left out. -/
def nondegenerateCriticalPoints : Set (ι → ℂ) :=
  {z | z ∈ D.criticalShapes ∧ ∀ h : z ∈ D.criticalShapes, (D.atCriticalPoint h).oneLoop ≠ 0}

end NeumannZagierDatum

end
