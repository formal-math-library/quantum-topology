/-
Rotations of complex planes by `i` on a line and by `-i` on a second line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Rotations of a line and a complement

A vector `z` and a linear form `μ` with `μ z = 1` define a complex linear map with square `-1`: it
is multiplication by `i` on the line of `z`, and by `-i` on the kernel of `μ`.  If the kernel
contains the conjugate vector, then the map keeps the real vectors of the plane of both vectors.

## Main definition

* `BareCurves.lineTurn z μ`: the map.

## Main results

* `BareCurves.star_lineTurn`: it keeps real vectors.
* `BareCurves.exists_eq_smul_add_star`, `BareCurves.linearIndependent_pair`: changes of the vector
  `z` in its plane.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The rotation that is multiplication by `i` on the vector `z`, where the form `μ` is one, and by
`-i` on the kernel of `μ`. -/
def lineTurn (z : V) (μ : V →L[ℂ] ℂ) : V →L[ℂ] V :=
  Complex.I • ((2 : ℂ) • μ.smulRight z - .id ℂ V)

theorem lineTurn_apply (z : V) (μ : V →L[ℂ] ℂ) (x : V) :
    lineTurn z μ x = Complex.I • ((2 * μ x) • z - x) := by
  simp [lineTurn, mul_smul]

theorem lineTurn_lineTurn {z : V} {μ : V →L[ℂ] ℂ} (h : μ z = 1) (x : V) :
    lineTurn z μ (lineTurn z μ x) = -x := by
  rw [lineTurn_apply, lineTurn_apply, map_smul, map_sub, map_smul, h, smul_eq_mul, smul_eq_mul]
  have h1 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (norm := module) h1 • x

/-- Smooth vectors and forms give smooth rotations. -/
theorem contMDiff_lineTurn {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {z : N → V} {μ : N → V →L[ℂ] ℂ} (hz : ContMDiff K 𝓘(ℝ, V) ∞ z)
    (hμ : ContMDiff K 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ) :
    ContMDiff K 𝓘(ℝ, V →L[ℂ] V) ∞ fun q => lineTurn (z q) (μ q) := by
  have h1 : ContDiff ℂ ∞ fun L : V →L[ℂ] V => Complex.I • ((2 : ℂ) • L - .id ℂ V) :=
    ((contDiff_id.const_smul _).sub contDiff_const).const_smul _
  exact (h1.restrict_scalars ℝ).contMDiff.comp (((isBoundedBilinearMap_smulRight
    (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp (hμ.prodMk_space hz))

/-- The determinant of a real change of coordinates of a complex line. -/
theorem mul_star_sub_ne_zero {p q : ℂ} (h : Complex.normSq q < Complex.normSq p) :
    p * star p - q * star q ≠ 0 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.2 (sub_pos.2 h).ne'

/-- A vector and a second one with real coordinates in a plane are independent. -/
theorem linearIndependent_pair {z y : V} (h : LinearIndependent ℂ ![z, y]) {p q : ℂ}
    (hpq : Complex.normSq q < Complex.normSq p) :
    LinearIndependent ℂ ![p • z + q • y, star q • z + star p • y] := by
  have hD := mul_star_sub_ne_zero hpq
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (s * p + t * star q) (s * q + t * star p) (by
    rw [← hst]
    module)
  exact ⟨(mul_eq_zero.1 (show s * (p * star p - q * star q) = 0 by
    linear_combination star p * h1 - star q * h2)).resolve_right hD,
    (mul_eq_zero.1 (show t * (p * star p - q * star q) = 0 by
      linear_combination p * h2 - q * h1)).resolve_right hD⟩

variable [StarAddMonoid V] [StarModule ℂ V]

/-- The rotation of a line and its conjugate keeps the real vectors of their plane. -/
theorem star_lineTurn {z : V} {μ : V →L[ℂ] ℂ} (h : μ z = 1) (h' : μ (star z) = 0) (c : ℂ) :
    star (lineTurn z μ (c • z + star (c • z))) = lineTurn z μ (c • z + star (c • z)) := by
  have h1 : lineTurn z μ (c • z + star (c • z)) = Complex.I • (c • z - star (c • z)) := by
    rw [lineTurn_apply, map_add, star_smul, map_smul, map_smul, h, h', smul_eq_mul, smul_eq_mul]
    module
  rw [h1, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I]
  module

/-- Real vectors of the plane of a vector and its conjugate, for another vector. -/
theorem exists_eq_smul_add_star {z z' : V} {p q : ℂ} (h : z' = p • z + q • star z)
    (hpq : Complex.normSq q < Complex.normSq p) (c : ℂ) :
    ∃ c' : ℂ, c • z + star (c • z) = c' • z' + star (c' • z') := by
  have hD := mul_star_sub_ne_zero hpq
  have hD' : star (p * star p - q * star q) = p * star p - q * star q := by
    simp [mul_comm]
  set D := p * star p - q * star q with hDdef
  refine ⟨(star p * c - star q * star c) / D, ?_⟩
  have h1 : (star p * c - star q * star c) / D * p +
      star ((star p * c - star q * star c) / D) * star q = c := by
    rw [star_div₀, hD', star_sub, star_mul', star_mul', star_star, star_star, star_star]
    field_simp
    rw [hDdef]
    ring
  have h2 := congrArg star h1
  rw [star_add, star_mul', star_mul', star_star, star_star] at h2
  rw [h]
  simp only [star_smul, star_add, star_star]
  linear_combination (norm := module) -(h1 • z) - h2 • star z

end BareCurves

end
