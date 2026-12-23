import Canon.Hyperbolic.HalfSpaceModel
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open scoped MatrixGroups OnePoint ENNReal
open MeasureTheory Complex

/-- The upper half-space model of hyperbolic space in every positive dimension: `UpperHalfSpace n`
consists of the points `(x₀, …, xₙ)` of `ℝⁿ⁺¹` with `xₙ > 0`, and its metric is
`UpperHalfSpace.riemannianMetric`. The default `n = 2` gives hyperbolic 3-space, the points
`(x, y, z)` of `ℝ³` with `z > 0`. As for Mathlib's `UpperHalfPlane`, this is a structure, not a
subtype, so the Euclidean metric and uniformity of `ℝⁿ⁺¹` are not inherited; only the subspace
topology and the Borel structure are transferred.

See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: gukov-a-polynomial p.13
Convention: the model of dimension `n + 1` has coordinates `x₀, …, xₙ`, the last one being the height; the dimension argument defaults to hyperbolic 3-space, `n = 2`. -/
@[ext]
structure UpperHalfSpace (n : ℕ := 2) where
  /-- The point `(x₀, …, xₙ)` of `ℝⁿ⁺¹`. -/
  protected coe : EuclideanSpace ℝ (Fin (n + 1))
  /-- The last coordinate is positive. -/
  last_pos : 0 < coe (Fin.last n)

namespace UpperHalfSpace

attribute [coe] UpperHalfSpace.coe

variable {n : ℕ}

/-- The inclusion `Hⁿ⁺¹ ⊆ ℝⁿ⁺¹`. -/
instance : CoeOut (UpperHalfSpace n) (EuclideanSpace ℝ (Fin (n + 1))) := ⟨UpperHalfSpace.coe⟩

/-- The subspace topology of `Hⁿ⁺¹ ⊆ ℝⁿ⁺¹` (the topology of the hyperbolic metric). -/
instance : TopologicalSpace (UpperHalfSpace n) := .induced UpperHalfSpace.coe inferInstance

/-- The Borel structure of `Hⁿ⁺¹ ⊆ ℝⁿ⁺¹`. -/
instance : MeasurableSpace (UpperHalfSpace n) := .comap UpperHalfSpace.coe inferInstance

/-- A point `(x, y, z)` of `H³` has positive height `z`. -/
theorem height_pos (p : UpperHalfSpace) : 0 < p.coe 2 := p.last_pos

/-- The hyperbolic metric `ds² = (dx₀² + ⋯ + dxₙ²) / xₙ²` at `p`, on the tangent space `ℝⁿ⁺¹`
(`Hⁿ⁺¹` is open in `ℝⁿ⁺¹`): the metric `Hyperbolic.HalfSpaceModel.metric` at the point `p`.
For `n = 2` it is `(dx² + dy² + dz²) / z²`.

See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: gukov-a-polynomial p.13 -/
def riemannianMetric (p : UpperHalfSpace n) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  Hyperbolic.HalfSpaceModel.metric ⟨p.1, p.2⟩

/-- The density `1 / xₙⁿ⁺¹ = √(det g)` of the Riemannian volume of `Hⁿ⁺¹` against Lebesgue
measure. -/
def volumeDensity (p : UpperHalfSpace n) : ℝ := (p.1 (Fin.last n) ^ (n + 1))⁻¹

/-- The hyperbolic volume measure `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` on `Hⁿ⁺¹`, the volume of the Riemannian
metric `(dx₀² + ⋯ + dxₙ²) / xₙ²`. For `n = 2` it is `dx dy dz / z³`.

See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: thurston-gt3m-notes p.175 -/
def hyperbolicMeasure : Measure (UpperHalfSpace n) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).comap UpperHalfSpace.coe).withDensity
    fun p => ENNReal.ofReal (volumeDensity p)

/-- The point `(x, y, z)` as the quaternion `x + y i + z j`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
def toQuaternion (p : UpperHalfSpace) : Quaternion ℝ := ⟨p.1 0, p.1 1, p.1 2, 0⟩

end UpperHalfSpace

/-- The Möbius transformation `q ↦ (a q + b)(c q + d)⁻¹` of `g = (a b; c d) ∈ SL(2, ℂ)` on
quaternions, `ℂ ⊆ ℍ` as `x + y i`. On `H³ ⊆ ℍ` (`UpperHalfSpace.toQuaternion`) it is the isometric
action of `SL(2, ℂ)`. Off `H³`, where `c q + d` may vanish, Lean's `0⁻¹ = 0` applies.
Convention: the source's slash is read as `(a q + b)(c q + d)⁻¹`, inverse on the right. A point `(x, y, z)` of `H³` enters as `UpperHalfSpace.toQuaternion`, `x + y i + z j`; the map is extended to every quaternion, with default `0` where `c q + d = 0`, which happens only outside `H³`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
def Matrix.SpecialLinearGroup.moebiusQuaternion (g : SL(2, ℂ)) (q : Quaternion ℝ) :
    Quaternion ℝ :=
  ((g 0 0 : Quaternion ℝ) * q + (g 0 1 : Quaternion ℝ)) *
    ((g 1 0 : Quaternion ℝ) * q + (g 1 1 : Quaternion ℝ))⁻¹

namespace UpperHalfSpace

/-- The real part `x` of the quaternion `x + y i + z j` of `p = (x, y, z)`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
@[simp] theorem toQuaternion_re (p : UpperHalfSpace) : p.toQuaternion.re = p.1 0 := rfl

/-- The `i` component `y` of the quaternion `x + y i + z j` of `p = (x, y, z)`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
@[simp] theorem toQuaternion_imI (p : UpperHalfSpace) : p.toQuaternion.imI = p.1 1 := rfl

/-- The `j` component (height) `z` of the quaternion `x + y i + z j` of `p = (x, y, z)`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
@[simp] theorem toQuaternion_imJ (p : UpperHalfSpace) : p.toQuaternion.imJ = p.1 2 := rfl

/-- The quaternion of a point of `H³` has no `k` component.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
@[simp] theorem toQuaternion_imK (p : UpperHalfSpace) : p.toQuaternion.imK = 0 := rfl

/-- The denominator `c p + d` of the Möbius transformation of a point of `H³` is not zero. -/
theorem coe_mul_toQuaternion_add_coe_ne_zero (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ) ≠ 0 := by
  have ht := p.height_pos
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  intro h
  have h1 := congrArg (·.re) h; have h2 := congrArg (·.imI) h
  have h3 := congrArg (·.imJ) h; have h4 := congrArg (·.imK) h
  simp only [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_zero,
    Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at h1 h2 h3 h4
  have hc1 : (g 1 0).re = 0 := by nlinarith
  have hc2 : (g 1 0).im = 0 := by nlinarith
  have hc : g 1 0 = 0 := Complex.ext hc1 hc2
  have hd : g 1 1 = 0 := Complex.ext (by rw [hc1, hc2] at h1; rw [Complex.zero_re]; linarith)
    (by rw [hc1, hc2] at h2; rw [Complex.zero_im]; linarith)
  rw [hc, hd, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

/-- The Möbius transformation of a point of `H³` has positive height. -/
theorem imJ_moebiusQuaternion_pos (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    0 < (g.moebiusQuaternion p.toQuaternion).imJ := by
  have ht := p.height_pos
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hden := coe_mul_toQuaternion_add_coe_ne_zero g p
  have hn : 0 < Quaternion.normSq
      ((g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ)) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.2 hden))
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.one_re] at hre
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
  simp only [Quaternion.imJ_smul, smul_eq_mul, toQuaternion_re,
    toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  refine mul_pos (inv_pos.2 hn) ?_
  have : ((g 0 0).re * (g 1 1).re - (g 0 0).im * (g 1 1).im -
    ((g 0 1).re * (g 1 0).re - (g 0 1).im * (g 1 0).im)) * (↑p : EuclideanSpace ℝ (Fin 3)) 2
    = (↑p : EuclideanSpace ℝ (Fin 3)) 2 := by rw [hre, one_mul]
  nlinarith [this]

/-- The Möbius transformation of `g ∈ SL(2, ℂ)` as a map of `H³`, `g • p = (a p + b)(c p + d)⁻¹`:
for `p = w + t j` the denominator `c p + d` does not vanish (`t > 0` and `c p + d = 0` force
`c = d = 0`, against `ad - bc = 1`), and the image has no `k` component and height
`t / ‖c p + d‖² > 0`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
See more: murakami-intro-volume-conjecture, §5.2.3, p. 34-35, prose.
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
instance instSMulSpecialLinearGroup : SMul SL(2, ℂ) UpperHalfSpace :=
  ⟨fun g p => ⟨!₂[(g.moebiusQuaternion p.toQuaternion).re,
    (g.moebiusQuaternion p.toQuaternion).imI, (g.moebiusQuaternion p.toQuaternion).imJ],
    imJ_moebiusQuaternion_pos g p⟩⟩

/-- The isometric action of `SL(2, ℂ)` on `H³` by Möbius transformations (through `PSL(2, ℂ)`):
`1` acts trivially and, since `g • p` has no `k` component, composing Möbius transformations
multiplies their matrices, `(a (X Y⁻¹) + b)(c (X Y⁻¹) + d)⁻¹ = (a X + b Y)(c X + d Y)⁻¹`.
See more: gukov-a-polynomial, §2.2, Eq. (2.9).
See more: murakami-intro-volume-conjecture, §5.2.3, p. 34-35, prose.
Catalogue: qt-con-m-bius-sl-2-c-action-on-hyperbolic-3-space-via-quaternions. -/
instance instMulActionSpecialLinearGroup : MulAction SL(2, ℂ) UpperHalfSpace :=
  have hinj : ∀ p q : UpperHalfSpace, p.toQuaternion = q.toQuaternion → p = q := fun p q h => by
    have h0 := congrArg (·.re) h; have h1 := congrArg (·.imI) h; have h2 := congrArg (·.imJ) h
    simp only [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ] at h0 h1 h2
    ext i; fin_cases i <;> assumption
  have hsmul : ∀ (g : SL(2, ℂ)) (p : UpperHalfSpace),
      (g • p).toQuaternion = g.moebiusQuaternion p.toQuaternion := fun g p => by
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have him := congrArg Complex.im hdet
    simp only [Complex.sub_im, Complex.mul_im, Complex.one_im] at him
    refine QuaternionAlgebra.ext rfl rfl rfl ?_
    change 0 = (g.moebiusQuaternion p.toQuaternion).imK
    rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
    simp only [Quaternion.imK_smul, smul_eq_mul, toQuaternion_re,
      toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    refine (mul_eq_zero_of_right _ ?_).symm
    linear_combination (↑p : EuclideanSpace ℝ (Fin 3)) 2 * him
  have comp : ∀ a b c d X Y : Quaternion ℝ, Y ≠ 0 →
      (a * (X * Y⁻¹) + b) * (c * (X * Y⁻¹) + d)⁻¹ = (a * X + b * Y) * (c * X + d * Y)⁻¹ :=
    fun a b c d X Y hY => by
      have e : ∀ a b : Quaternion ℝ, a * (X * Y⁻¹) + b = (a * X + b * Y) * Y⁻¹ := fun a b => by
        rw [add_mul, mul_assoc, mul_assoc b, mul_inv_cancel₀ hY, mul_one]
      rw [e, e, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc Y⁻¹, inv_mul_cancel₀ hY, one_mul]
  { one_smul := fun p => hinj _ _ <| by
      rw [hsmul]
      simp only [Matrix.SpecialLinearGroup.moebiusQuaternion, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero,
        Quaternion.coeComplex_one, Quaternion.coeComplex_zero, one_mul, zero_mul, add_zero,
        zero_add, inv_one, mul_one]
    mul_smul := fun g h p => hinj _ _ <| by
      have hY := coe_mul_toQuaternion_add_coe_ne_zero h p
      rw [hsmul, hsmul, hsmul]
      simp only [Matrix.SpecialLinearGroup.moebiusQuaternion]
      rw [comp _ _ _ _ _ _ hY]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Quaternion.coeComplex_add, Quaternion.coeComplex_mul]
      congr 1
      · noncomm_ring
      · congr 1; noncomm_ring }

/-- The Hermitian matrix `(1/z) (|w|² + z², w; w̄, 1)` of `p = (w, z)`, `w = x + y i`: the point of
the hyperboloid `det = 1` of positive Hermitian matrices that is `p`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def hermitianMatrix (p : UpperHalfSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 2 : ℝ) : ℂ), ⟨p.1 0 / p.1 2, p.1 1 / p.1 2⟩;
    ⟨p.1 0 / p.1 2, -(p.1 1 / p.1 2)⟩, ((1 / p.1 2 : ℝ) : ℂ)]

/-- The null Hermitian matrix of a point at infinity: `(|v|², v; v̄, 1)` for `v ∈ ℂ`, and
`(1, 0; 0, 0)` for `∞`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def idealPointMatrix : OnePoint ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | ∞ => !![1, 0; 0, 0]
  | (v : ℂ) => !![(normSq v : ℂ), v; starRingEnd ℂ v, 1]

/-- The ideal simplex with vertices `v 0, …, v 3 ∈ ℂ ∪ {∞}`: the hyperbolic convex hull of the
`v i`, i.e. the points of `H³` whose Hermitian matrix is a nonnegative combination of the null
matrices of the `v i`. Geodesics are the slices of the hyperboloid by planes through `0`, so this is
the region bounded by the four geodesic faces.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def idealSimplex (v : Fin 4 → OnePoint ℂ) : Set UpperHalfSpace :=
  {p | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ hermitianMatrix p = ∑ i, c i • idealPointMatrix (v i)}

/-- An ideal hyperbolic tetrahedron: four points of `∂H³ = ℂ ∪ {∞}` not on a common circle (the
null matrices are linearly independent), spanning the nondegenerate simplex `toSet`.
See more: murakami-intro-volume-conjecture p.21
Convention: the four vertices carry labels `0, …, 3`; a relabelling spans the same `toSet`.
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
structure IdealTetrahedron where
  /-- The four ideal vertices. -/
  vertex : Fin 4 → OnePoint ℂ
  linearIndependent : LinearIndependent ℝ fun i => idealPointMatrix (vertex i)

/-- The tetrahedron as a subset of `H³`.
See more: murakami-intro-volume-conjecture p.21
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def IdealTetrahedron.toSet (T : IdealTetrahedron) : Set UpperHalfSpace := idealSimplex T.vertex

/-- The fourth vertex `(sin β / sin γ) e^{iα}` of `Δ(α, β, γ)`: the triangle `0, 1, z` has angles
`α` at `0`, `β` at `1`, `γ` at `z` (law of sines).
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def angleVertex (α β γ : ℝ) : ℂ :=
  ⟨Real.sin β / Real.sin γ * Real.cos α, Real.sin β / Real.sin γ * Real.sin α⟩

/-- `Δ(α, β, γ)`: the ideal tetrahedron with vertices `∞, 0, 1, angleVertex α β γ`, seen from `∞`
as the triangle with angles `α, β, γ` (meant for `α, β, γ > 0`, `α + β + γ = π`).
See more: murakami-intro-volume-conjecture p.21
Convention: the representative with vertices `∞, 0, 1, w`; it is given for all reals, and outside
positive angles with sum `π` it is the hull of those four points by the same formula, possibly flat,
with `w = 0` where `sin γ = 0` (division by zero).
See more: murakami-intro-volume-conjecture, §3.2.3, unnumbered.
See more: costantino-6j-hyperbolic-volume, p. 8, prose (Theorem 3.6).
See more: thurston-gt3m-notes, §7.2, unnumbered.
Catalogue: qt-def-ideal-hyperbolic-tetrahedron-2. -/
def idealTetrahedronOfAngles (α β γ : ℝ) : Set UpperHalfSpace :=
  idealSimplex ![∞, (0 : ℂ), (1 : ℂ), (angleVertex α β γ : ℂ)]

/-- `p` and `q` lie in one orbit of `Γ ≤ SL(2, ℂ)` acting by Möbius transformations.
See more: murakami-intro-volume-conjecture, p. 16, prose.
See more: kashaev-hyperbolic-volume-conjecture, §1, unnumbered (prose).
Catalogue: qt-def-orbit-relation-free-discontinuous-action-and-covolume. -/
def OrbitRel (Γ : Subgroup SL(2, ℂ)) (p q : UpperHalfSpace) : Prop :=
  ∃ g ∈ Γ, g.moebiusQuaternion p.toQuaternion = q.toQuaternion

/-- `Γ` acts properly discontinuously (finitely many `g` move a compact `K` to meet `K`) and freely
modulo `±1`, so that `H³/Γ` is a complete hyperbolic manifold.
See more: murakami-intro-volume-conjecture, p. 16, prose.
See more: kashaev-hyperbolic-volume-conjecture, §1, unnumbered (prose).
Catalogue: qt-def-orbit-relation-free-discontinuous-action-and-covolume. -/
def IsFreeDiscontinuous (Γ : Subgroup SL(2, ℂ)) : Prop :=
  (∀ K : Set UpperHalfSpace, IsCompact K →
    {g ∈ Γ | ∃ p ∈ K, ∃ q ∈ K, g.moebiusQuaternion p.toQuaternion = q.toQuaternion}.Finite) ∧
  ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g.moebiusQuaternion p.toQuaternion = p.toQuaternion →
    g = 1 ∨ g = -1

/-- The volume of `H³/Γ`: the least hyperbolic measure of a measurable set meeting every orbit
exactly once.
See more: murakami-intro-volume-conjecture, p. 16, prose.
See more: kashaev-hyperbolic-volume-conjecture, §1, unnumbered (prose).
Catalogue: qt-def-orbit-relation-free-discontinuous-action-and-covolume. -/
def covolume (Γ : Subgroup SL(2, ℂ)) : ℝ≥0∞ :=
  ⨅ (F : Set UpperHalfSpace) (_ : MeasurableSet F ∧ ∀ p, ∃! q, q ∈ F ∧ OrbitRel Γ p q),
    hyperbolicMeasure F

end UpperHalfSpace
