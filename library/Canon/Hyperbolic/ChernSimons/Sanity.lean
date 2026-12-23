/-
Tests of the Chern–Simons invariant of hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume.Sanity
import Canon.Lemmas.Checks.ChernSimonsMetric.ClosedMetric
import Canon.Lemmas.FurtherTheory.ChernSimons.WhiteheadValue
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeExistence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ImaginaryPart
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightData
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightTiling
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.GaugeVolumeForm
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Manifold.GravitationalChernSimons.Sanity
import Canon.Manifold.Orientation.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests of the Chern–Simons invariant

* `Hyperbolic.isChernSimonsInvariant_iff_of_closed`: **the invariant is that of the hyperbolic
  metric**.  On a closed manifold the values are `2π²` times the integral of the form of Chern and
  Simons of the Levi-Civita connection, modulo `π²`, which fixes sign and factor;
  `Hyperbolic.isChernSimonsInvariant_iff_of_pointsIntoCusps` says so for every manifold of finite
  volume, in frames that point into the cusps, and `Hyperbolic.exists_pointsIntoCusps` gives such
  frames.
* `Hyperbolic.isChernSimonsInvariant_iff_of_isGravitationalChernSimons`: the same in terms of the
  Chern–Simons integral of the metric in a framing.
* `Hyperbolic.exists_isChernSimonsInvariant`: every oriented manifold with a positive structure of
  finite volume has the invariant.
* `Hyperbolic.chernSimonsDensity_upperTriangular`: the density vanishes where the gauge is upper
  triangular, and `Hyperbolic.chernSimonsDensity_const_mul` says it does not see a constant
  matrix on the left.
* `Hyperbolic.ChernSimonsSanity.im_traceCube_eq_volumeForm_sub_exact`: the imaginary part of
  `-1/6 tr ((g⁻¹ dg)³)` is the hyperbolic volume form up to an exact form, which fixes the factor
  `-1/6` against the volume.
* `Hyperbolic.ChernSimonsSanity.chernSimonsDensity_unipotents`: the density of an explicit map
  with derivatives `H`, `E`, `F` is `-1`.
* `Hyperbolic.ChernSimonsSanity.chernSimonsClass_unipotents`: values of the class, which fix the
  sign and the period `π²`.
* `Hyperbolic.ChernSimonsSanity.euclideanStructure_isPositive`: hyperbolic space is positive for
  the orientation of its coordinates and not for the opposite one.
* `Hyperbolic.ChernSimonsSanity.isGauge_one`, `Hyperbolic.ChernSimonsSanity.not_isGauge_rotation`:
  a gauge of hyperbolic space, and a map that is none for want of cusp triangularity.
* `Hyperbolic.IsChernSimonsInvariant.add_pi_sq`, `Hyperbolic.IsChernSimonsInvariant.exists_sub_eq`:
  the invariant is a class modulo `π²`.
* `Hyperbolic.IsChernSimonsInvariant.exists_eq_neg_re_integral_traceCube`: the invariant is read
  from `-1/6 tr ((g⁻¹ dg)³)` with the cube antisymmetrised over all six orders.
* `Hyperbolic.IsChernSimonsInvariant.normalisation`: those values read on the invariant.
* `Hyperbolic.IsChernSimonsInvariant.im_integral_eq_volume`: for a gauge of a positive structure
  with cusps in standard coordinates the imaginary part of the integral is the hyperbolic volume.
* `Hyperbolic.IsChernSimonsInvariant.exists_integral_eq_complexVolume`: the integral is
  `i (Vol + i CS)` modulo `π²`, with the hyperbolic volume as `Vol`.
* `Hyperbolic.ChernSimonsSanity.exists_gauge_picardModel`,
  `Hyperbolic.ChernSimonsSanity.im_integral_picardModel`: a six-cusped manifold of finite volume
  has a gauge and a fundamental domain, and the imaginary part of every such integral is its
  volume `40 Λ(π/4)`, between `18.31` and `18.33`.
* `Hyperbolic.IsChernSimonsInvariant.neg`: reversing the orientation changes its sign.
* `Hyperbolic.ChernSimonsSanity.chernSimonsClass_independent`: for a group with cusp coordinates
  all gauges and all fundamental domains give one class modulo `π²`.
* `Hyperbolic.ChernSimonsSanity.exists_isChernSimonsInvariant_whitehead`: the orbit space of the
  group of the Whitehead link, of volume `8 Λ(π/4)`, has the invariant `π²/4` modulo `π²`, by
  Mostow rigidity for this group and the extended Rogers dilogarithms of four ideal tetrahedra.
* `Hyperbolic.ChernSimonsSanity.isChernSimonsInvariant_whitehead`: so has every oriented manifold
  with a positive structure with this group; with the other orientation it has `-π²/4`, which is
  another class.
* `Hyperbolic.ChernSimonsSanity.not_isChernSimonsInvariant_of_compact_of_simplyConnected`,
  `Hyperbolic.ChernSimonsSanity.not_isChernSimonsInvariant_of_simplyConnected`: the 3-sphere and
  Euclidean 3-space have none.
-/

noncomputable section

namespace Hyperbolic

open scoped Manifold ContDiff MatrixGroups Real Topology
open MeasureTheory ComplexConjugate
open scoped Matrix

open CoordinateModels
open UpperHalfSpace (volume_image_isometryEquiv measurePreserving_isometryEquiv
  measurableSet_image_isometryEquiv)

/-! ### The density -/

/-- The density read off the values and the derivative of any function that agrees with the
entries of `g` near the point. -/
theorem chernSimonsDensity_eq_of_hasFDerivAt {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}
    {Φ : ℂ × ℝ → Fin 2 → Fin 2 → ℂ} {D : ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ}
    (h : gaugeEntries g =ᶠ[𝓝 x] Φ) (hD : HasFDerivAt Φ D x) :
    chernSimonsDensity g x =
      -(1 / 2) * ((Matrix.of (Φ x))⁻¹ * Matrix.of (D (1, 0)) *
        ((Matrix.of (Φ x))⁻¹ * Matrix.of (D (Complex.I, 0)) *
            ((Matrix.of (Φ x))⁻¹ * Matrix.of (D (0, 1))) -
          (Matrix.of (Φ x))⁻¹ * Matrix.of (D (0, 1)) *
            ((Matrix.of (Φ x))⁻¹ * Matrix.of (D (Complex.I, 0))))).trace := by
  rw [chernSimonsDensity, h.fderiv_eq, hD.fderiv, h.self_of_nhds]

theorem gaugeEntries_apply (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ} (hx : 0 < x.2)
    (i j : Fin 2) :
    gaugeEntries g x i j = g (UpperHalfSpace.mk x.1 x.2 hx) i j := by
  simp [gaugeEntries, hx]

theorem eventually_pos {x : ℂ × ℝ} (hx : 0 < x.2) : ∀ᶠ y in 𝓝 x, 0 < y.2 :=
  continuous_snd.continuousAt.eventually_mem (Ioi_mem_nhds hx)

theorem det_gaugeEntries (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ} (hx : 0 < x.2) :
    (Matrix.of (gaugeEntries g x)).det = 1 := by
  have : Matrix.of (gaugeEntries g x) = (g (UpperHalfSpace.mk x.1 x.2 hx) :
      Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    exact gaugeEntries_apply g hx i j
  rw [this]
  exact Matrix.SpecialLinearGroup.det_coe _

/-- The density does not see a constant matrix on the left. -/
theorem chernSimonsDensity_const_mul (h : SL(2, ℂ)) {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}
    (hx : 0 < x.2) (hg : DifferentiableAt ℝ (gaugeEntries g) x) :
    chernSimonsDensity (fun p => h * g p) x = chernSimonsDensity g x := by
  let L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun m => Matrix.of.symm ((h : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of m)
      map_add' := fun a b => by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      map_smul' := fun c a => by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring }
  have hev : gaugeEntries (fun p => h * g p) =ᶠ[𝓝 x] fun y => L (gaugeEntries g y) := by
    filter_upwards [eventually_pos hx] with y hy
    funext i j
    simp [gaugeEntries, hy, L, Matrix.mul_apply]
  have hL : ∀ m, Matrix.of (L m) = (h : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of m := fun m => rfl
  have key : ∀ v, (Matrix.of (L (gaugeEntries g x)))⁻¹ *
      Matrix.of ((L.comp (fderiv ℝ (gaugeEntries g) x)) v) =
        (Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v) := by
    intro v
    rw [ContinuousLinearMap.comp_apply, hL, hL, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left]
    rw [Matrix.SpecialLinearGroup.det_coe]
    exact isUnit_one
  rw [chernSimonsDensity_eq_of_hasFDerivAt hev (L.hasFDerivAt.comp x hg.hasFDerivAt)]
  simp only [key]
  rfl

/-- Where a map takes upper triangular values the density vanishes: at the cusps a gauge
contributes nothing. -/
theorem chernSimonsDensity_upperTriangular {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}
    (hx : 0 < x.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) x)
    (h : ∀ᶠ y in 𝓝 x, gaugeEntries g y 1 0 = 0) : chernSimonsDensity g x = 0 := by
  have hd : ∀ v, fderiv ℝ (gaugeEntries g) x v 1 0 = 0 := by
    intro v
    let pr : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 1)
    have h1 : HasFDerivAt (fun y => pr (gaugeEntries g y))
        (pr.comp (fderiv ℝ (gaugeEntries g) x)) x :=
      pr.hasFDerivAt.comp x hg.hasFDerivAt
    have h2 : (fun y => pr (gaugeEntries g y)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := h
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : ℂ) x)
    exact DFunLike.congr_fun h3 v
  have h0 := h.self_of_nhds
  have hdet := det_gaugeEntries g hx
  rw [chernSimonsDensity]
  simp only [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h0, hd]
  ring

namespace ChernSimonsSanity

/-- The matrix of `g⁻¹ dg` on a tangent vector. -/
def maurerCartan (g : UpperHalfSpace → SL(2, ℂ)) (x v : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v)

/-- The trace of the cube of a matrix of 1-forms with values `A`, `B`, `C` on three vectors, on
these vectors: the product antisymmetrised over the six orders. -/
def traceCube (A B C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A * B * C).trace + (B * C * A).trace + (C * A * B).trace -
    (A * C * B).trace - (B * A * C).trace - (C * B * A).trace

/-- The density is the coefficient of `dx dy dt` in `-1/6 tr ((g⁻¹ dg)³)`: the factor `1/2` is
`1/6` times the three cyclic orders of each product. -/
theorem chernSimonsDensity_eq_traceCube (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity g x = -(1 / 6) * traceCube (maurerCartan g x (1, 0))
      (maurerCartan g x (Complex.I, 0)) (maurerCartan g x (0, 1)) := by
  simp only [chernSimonsDensity, traceCube, maurerCartan, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Smooth maps to `SL(2, ℂ)` over the identity of hyperbolic space exist. -/
theorem exists_contDiffOn_and_moebius_eq :
    ∃ g : UpperHalfSpace → SL(2, ℂ), ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
      ∀ p, moebius (g p) (UpperHalfSpace.mk 0 1 one_pos) = p := by
  refine ⟨toPointMatrix, fun x hx => ?_, fun p => moebius_toPointMatrix p⟩
  have hs : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => ((Real.sqrt y.2 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_snd.sqrt hx.ne')
  have hne : ((Real.sqrt x.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  refine ((contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_).congr_of_eventuallyEq
    (f := fun y i j => !![((Real.sqrt y.2 : ℝ) : ℂ), y.1 * ((Real.sqrt y.2 : ℝ) : ℂ)⁻¹;
      0, ((Real.sqrt y.2 : ℝ) : ℂ)⁻¹] i j) ?_).contDiffWithinAt
  · fin_cases i <;> fin_cases j
    · exact hs
    · exact contDiffAt_fst.mul (hs.inv hne)
    · exact contDiffAt_const
    · exact hs.inv hne
  · filter_upwards [eventually_pos hx] with y hy
    funext i j
    rw [gaugeEntries_apply _ hy]
    fin_cases i <;> fin_cases j <;> simp [toPointMatrix, div_eq_mul_inv]

/-- The factor `-1/6` against the volume: if `g` lies over the identity, `g p • (0, 1) = p`, and
`θ = g⁻¹ dg`, then the imaginary part of the coefficient of `dx dy dt` in `-1/6 tr (θ³)` is
`1 / t³` minus half that of the exterior derivative of `(u, v) ↦ Im tr (θ u (θ v)ᴴ)`.  This is the
imaginary part of `i (Vol + i CS) = -1/6 ∫ tr (θ³)` before integrating: the exact term is made
from `θ`, so it descends to the manifold together with `θ`. -/
theorem im_traceCube_eq_volumeForm_sub_exact {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    (hover : ∀ p, moebius (g p) (UpperHalfSpace.mk 0 1 one_pos) = p) {x : ℂ × ℝ} (hx : 0 < x.2) :
    (-(1 / 6) * traceCube (maurerCartan g x (1, 0)) (maurerCartan g x (Complex.I, 0))
        (maurerCartan g x (0, 1))).im = 1 / x.2 ^ 3 - 1 / 2 *
      (fderiv ℝ (fun y => (maurerCartan g y (Complex.I, 0) *
            (maurerCartan g y (0, 1))ᴴ).trace.im) x (1, 0) +
        fderiv ℝ (fun y => (maurerCartan g y (0, 1) *
            (maurerCartan g y (1, 0))ᴴ).trace.im) x (Complex.I, 0) +
        fderiv ℝ (fun y => (maurerCartan g y (1, 0) *
            (maurerCartan g y (Complex.I, 0))ᴴ).trace.im) x (0, 1)) := by
  rw [← chernSimonsDensity_eq_traceCube]
  exact chernSimonsDensity_im_eq_volumeForm_sub_exact hg hover hx

/-- The map `(x + iy, t) ↦ [[1, x], [0, 1]] · [[1, 0], [y, 1]]` corrected by a diagonal factor
`diag (t, 1/t)`, with derivatives `E`, `F` and `H` at the point `(0, 1)`. -/
def unipotents (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![(p.t : ℂ), p.z.re * (p.t : ℂ)⁻¹; p.z.im * (p.t : ℂ),
      (1 + p.z.re * p.z.im) * (p.t : ℂ)⁻¹],
    by
      have : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
      rw [Matrix.det_fin_two_of]
      field_simp
      ring⟩

/-- Value: at a point where `A_x = E`, `A_y = F`, `A_t = H` the density is
`-1/2 tr (E [F, H]) = -1`. -/
theorem chernSimonsDensity_unipotents : chernSimonsDensity unipotents (0, 1) = -1 := by
  let Φ : ℂ × ℝ → Fin 2 → Fin 2 → ℂ := fun y =>
    ![![(y.2 : ℂ), y.1.re * (y.2 : ℂ)⁻¹],
      ![y.1.im * (y.2 : ℂ), (1 + y.1.re * y.1.im) * (y.2 : ℂ)⁻¹]]
  let re' : ℂ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
  let im' : ℂ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
  let t' : ℂ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)
  let D : ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.pi ![t', re'],
      ContinuousLinearMap.pi ![im', -t']]
  have hev : gaugeEntries unipotents =ᶠ[𝓝 ((0, 1) : ℂ × ℝ)] Φ := by
    filter_upwards [eventually_pos (x := ((0, 1) : ℂ × ℝ)) one_pos] with y hy
    funext i j
    rw [gaugeEntries_apply _ hy]
    fin_cases i <;> fin_cases j <;> rfl
  have hr := re'.hasFDerivAt (x := ((0, 1) : ℂ × ℝ))
  have hi := im'.hasFDerivAt (x := ((0, 1) : ℂ × ℝ))
  have ht := t'.hasFDerivAt (x := ((0, 1) : ℂ × ℝ))
  have hinv : HasFDerivAt (fun y => (t' y)⁻¹) (-t') ((0, 1) : ℂ × ℝ) := by
    have h1 : t' ((0, 1) : ℂ × ℝ) = 1 := by simp [t']
    have h2 : HasDerivAt (fun w : ℂ => w⁻¹) (-1) (t' ((0, 1) : ℂ × ℝ)) := by
      rw [h1]
      simpa using hasDerivAt_inv (one_ne_zero (α := ℂ))
    exact (h2.comp_hasFDerivAt ((0, 1) : ℂ × ℝ) ht).congr_fderiv (by ext v <;> simp)
  have hD : HasFDerivAt Φ D (0, 1) := by
    refine hasFDerivAt_pi'.2 fun i => hasFDerivAt_pi'.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact ht
    · exact (hr.mul hinv).congr_fderiv (by ext v <;> simp [re', im', t', D])
    · exact (hi.mul ht).congr_fderiv (by ext v <;> simp [re', im', t', D])
    · exact (((hr.mul hi).const_add (1 : ℂ)).mul hinv).congr_fderiv
        (by ext v <;> simp [re', im', t', D])
  rw [chernSimonsDensity_eq_of_hasFDerivAt hev hD]
  have e0 : Matrix.of (Φ (0, 1)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ]
  have ex : Matrix.of (D (1, 0)) = !![(0 : ℂ), 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, re', im', t']
  have ey : Matrix.of (D (Complex.I, 0)) = !![(0 : ℂ), 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, re', im', t']
  have et : Matrix.of (D (0, 1)) = !![(1 : ℂ), 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, re', im', t']
  rw [e0, ex, ey, et]
  simp [Matrix.trace_fin_two]
  norm_num

/-- The density of `unipotents` is `-1 / t`. -/
theorem chernSimonsDensity_unipotents_eq {x : ℂ × ℝ} (hx : 0 < x.2) :
    chernSimonsDensity unipotents x = -(x.2 : ℂ)⁻¹ := by
  let re' : ℂ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
  let im' : ℂ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
  let t' : ℂ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)
  let Φ : ℂ × ℝ → Fin 2 → Fin 2 → ℂ := fun y =>
    ![![t' y, re' y * (t' y)⁻¹], ![im' y * t' y, (1 + re' y * im' y) * (t' y)⁻¹]]
  have htne : t' x ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hev : gaugeEntries unipotents =ᶠ[𝓝 x] Φ := by
    filter_upwards [eventually_pos hx] with y hy
    funext i j
    rw [gaugeEntries_apply _ hy]
    fin_cases i <;> fin_cases j <;> rfl
  have hr := re'.hasFDerivAt (x := x)
  have hi := im'.hasFDerivAt (x := x)
  have ht := t'.hasFDerivAt (x := x)
  have hinv : HasFDerivAt (fun y => (t' y)⁻¹) (-((t' x ^ 2)⁻¹) • t') x :=
    (hasDerivAt_inv htne).comp_hasFDerivAt x ht
  let D : ℂ × ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ := ContinuousLinearMap.pi
    ![ContinuousLinearMap.pi ![t', re' x • (-((t' x ^ 2)⁻¹) • t') + (t' x)⁻¹ • re'],
      ContinuousLinearMap.pi ![im' x • t' + t' x • im',
        (1 + re' x * im' x) • (-((t' x ^ 2)⁻¹) • t') + (t' x)⁻¹ • (re' x • im' + im' x • re')]]
  have hD : HasFDerivAt Φ D x := by
    refine hasFDerivAt_pi'.2 fun i => hasFDerivAt_pi'.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact ht
    · exact hr.mul hinv
    · exact hi.mul ht
    · exact ((hr.mul hi).const_add (1 : ℂ)).mul hinv
  rw [chernSimonsDensity_eq_of_hasFDerivAt hev hD]
  have hdet : (Matrix.of (Φ x)).det = 1 := by
    simp [Matrix.det_fin_two, Φ]
    field_simp
    ring
  simp only [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Φ, D,
    ContinuousLinearMap.pi_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]
  have hre : re' (1, 0) = 1 ∧ re' (Complex.I, 0) = 0 ∧ re' (0, 1) = 0 := by simp [re']
  have him : im' (1, 0) = 0 ∧ im' (Complex.I, 0) = 1 ∧ im' (0, 1) = 0 := by simp [im']
  have htt : t' (1, 0) = 0 ∧ t' (Complex.I, 0) = 0 ∧ t' (0, 1) = 1 := by simp [t']
  simp only [hre.1, hre.2.1, hre.2.2, him.1, him.2.1, him.2.2, htt.1, htt.2.1, htt.2.2]
  have : t' x = (x.2 : ℂ) := rfl
  rw [this] at htne ⊢
  field_simp
  ring

/-- The box of the points with `0 < x, y ≤ 1` and `1 < t ≤ T`. -/
def box (T : ℝ) : Set UpperHalfSpace :=
  {p | p.z.re ∈ Set.Ioc 0 1 ∧ p.z.im ∈ Set.Ioc 0 1 ∧ p.t ∈ Set.Ioc 1 T}

/-- The integral of the form of `unipotents` over a box is `-log T`. -/
theorem chernSimonsIntegral_unipotents {T : ℝ} (hT : 1 ≤ T) :
    chernSimonsIntegral unipotents (box T) = -(Real.log T : ℂ) := by
  have him : (fun p : UpperHalfSpace => (p.z, p.t)) '' box T =
      (Complex.measurableEquivRealProd ⁻¹' (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)) ×ˢ Set.Ioc 1 T := by
    ext x
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨UpperHalfSpace.mk x.1 x.2 (one_pos.trans h3.1), ⟨h1, h2, h3⟩, rfl⟩
  have hm1 : MeasurableSet
      (Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [chernSimonsIntegral, him, setIntegral_congr_fun (hm1.prod measurableSet_Ioc)
    (g := fun x : ℂ × ℝ => (1 : ℂ) * -((x.2⁻¹ : ℝ) : ℂ))
    fun x hx => by
      dsimp only
      rw [chernSimonsDensity_unipotents_eq (one_pos.trans hx.2.1), one_mul, Complex.ofReal_inv],
    Measure.volume_eq_prod, setIntegral_prod_mul (fun _ : ℂ => (1 : ℂ))
      (fun t : ℝ => -((t⁻¹ : ℝ) : ℂ))]
  have hvol : (volume : Measure ℂ).real
      (Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) = 1 := by
    rw [measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp
  rw [setIntegral_const, hvol, one_smul, one_mul, integral_neg, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le hT, integral_inv_of_pos one_pos (one_pos.trans_le hT),
    div_one]

/-- Values: the class of the box of height `e` is `1`, which is not `-1`, and the class of the box
of height `exp π²` is zero. -/
theorem chernSimonsClass_unipotents :
    chernSimonsClass unipotents (box (Real.exp 1)) = ((1 : ℝ) : AddCircle (π ^ 2)) ∧
      chernSimonsClass unipotents (box (Real.exp 1)) ≠ ((-1 : ℝ) : AddCircle (π ^ 2)) ∧
      chernSimonsClass unipotents (box (Real.exp (π ^ 2))) = 0 := by
  have h1 : chernSimonsClass unipotents (box (Real.exp 1)) = ((1 : ℝ) : AddCircle (π ^ 2)) := by
    rw [chernSimonsClass, chernSimonsIntegral_unipotents (Real.one_le_exp zero_le_one),
      Real.log_exp]
    simp
  refine ⟨h1, fun h => ?_, ?_⟩
  · rw [h1] at h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h)
    rw [zsmul_eq_mul] at hn
    have hpi : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
    rcases le_or_gt n 0 with hle | hlt
    · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.2 hle
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hlt
      nlinarith
  · rw [chernSimonsClass, chernSimonsIntegral_unipotents (Real.one_le_exp (sq_nonneg π)),
      Real.log_exp, Complex.neg_re, Complex.ofReal_re, neg_neg, AddCircle.coe_period]

/-! ### Hyperbolic space as a positive structure -/

/-- Example and non-example: hyperbolic space is positive for the orientation of its coordinates
and not for the opposite one. -/
theorem euclideanStructure_isPositive :
    euclideanStructure.IsPositive (Manifold.Orientation.euclidean 3) ∧
      ¬ euclideanStructure.IsPositive (-Manifold.Orientation.euclidean 3) := by
  have hid : (fun x : (EuclideanSpace ℝ (Fin 3)) => euclideanStructure.proj
      (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))) = id :=
    funext euclideanStructure_proj_logChart
  constructor
  · rw [CompleteStructure.IsPositive, hid]
    exact fun x => Manifold.Orientation.preservesAt_id _ x
  · intro h
    rw [CompleteStructure.IsPositive, hid] at h
    exact (Manifold.Orientation.preservesAt_id (Manifold.Orientation.euclidean 3) 0).not_neg (h 0)

/-- Example: the constant map `1` is a gauge of hyperbolic space, with integral zero. -/
theorem isGauge_one :
    euclideanStructure.IsGauge (fun _ => 1) ∧
      ∀ F, chernSimonsIntegral (fun _ => 1) F = 0 := by
  refine ⟨⟨?_, ?_, ∅, isCompact_empty, ?_⟩, fun F => ?_⟩
  · refine ContDiffOn.congr (f := fun _ => fun i j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
      contDiffOn_const fun x hx => ?_
    funext i j
    rw [gaugeEntries_apply _ hx]
    rfl
  · intro γ hγ p
    obtain rfl : γ = 1 := Subgroup.mem_bot.1 hγ
    simp
  · intro p _
    refine ⟨dilationMatrix (p.t / 2) (half_pos p.t_pos), ?_, fun q _ => ?_⟩
    · exact ⟨(dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p, by
        show 1 < ((dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p).t
        have := dilationMatrix_smul_t (p.t / 2) (half_pos p.t_pos)
          ((dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p)
        rw [smul_inv_smul] at this
        nlinarith [p.t_pos], smul_inv_smul _ _⟩
    · rw [mul_one, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp [dilationMatrix_lower_left]
  · have hz : ∀ x : ℂ × ℝ, chernSimonsDensity (fun _ => 1) x = 0 := by
      intro x
      by_cases hx : 0 < x.2
      · have hev : gaugeEntries (fun _ => (1 : SL(2, ℂ))) =ᶠ[𝓝 x]
            fun _ i j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
          filter_upwards [eventually_pos hx] with y hy
          funext i j
          rw [gaugeEntries_apply _ hy]
          rfl
        simp [chernSimonsDensity_eq_of_hasFDerivAt hev (hasFDerivAt_const _ x)]
      · have h0 : Matrix.of (gaugeEntries (fun _ => (1 : SL(2, ℂ))) x) = 0 := by
          ext i j
          simp [gaugeEntries, hx]
        simp [chernSimonsDensity, h0, Matrix.inv_def]
    simp [chernSimonsIntegral, hz]

/-- The rotations `[[cos x, -sin x], [sin x, cos x]]`, `x` the first coordinate. -/
def rotation (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![(Real.cos p.z.re : ℂ), -(Real.sin p.z.re : ℂ); Real.sin p.z.re, Real.cos p.z.re], by
    rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add]
    rw [← sq, ← sq, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.cos_sq_add_sin_sq _⟩

/-- Non-example: a smooth map to the compact group is no gauge of hyperbolic space, as it is
triangular on no horoball. -/
theorem not_isGauge_rotation : ¬ euclideanStructure.IsGauge rotation := by
  rintro ⟨-, -, K, hK, h⟩
  obtain ⟨p, hp⟩ : ∃ p, p ∉ K := by
    by_contra hc
    push Not at hc
    exact noncompact_univ UpperHalfSpace (hK.of_isClosed_subset isClosed_univ fun p _ => hc p)
  obtain ⟨m, hm, hB⟩ := h p fun γ hγ => by
    obtain rfl : γ = 1 := Subgroup.mem_bot.1 hγ
    simpa using hp
  have hopen : IsOpen (horoball m) :=
    (Homeomorph.smul m).isOpenMap _ (isOpen_lt continuous_const
      (continuous_snd.comp continuous_subtype_val))
  have hline : Continuous fun s : ℝ => UpperHalfSpace.mk (p.z + s) p.t p.t_pos :=
    continuous_mk_coordinates (f := fun s : ℝ => (p.z + (s : ℂ), p.t)) (by fun_prop)
      fun _ => p.t_pos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hline) 0
    (show UpperHalfSpace.mk (p.z + ((0 : ℝ) : ℂ)) p.t p.t_pos ∈ horoball m by
      rwa [show UpperHalfSpace.mk (p.z + ((0 : ℝ) : ℂ)) p.t p.t_pos = p from
        UpperHalfSpace.ext (by simp) rfl])
  set u : ℂ := -(m : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set w : ℂ := (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  have heq : ∀ s : ℝ, |s| < ε →
      u * Real.cos (p.z.re + s) + w * Real.sin (p.z.re + s) = 0 := by
    intro s hs
    have := hB _ (hball (show s ∈ Metric.ball (0 : ℝ) ε by simpa using hs))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] at this
    simpa [u, w, rotation, Matrix.mul_apply, Fin.sum_univ_two] using this
  set s : ℝ := min (ε / 2) 1
  have hs : 0 < s := lt_min (half_pos hε) one_pos
  have h1 := heq 0 (by simpa using hε)
  have h2 := heq s (by rw [abs_of_pos hs]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
  rw [add_zero] at h1
  have hne : (Real.sin s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sin_pos_of_pos_of_lt_pi hs
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))).ne'
  rw [Real.cos_add, Real.sin_add] at h2
  push_cast at h1 h2 hne
  set c := Complex.cos p.z.re
  set sn := Complex.sin p.z.re
  have hcs : c ^ 2 + sn ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  have h3 : Complex.sin s * (w * c - u * sn) = 0 := by linear_combination h2 - Complex.cos s * h1
  have h4 : w * c - u * sn = 0 := (mul_eq_zero.1 h3).resolve_left hne
  have hu : u = 0 := by linear_combination c * h1 - sn * h4 - u * hcs
  have hw : w = 0 := by linear_combination sn * h1 + c * h4 - w * hcs
  have hdet := (m : SL(2, ℂ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [show (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 from hw,
    show (m : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 from neg_eq_zero.1 hu] at hdet
  simp at hdet

/-- The shears `[[1, 1], [0, 1]]` over `Re z > 0` and `1` elsewhere. -/
def stepShear (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![1, if 0 < p.z.re then 1 else 0; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Non-example: a triangular map that is not smooth is no gauge. -/
theorem not_isGauge_stepShear : ¬ euclideanStructure.IsGauge stepShear := by
  rintro ⟨hd, -⟩
  let pr : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0)
  have hc : Continuous fun s : ℝ => pr (gaugeEntries stepShear ((s : ℂ), 1)) :=
    pr.continuous.comp
      (hd.continuousOn.comp_continuous (by fun_prop) fun _ => (one_pos : (0 : ℝ) < 1))
  have hval : (fun s : ℝ => pr (gaugeEntries stepShear ((s : ℂ), 1))) =
      fun s => if 0 < s then 1 else 0 := by
    funext s
    by_cases hs : 0 < s <;> simp [pr, gaugeEntries, stepShear, hs]
  rw [hval] at hc
  have hnear := hc.continuousAt (x := (0 : ℝ))
  have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hnear.tendsto.comp h0)
  simp only [Function.comp_def, if_neg (lt_irrefl (0 : ℝ))] at h1
  have h2 : (fun n : ℕ => if (0 : ℝ) < 1 / (n + 1) then (1 : ℂ) else 0) = fun _ => 1 :=
    funext fun n => if_pos (by positivity)
  rw [h2] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- A constant map is a gauge of no structure with a nontrivial group: a gauge is equivariant. -/
theorem not_isGauge_const {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (A : SL(2, ℂ)) (hΓ : S.Γ ≠ ⊥) : ¬ S.IsGauge fun _ => A := by
  rintro ⟨-, hA, -⟩
  exact hΓ ((Subgroup.eq_bot_iff_forall _).2 fun γ hγ =>
    (right_eq_mul.1 (hA γ hγ (UpperHalfSpace.mk 0 1 one_pos))))

/-- Non-example: the constant map `1` is no gauge of the quotient by a translation. -/
theorem not_isGauge_one_translationQuotient :
    ¬ translationQuotient.IsGauge fun _ => 1 :=
  not_isGauge_const _ _ fun h => by
    have h1 : translation 1 = 1 := Subgroup.mem_bot.1 (h ▸ Subgroup.mem_zpowers (translation 1))
    have := congrArg UpperHalfSpace.z
      (DFunLike.congr_fun h1 (UpperHalfSpace.mk 0 1 one_pos))
    simp at this

/-- The matrices `[[2, x/2], [0, 1/2]]`, `x` the first coordinate: a dilation followed by the
translation by `x`. -/
def shearedDilation (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![2, (p.z.re : ℂ) / 2; 0, 1 / 2], by simp [Matrix.det_fin_two_of]⟩

/-- Example with a nontrivial group: this map is a gauge of the quotient by the translation
`z ↦ z + 1`, as the translation acts on its values from the left; on the right it would not, as
it does not commute with the dilation. -/
theorem isGauge_shearedDilation : translationQuotient.IsGauge shearedDilation := by
  refine ⟨?_, ?_, ∅, isCompact_empty, fun p _ => ?_⟩
  · refine ContDiffOn.congr
      (f := fun y i j => !![(2 : ℂ), (y.1.re : ℂ) / 2; 0, 1 / 2] i j) ?_ fun y hy => ?_
    · refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      · exact contDiffOn_const
      · exact ((Complex.ofRealCLM.comp
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).contDiff.contDiffOn).div_const 2
      · exact contDiffOn_const
      · exact contDiffOn_const
    · funext i j
      rw [gaugeEntries_apply _ hy]
      fin_cases i <;> fin_cases j <;> rfl
  · intro γ hγ p
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    rw [translation_zpow, ← moebius_translationMatrix, ← map_mul]
    refine congrArg moebius (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul]
    show !![(2 : ℂ), ((moebius (translationMatrix ((n : ℂ) * 1)) p).z.re : ℂ) / 2; 0, 1 / 2] =
      !![1, (n : ℂ) * 1; 0, 1] * !![2, (p.z.re : ℂ) / 2; 0, 1 / 2]
    rw [moebius_translationMatrix, translation_apply_z]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    ring
  · refine ⟨dilationMatrix (p.t / 2) (half_pos p.t_pos), ?_, fun q _ => ?_⟩
    · exact ⟨(dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p, by
        show 1 < ((dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p).t
        have := dilationMatrix_smul_t (p.t / 2) (half_pos p.t_pos)
          ((dilationMatrix (p.t / 2) (half_pos p.t_pos))⁻¹ • p)
        rw [smul_inv_smul] at this
        nlinarith [p.t_pos], smul_inv_smul _ _⟩
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]
      simp [shearedDilation, dilationMatrix_lower_left, Matrix.mul_apply]

/-- Non-example: a compact simply connected manifold, such as the 3-sphere, has no Chern–Simons
invariant. -/
theorem not_isChernSimonsInvariant_of_compact_of_simplyConnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [CompactSpace M] [SimplyConnectedSpace M]
    (o : Manifold.Orientation I M) (c : ℝ) : ¬ IsChernSimonsInvariant o c :=
  fun ⟨⟨S, _⟩, _⟩ => (CompleteStructure.isEmpty_of_compact_of_simplyConnected M).false S

/-- Non-example: a simply connected manifold, such as `ℝ³`, has no Chern–Simons invariant, as its
hyperbolic structures have infinite volume. -/
theorem not_isChernSimonsInvariant_of_simplyConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [SimplyConnectedSpace M]
    (o : Manifold.Orientation I M) (c : ℝ) : ¬ IsChernSimonsInvariant o c := by
  rintro ⟨⟨S, g, F, -, hvol, -⟩, -⟩
  have e := S.proj_isQuotientCoveringMap.fundamentalGroupEquiv
    (x := S.proj (UpperHalfSpace.mk 0 1 one_pos)) ⟨_, rfl⟩
  have h1 : Subsingleton (S.Γ)ᵐᵒᵖ := e.symm.toEquiv.subsingleton
  have h2 : Subsingleton S.Γ := MulOpposite.opEquiv.subsingleton
  refine hvol (top_le_iff.1 ?_)
  rw [← UpperHalfSpace.volume_univ]
  refine le_iSup₂_of_le Set.univ ⟨MeasurableSet.univ, fun γ hγ h => ?_⟩ le_rfl
  exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨γ, hγ⟩ : S.Γ) 1)) h

end ChernSimonsSanity

/-! ### The class modulo `π²` -/

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {c c' : ℝ}

/-- Adding `π²` to a value gives a value. -/
theorem IsChernSimonsInvariant.add_pi_sq (h : IsChernSimonsInvariant o c) :
    IsChernSimonsInvariant o (c + π ^ 2) :=
  ⟨h.1, fun S g F h1 h2 h3 h4 => by
    rw [AddCircle.coe_add_period]
    exact h.2 S g F h1 h2 h3 h4⟩

/-- Two values differ by an integral multiple of `π²`. -/
theorem IsChernSimonsInvariant.exists_sub_eq (h : IsChernSimonsInvariant o c)
    (h' : IsChernSimonsInvariant o c') : ∃ n : ℤ, c - c' = n * π ^ 2 := by
  obtain ⟨S, g, F, h1, h2, h3, h4⟩ := h.1
  have e := (h.2 S g F h1 h2 h3 h4).trans (h'.2 S g F h1 h2 h3 h4).symm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 e)
  exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩

/-- The complex volume: if the integral of a gauge over a fundamental domain is `i (V + i c₀)`,
then `c₀` is congruent to the invariant. -/
theorem IsChernSimonsInvariant.exists_eq_of_integral_eq (h : IsChernSimonsInvariant o c)
    {S : CompleteStructure M} {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace}
    (h1 : S.IsPositive o)
    (h2 : S.volume ≠ ⊤) (h3 : S.IsGauge g) (h4 : IsFundamentalDomain S.Γ F) {V c₀ : ℝ}
    (hW : chernSimonsIntegral g F = Complex.I * (V + Complex.I * c₀)) :
    ∃ n : ℤ, c = c₀ + n * π ^ 2 := by
  have e : (c : AddCircle (π ^ 2)) = (c₀ : AddCircle (π ^ 2)) := by
    rw [h.2 S g F h1 h2 h3 h4, chernSimonsClass, hW]
    simp
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 e)
  rw [zsmul_eq_mul] at hn
  exact ⟨n, by linarith⟩

/-- The constant `-1/2` against hyperbolic geometry: for a gauge of a positive structure of finite
volume whose cusps (possibly none) have standard coordinates, the imaginary part of the integral
of the density over any fundamental domain is the hyperbolic volume of the manifold. -/
theorem IsChernSimonsInvariant.im_integral_eq_volume {S : CompleteStructure M}
    {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace} (h1 : S.IsPositive o)
    (h2 : S.volume ≠ ⊤) (h3 : S.IsGauge g) (h4 : IsFundamentalDomain S.Γ F) {k : ℕ}
    {h : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    (hcusp : S.IsCuspCoordinates m l h a b) :
    (chernSimonsIntegral g F).im = S.volume.toReal :=
  FiniteTypeFoundations.im_chernSimonsIntegral_eq_volume h1.isOriented hcusp h3 h2 h4

/-- The complex volume with the hyperbolic volume: the integral is `i (Vol + i c)` up to an
integral multiple of `π²`, and the imaginary part is exact. -/
theorem IsChernSimonsInvariant.exists_integral_eq_complexVolume
    (hc : IsChernSimonsInvariant o c) {S : CompleteStructure M}
    {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace} (h1 : S.IsPositive o)
    (h2 : S.volume ≠ ⊤) (h3 : S.IsGauge g) (h4 : IsFundamentalDomain S.Γ F) {k : ℕ}
    {h : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    (hcusp : S.IsCuspCoordinates m l h a b) :
    ∃ n : ℤ, chernSimonsIntegral g F =
      Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c) + n * (π : ℂ) ^ 2 := by
  obtain ⟨n, hn⟩ := hc.exists_eq_of_integral_eq h1 h2 h3 h4
    (V := (chernSimonsIntegral g F).im) (c₀ := -(chernSimonsIntegral g F).re)
    (by refine Complex.ext ?_ ?_ <;> simp)
  refine ⟨n, Complex.ext ?_ ?_⟩
  · simp [hn, sq]
  · simp [IsChernSimonsInvariant.im_integral_eq_volume h1 h2 h3 h4 hcusp, sq]

open ChernSimonsSanity in
/-- The invariant from the form itself: it is congruent to minus the real part of the integral of
`-1/6 tr ((g⁻¹ dg)³)` over a fundamental domain, the cube antisymmetrised over the six orders of
the coordinate vectors. -/
theorem IsChernSimonsInvariant.exists_eq_neg_re_integral_traceCube
    (h : IsChernSimonsInvariant o c)
    {S : CompleteStructure M} {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace}
    (h1 : S.IsPositive o) (h2 : S.volume ≠ ⊤) (h3 : S.IsGauge g)
    (h4 : IsFundamentalDomain S.Γ F) :
    ∃ n : ℤ, c = -(∫ x in (fun p : UpperHalfSpace => (p.z, p.t)) '' F, -(1 / 6) *
      traceCube (maurerCartan g x (1, 0)) (maurerCartan g x (Complex.I, 0))
        (maurerCartan g x (0, 1))).re + n * π ^ 2 := by
  simp only [← chernSimonsDensity_eq_traceCube]
  refine h.exists_eq_of_integral_eq h1 h2 h3 h4 (V := (chernSimonsIntegral g F).im) ?_
  rw [← chernSimonsIntegral]
  refine Complex.ext ?_ ?_ <;> simp

open ChernSimonsSanity in
/-- The normalisation, on numbers: the form of the map `unipotents` is `-1` at `(0, 1)`, as
`-1/2 tr (E [F, H]) = -1`, and has integral `-log T` over the box of height `T`; a manifold with a
gauge of that integral over a fundamental domain has invariant `+log T` modulo `π²`, and not
`-log T` when `T` is `e`. -/
theorem IsChernSimonsInvariant.normalisation :
    chernSimonsDensity unipotents (0, 1) = -1 ∧
    (∀ T : ℝ, 1 ≤ T → chernSimonsIntegral unipotents (box T) = -(Real.log T : ℂ)) ∧
    ∀ {c : ℝ}, IsChernSimonsInvariant o c →
      ∀ (S : CompleteStructure M) (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
        S.IsPositive o → S.volume ≠ ⊤ → S.IsGauge g → IsFundamentalDomain S.Γ F →
        (∀ T : ℝ, 1 ≤ T → chernSimonsIntegral g F = chernSimonsIntegral unipotents (box T) →
          ∃ n : ℤ, c = Real.log T + n * π ^ 2) ∧
        (chernSimonsIntegral g F = chernSimonsIntegral unipotents (box (Real.exp 1)) →
          ∀ n : ℤ, c ≠ -1 + n * π ^ 2) := by
  refine ⟨chernSimonsDensity_unipotents, fun T hT => chernSimonsIntegral_unipotents hT,
    fun {c} h S g F h1 h2 h3 h4 => ⟨fun T hT hg => h.exists_eq_of_integral_eq h1 h2 h3 h4
      (V := 0) ?_, fun hg n hn => chernSimonsClass_unipotents.2.1 ?_⟩⟩
  · rw [hg, chernSimonsIntegral_unipotents hT]
    simp [← mul_assoc]
  · rw [chernSimonsClass, ← hg, ← chernSimonsClass, ← h.2 S g F h1 h2 h3 h4, hn]
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    simp

end Invariant

/-! ### Reversing the orientation -/

namespace ChernSimonsSanity

/-- Complex conjugation of the plane coordinate, on `ℂ × ℝ`. -/
def conjFst : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Entrywise complex conjugation. -/
def conjEntries : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ =>
    ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE

/-- Entrywise complex conjugation of a matrix of `SL(2, ℂ)`. -/
def conjSL : SL(2, ℂ) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

/-- The gauge carried by the reflection `(z, t) ↦ (conj z, t)`. -/
def mirrorGauge (g : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : SL(2, ℂ) :=
  conjSL (g (reflection p))

theorem reflection_reflection (p : UpperHalfSpace) : reflection (reflection p) = p :=
  UpperHalfSpace.ext (Complex.conj_conj p.z) rfl

theorem reflection_mul_self : reflection * reflection = 1 :=
  IsometryEquiv.ext reflection_reflection

theorem reflection_inv : reflection⁻¹ = reflection :=
  inv_eq_of_mul_eq_one_right reflection_mul_self

theorem conjSL_smul (A : SL(2, ℂ)) (p : UpperHalfSpace) :
    conjSL A • reflection p = reflection (A • p) := by
  refine UpperHalfSpace.ext ?_ ?_
  · show (poincareExtension _ _).z = conj (poincareExtension _ _).z
    simp [poincareExtension, conjSL, map_div₀, Complex.normSq_conj, ← map_mul, ← map_add]
    simp [map_mul, map_add, Complex.conj_ofReal]
  · show (poincareExtension _ _).t = (poincareExtension _ _).t
    simp [poincareExtension, conjSL, Complex.normSq_conj, ← map_mul, ← map_add]

theorem moebius_conjSL (A : SL(2, ℂ)) :
    moebius (conjSL A) = reflection * moebius A * reflection :=
  IsometryEquiv.ext fun p => by
    have := conjSL_smul A (reflection p)
    rwa [reflection_reflection] at this

theorem gaugeEntries_mirrorGauge (g : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (mirrorGauge g) = conjEntries ∘ gaugeEntries g ∘ conjFst := by
  funext x i j
  by_cases hx : 0 < x.2
  · show _ = conj (gaugeEntries g (conjFst x) i j)
    rw [gaugeEntries_apply _ hx, gaugeEntries_apply _ (show 0 < (conjFst x).2 from hx)]
    rfl
  · simp [gaugeEntries, hx, conjFst, conjEntries]

theorem inv_map_conj (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (X.map conj)⁻¹ = X⁻¹.map conj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv]

/-- The reflection changes the sign of the real part of the density. -/
theorem chernSimonsDensity_mirrorGauge (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity (mirrorGauge g) x = -conj (chernSimonsDensity g (conjFst x)) := by
  have hd : ∀ v, fderiv ℝ (gaugeEntries (mirrorGauge g)) x v =
      conjEntries (fderiv ℝ (gaugeEntries g) (conjFst x) (conjFst v)) := by
    intro v
    rw [gaugeEntries_mirrorGauge, ContinuousLinearEquiv.comp_fderiv,
      ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  have hof : ∀ m, Matrix.of (conjEntries m) = (Matrix.of m).map conj := fun m => rfl
  have hI : ((-Complex.I, 0) : ℂ × ℝ) = -(Complex.I, 0) := by simp
  rw [chernSimonsDensity, chernSimonsDensity]
  simp only [hd, hof, congrFun (gaugeEntries_mirrorGauge g) x, Function.comp_apply,
    show conjFst (1, 0) = (1, 0) by simp [conjFst],
    show conjFst (Complex.I, 0) = (-Complex.I, 0) by simp [conjFst],
    show conjFst (0, 1) = (0, 1) by simp [conjFst], inv_map_conj, hI, map_neg]
  rw [show Matrix.of (-conjEntries (fderiv ℝ (gaugeEntries g) (conjFst x) (Complex.I, 0))) =
      -(Matrix.of (fderiv ℝ (gaugeEntries g) (conjFst x) (Complex.I, 0))).map conj from rfl]
  simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.map_mul]
  rw [← Matrix.map_sub (starRingEnd ℂ) (map_sub _), ← Matrix.map_mul,
    show ∀ P : Matrix (Fin 2) (Fin 2) ℂ, (P.map conj).trace = conj P.trace from fun P => by
      simp [Matrix.trace_fin_two]]
  simp only [map_neg, map_mul, map_div₀, map_one, map_ofNat, Matrix.mul_sub, Matrix.trace_sub,
    map_sub]
  ring

theorem measurePreserving_conjFst : MeasurePreserving (conjFst : ℂ × ℝ → ℂ × ℝ) volume volume :=
  Complex.conjLIE.measurePreserving.prod (MeasurePreserving.id _)

theorem chernSimonsIntegral_mirrorGauge (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace) :
    chernSimonsIntegral (mirrorGauge g) (reflection '' F) = -conj (chernSimonsIntegral g F) := by
  have him : (fun p : UpperHalfSpace => (p.z, p.t)) '' (reflection '' F) =
      conjFst '' ((fun p : UpperHalfSpace => (p.z, p.t)) '' F) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [chernSimonsIntegral, chernSimonsIntegral, him,
    measurePreserving_conjFst.setIntegral_image_emb
      conjFst.toHomeomorph.measurableEmbedding]
  simp only [chernSimonsDensity_mirrorGauge]
  have h2 : ∀ x, conjFst (conjFst x) = x := fun x => by simp [conjFst]
  simp [h2, integral_neg, integral_conj]

variable {X : Type*} [TopologicalSpace X]

theorem orbitRel_mirror (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (p q : UpperHalfSpace) :
    MulAction.orbitRel Γ UpperHalfSpace p q ↔
      MulAction.orbitRel (Γ.map (MulAut.conj reflection).toMonoidHom) UpperHalfSpace
        (reflection p) (reflection q) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    refine ⟨⟨_, Subgroup.mem_map_of_mem _ hg⟩, ?_⟩
    show (reflection * g * reflection⁻¹) (reflection q) = reflection (g q)
    rw [reflection_inv]
    show reflection (g (reflection (reflection q))) = _
    rw [reflection_reflection]
  · rintro ⟨⟨_, g, hg, rfl⟩, h⟩
    refine ⟨⟨g, hg⟩, reflection.injective ?_⟩
    show reflection (g q) = reflection p
    refine Eq.trans ?_ h
    show reflection (g q) = (reflection * g * reflection⁻¹) (reflection q)
    rw [reflection_inv]
    show _ = reflection (g (reflection (reflection q)))
    rw [reflection_reflection]

theorem conj_reflection_apply (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    (MulAut.conj reflection).toMonoidHom g p = reflection (g (reflection p)) := by
  show (reflection * g * reflection⁻¹) p = _
  rw [reflection_inv]
  rfl

/-- The mirror image of a structure. -/
def mirror (S : CompleteStructure X) : CompleteStructure X where
  Γ := S.Γ.map (MulAut.conj reflection).toMonoidHom
  free := by
    rintro _ ⟨g, hg, rfl⟩ p hp
    rw [conj_reflection_apply] at hp
    have := S.free g hg (reflection p)
      (reflection.injective (hp.trans (reflection_reflection p).symm))
    rw [this, map_one]
  properlyDiscontinuous := by
    intro c r
    refine ((S.properlyDiscontinuous (reflection c) r).image
      (MulAut.conj reflection).toMonoidHom).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, _, ⟨q, hq, rfl⟩, hq'⟩
    refine ⟨g, ⟨hg, g (reflection q), ⟨reflection q, ?_, rfl⟩, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, reflection.dist_eq]
      exact hq
    · rw [conj_reflection_apply] at hq'
      rw [Metric.mem_closedBall, ← reflection.dist_eq, reflection_reflection]
      exact hq'
  homeomorph := S.homeomorph.trans
    (Homeomorph.Quotient.congr reflection.toHomeomorph (orbitRel_mirror S.Γ))

theorem mirror_proj (S : CompleteStructure X) (p : UpperHalfSpace) :
    (mirror S).proj p = S.proj (reflection p) :=
  (mirror S).homeomorph.symm_apply_eq.2 (by
    show _ = Homeomorph.Quotient.congr reflection.toHomeomorph (orbitRel_mirror S.Γ)
      (S.homeomorph (S.homeomorph.symm _))
    rw [Homeomorph.apply_symm_apply]
    show _ = Quotient.mk _ (reflection (reflection p))
    rw [reflection_reflection])

theorem mirror_volume_ne_top (S : CompleteStructure X) (h : S.volume ≠ ⊤) :
    (mirror S).volume ≠ ⊤ := by
  refine ne_top_of_le_ne_top h (iSup₂_le fun B ⟨hB, hd⟩ => ?_)
  rw [← volume_image_isometryEquiv reflection B]
  refine le_iSup₂_of_le (reflection '' B) ⟨measurableSet_image_isometryEquiv reflection hB, ?_⟩
    le_rfl
  intro g hg hg1
  have hd' := hd _ (Subgroup.mem_map_of_mem _ hg) fun h1 =>
    hg1 ((MulAut.conj reflection).injective (h1.trans (map_one _).symm))
  have him := Set.disjoint_image_of_injective reflection.injective hd'
  rw [Set.image_image] at him
  rw [Set.image_image]
  simp only [conj_reflection_apply, reflection_reflection] at him
  exact him

theorem reflection_image_horoball (h : SL(2, ℂ)) :
    reflection '' horoball h = horoball (conjSL h) := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨reflection p, hp, conjSL_smul h p⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨h • reflection p, ⟨reflection p, hp, rfl⟩, ?_⟩
    show reflection (h • reflection p) = conjSL h • p
    rw [← conjSL_smul, reflection_reflection]

theorem isGauge_mirrorGauge {S : CompleteStructure X} {g : UpperHalfSpace → SL(2, ℂ)}
    (h : S.IsGauge g) :
    (mirror S).IsGauge (mirrorGauge g) := by
  obtain ⟨hd, he, K, hK, hB⟩ := h
  refine ⟨?_, ?_, reflection '' K, hK.image reflection.continuous, ?_⟩
  · rw [gaugeEntries_mirrorGauge]
    exact conjEntries.contDiff.comp_contDiffOn (hd.comp conjFst.contDiff.contDiffOn fun x hx => hx)
  · rintro _ ⟨γ, hγ, rfl⟩ p
    have := he γ hγ (reflection p)
    rw [mirrorGauge, mirrorGauge, conj_reflection_apply, reflection_reflection, moebius_conjSL,
      moebius_conjSL, this]
    show _ = reflection * γ * reflection⁻¹ * _
    rw [reflection_inv]
    simp only [mul_assoc, ← mul_assoc reflection reflection, reflection_mul_self, one_mul]
  · intro p hp
    obtain ⟨m, hm, hm'⟩ := hB (reflection p) fun γ hγ hmem =>
      hp _ (Subgroup.mem_map_of_mem _ hγ) ⟨_, hmem, (conj_reflection_apply γ p).symm⟩
    refine ⟨conjSL m, ?_, fun q hq => ?_⟩
    · rw [← reflection_image_horoball]
      exact ⟨_, hm, reflection_reflection p⟩
    · rw [← reflection_image_horoball] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [mirrorGauge, reflection_reflection, ← map_inv, ← map_mul]
      show conj _ = _
      rw [hm' q hq, map_zero]

/-- The reflection `(x, y, s) ↦ (x, -y, s)` of `ℝ³`. -/
def flipSecond : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Matrix.diagonal ![(1 : ℝ), -1, 1])
    (by simp [Matrix.det_diagonal, Fin.prod_univ_three])).toContinuousLinearEquiv

theorem flipSecond_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flipSecond x i = ![(1 : ℝ), -1, 1] i * x i := by
  fin_cases i <;>
    simp [flipSecond, Matrix.toLinearEquiv, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, EuclideanSpace.basisFun_apply]

theorem mdifferentiableAt_of_preservesAt_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {f : EuclideanSpace ℝ (Fin 3) → M} {x : EuclideanSpace ℝ (Fin 3)} 
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o f x) :
    MDifferentiableAt (𝓡 3) I f x := by
  by_contra hf
  obtain ⟨A, hA, -⟩ := h
  have h0 : ∀ v, A v = 0 := fun v => by
    rw [hA, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl
  have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro hc
    simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hc
  exact hne (A.injective ((h0 _).trans (map_zero A).symm))

theorem isPositive_mirror {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {S : CompleteStructure M}
    {o : Manifold.Orientation I M} (h : S.IsPositive o) : (mirror S).IsPositive (-o) := by
  have hdet :
      LinearMap.det (flipSecond.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have : (flipSecond.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal ![(1 : ℝ), -1, 1]) := rfl
    rw [this, LinearMap.det_toLin]
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  have hrev := (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff flipSecond).2 hdet
  set f : EuclideanSpace ℝ (Fin 3) → M := fun x => S.proj
    (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))
  have hf : (fun x : (EuclideanSpace ℝ (Fin 3)) => (mirror S).proj
      (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))) =
        f ∘ flipSecond := by
    funext x
    rw [mirror_proj]
    refine congrArg S.proj (UpperHalfSpace.ext ?_ ?_)
    · simp [flipSecond_apply]
    · simp [flipSecond_apply]
  rw [CompleteStructure.IsPositive, hf]
  intro x
  exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (flipSecond x))).comp (hrev x)
    (mdifferentiableAt_of_preservesAt_three (h (flipSecond x)))
    ((flipSecond.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)

theorem isFundamentalDomain_mirror {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {F : Set UpperHalfSpace} (h : IsFundamentalDomain S.Γ F) :
    IsFundamentalDomain (mirror S).Γ (reflection '' F) := by
  refine h.image_of_equiv reflection.toEquiv
    (measurePreserving_isometryEquiv reflection.symm).quasiMeasurePreserving
    (Subgroup.equivMapOfInjective S.Γ _ (MulAut.conj reflection).injective).symm.toEquiv ?_
  rintro γ q
  obtain ⟨⟨g, hg⟩, rfl⟩ := (Subgroup.equivMapOfInjective S.Γ (MulAut.conj reflection).toMonoidHom
    (MulAut.conj reflection).injective).surjective γ
  show reflection ((Subgroup.equivMapOfInjective S.Γ (MulAut.conj reflection).toMonoidHom
    (MulAut.conj reflection).injective).symm _ • q) = _
  rw [MulEquiv.symm_apply_apply]
  show reflection (g q) = (MulAut.conj reflection).toMonoidHom g (reflection q)
  rw [conj_reflection_apply, reflection_reflection]

end ChernSimonsSanity

open ChernSimonsSanity in
/-- Reversing the orientation changes the sign of the invariant. -/
theorem IsChernSimonsInvariant.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {c : ℝ}
    (h : IsChernSimonsInvariant o c) : IsChernSimonsInvariant (-o) (-c) := by
  obtain ⟨⟨S, g, F, h1, h2, h3, h4⟩, hall⟩ := h
  refine ⟨⟨mirror S, mirrorGauge g, reflection '' F, isPositive_mirror h1,
    mirror_volume_ne_top S h2, isGauge_mirrorGauge h3, isFundamentalDomain_mirror S h4⟩, ?_⟩
  intro S' g' F' h1' h2' h3' h4'
  have h1'' := isPositive_mirror h1'
  rw [Manifold.Orientation.neg_neg] at h1''
  have hn := hall _ _ _ h1'' (mirror_volume_ne_top S' h2') (isGauge_mirrorGauge h3')
    (isFundamentalDomain_mirror S' h4')
  rw [chernSimonsClass, chernSimonsIntegral_mirrorGauge] at hn
  rw [chernSimonsClass, AddCircle.coe_neg, hn]
  simp

/-- An oriented manifold with the same invariant as the manifold with the opposite orientation, as
when it has an orientation-reversing symmetry, has invariant `0` or `π² / 2` modulo `π²`. -/
theorem IsChernSimonsInvariant.two_mul_eq_of_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {c : ℝ} (h : IsChernSimonsInvariant o c) (h' : IsChernSimonsInvariant (-o) c) :
    ∃ n : ℤ, 2 * c = n * π ^ 2 := by
  obtain ⟨n, hn⟩ := h'.exists_sub_eq h.neg
  exact ⟨n, by linarith⟩

namespace ChernSimonsSanity

/-! ### A manifold with six cusps -/

theorem picardModel_isOriented : picardModel.IsOriented := fun γ hγ => by
  obtain ⟨A, -, rfl⟩ := (Picard.mem_isomGamma_iff γ).1 hγ
  exact ⟨_, rfl⟩

theorem picardModel_exists_isCuspCoordinates :
    ∃ (g : Fin 6 → SL(2, ℂ)) (a b : Fin 6 → ℂ),
      picardModel.IsCuspCoordinates Picard.isomMeridian Picard.isomLongitude g a b :=
  CompleteStructure.IsCuspBasis.exists_isCuspCoordinates Picard.exists_cusp_data

theorem picardModel_volume :
    picardModel.volume = ENNReal.ofReal (40 * lobachevsky (π / 4)) :=
  picardModel.volume_eq_forty_mul_lobachevsky_of_Γ_eq_isomGamma rfl

/-- Example: the orbit space of the congruence subgroup of level `2 + i` of the Picard group, a
manifold of finite volume with six cusps, has a gauge and a fundamental domain. -/
theorem exists_gauge_picardModel :
    picardModel.volume ≠ ⊤ ∧
      ∃ (g : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
        picardModel.IsGauge g ∧ IsFundamentalDomain picardModel.Γ F := by
  obtain ⟨g, a, b, h⟩ := picardModel_exists_isCuspCoordinates
  obtain ⟨ρ, hρ⟩ := FiniteTypeFoundations.SpinLift.exists_lift_SL2 picardModel_isOriented h
  obtain ⟨f, hf⟩ := FiniteTypeFoundations.exists_isGauge picardModel_isOriented h hρ
  obtain ⟨D, Ω, Λ, hD⟩ := CompleteStructure.exists_smoothData picardModel_isOriented h
  exact ⟨by rw [picardModel_volume]; exact ENNReal.ofReal_ne_top, f, _, hf,
    hD.isFundamentalDomain⟩

/-- Value: for that manifold the imaginary part of `-1/6 ∫ tr ((g⁻¹ dg)³)` is the hyperbolic
volume `40 Λ(π/4) = 18.32…`, whatever the gauge and the fundamental domain. -/
theorem im_integral_picardModel {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace}
    (hg : picardModel.IsGauge g) (hF : IsFundamentalDomain picardModel.Γ F) :
    (chernSimonsIntegral g F).im = 40 * lobachevsky (π / 4) ∧
      18.31 < (chernSimonsIntegral g F).im ∧ (chernSimonsIntegral g F).im < 18.33 := by
  obtain ⟨c, a, b, h⟩ := picardModel_exists_isCuspCoordinates
  obtain ⟨hl, hu⟩ := forty_mul_lobachevsky_pi_div_four_bounds
  have hv : picardModel.volume ≠ ⊤ := by rw [picardModel_volume]; exact ENNReal.ofReal_ne_top
  have e : (chernSimonsIntegral g F).im = 40 * lobachevsky (π / 4) := by
    rw [FiniteTypeFoundations.im_chernSimonsIntegral_eq_volume picardModel_isOriented h hg hv hF,
      picardModel_volume, ENNReal.toReal_ofReal]
    linarith
  exact ⟨e, e ▸ hl, e ▸ hu⟩

/-! ### Independence of the gauge and of the domain, and the Whitehead link -/

/-- Property: for a group with cusp coordinates all gauges and all fundamental domains give the
same class modulo `π²`, so the clause for all choices is met on every such manifold. -/
theorem chernSimonsClass_independent {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {h : Fin k → SL(2, ℂ)} (hΓ : S.IsOriented)
    (hc : S.IsCuspCoordinates m l h a b) (hvol : S.volume ≠ ⊤)
    {g g' : UpperHalfSpace → SL(2, ℂ)} {F F' : Set UpperHalfSpace}
    (hg : S.IsGauge g) (hF : IsFundamentalDomain S.Γ F) (hg' : S.IsGauge g')
    (hF' : IsFundamentalDomain S.Γ F') :
    chernSimonsClass g F = chernSimonsClass g' F' :=
  FurtherTheory.ChernSimons.chernSimonsClass_eq_of_isGauge hΓ hc hvol hg hF hg' hF'

/-- Value: on every oriented manifold with a positive structure whose group is that of the
Whitehead link the invariant is `π²/4` and no other class: it is neither `0` nor `-π²/4`, which is
the invariant of the opposite orientation. -/
theorem isChernSimonsInvariant_whitehead {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M}
    (hΓ : S.Γ = Whitehead.group) (hS : S.IsPositive o) :
    IsChernSimonsInvariant o (π ^ 2 / 4) ∧ IsChernSimonsInvariant (-o) (-(π ^ 2 / 4)) ∧
      ¬ IsChernSimonsInvariant o 0 ∧ ¬ IsChernSimonsInvariant o (-(π ^ 2 / 4)) := by
  have h := (FurtherTheory.ChernSimons.isChernSimonsInvariant_whitehead hS hΓ (π ^ 2 / 4)).2 rfl
  refine ⟨h, h.neg, fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_sub_eq h'
    have hpi : (0 : ℝ) < π ^ 2 := pow_pos Real.pi_pos 2
    have h4 : (4 : ℝ) * n = 1 := mul_right_cancel₀ hpi.ne' (by linarith)
    have : (4 : ℤ) * n = 1 := by exact_mod_cast h4
    omega
  · obtain ⟨n, hn⟩ := h.exists_sub_eq h'
    have hpi : (0 : ℝ) < π ^ 2 := pow_pos Real.pi_pos 2
    have h4 : (2 : ℝ) * n = 1 := mul_right_cancel₀ hpi.ne' (by linarith)
    have : (2 : ℤ) * n = 1 := by exact_mod_cast h4
    omega

/-- Example: the orbit space of the group of the Whitehead link is an oriented manifold of finite
volume, and its Chern–Simons invariant is `π²/4` modulo `π²`. -/
theorem exists_isChernSimonsInvariant_whitehead :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
          (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (_ : IsManifold (𝓡 3) ∞ (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (o : Manifold.Orientation (𝓡 3) (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace)),
      Whitehead.model.IsPositive o ∧ Whitehead.model.volume ≠ ⊤ ∧
        ∀ c : ℝ, IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = π ^ 2 / 4 + n * π ^ 2 := by
  obtain ⟨cs, hm, o, ho⟩ :=
    Whitehead.model.exists_isPositive FiniteTypeFoundations.Whitehead.isOriented_model
  have h := (isChernSimonsInvariant_whitehead rfl ho).1
  refine ⟨cs, hm, o, ho, FiniteTypeFoundations.Whitehead.volume_model_lt_top.ne,
    fun c => ⟨fun hc => ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hc.exists_sub_eq h
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    refine ⟨h.1, fun S g F h1 h2 h3 h4 => ?_⟩
    rw [← h.2 S g F h1 h2 h3 h4]
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, by
      rw [zsmul_eq_mul, Int.cast_neg]; ring⟩)

/-- Value: for this manifold the real part of `-1/6 ∫ tr ((g⁻¹ dg)³)` is `-π²/4` modulo `π²` and
its imaginary part is the volume `8 Λ(π/4) = 3.66…`, whatever the gauge and the domain. -/
theorem integral_whitehead {g : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace}
    (hg : Whitehead.model.IsGauge g) (hF : IsFundamentalDomain Whitehead.model.Γ F) :
    (∃ n : ℤ, (chernSimonsIntegral g F).re = -(π ^ 2 / 4) + n * π ^ 2) ∧
      (chernSimonsIntegral g F).im = 8 * lobachevsky (π / 4) ∧
      3.663 < (chernSimonsIntegral g F).im ∧ (chernSimonsIntegral g F).im < 3.666 := by
  have hv := FiniteTypeFoundations.Whitehead.volume_model_lt_top.ne
  obtain ⟨hl, hu⟩ := Whitehead.eight_mul_lobachevsky_pi_div_four_bounds
  have e : (chernSimonsIntegral g F).im = 8 * lobachevsky (π / 4) := by
    rw [FiniteTypeFoundations.im_chernSimonsIntegral_eq_volume
        FiniteTypeFoundations.Whitehead.isOriented_model
        FiniteTypeFoundations.Whitehead.isCuspCoordinates hg hv hF,
      Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group Whitehead.model rfl,
      ENNReal.toReal_ofReal]
    linarith
  have hc := FurtherTheory.ChernSimons.chernSimonsClass_eq_pi_sq_div_four (S := Whitehead.model)
    (A := 1)
    (by rw [map_one, map_one]; exact (Subgroup.map_id _).symm) hv hg hF
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hc)
  rw [zsmul_eq_mul] at hn
  exact ⟨⟨-n, by push_cast; linarith⟩, e, e ▸ hl, e ▸ hu⟩

end ChernSimonsSanity

/-! ### The Chern–Simons invariant of the hyperbolic metric -/

section Metric

open Set Manifold CoordinateModels Checks.ChernSimonsMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace ChernSimonsSanity

/-- The curvature `Ω = dθ + θ ∧ θ` of a matrix `θ` of one-forms. -/
def curvature (θ : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (i j : Fin 3) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (𝓡 3) (θ i j) +
    ∑ k, wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ i k) (θ k j)

/-- The form `½ TP₁ = (1/8π²) (θ₀₁ ∧ θ₀₂ ∧ θ₁₂ + θ₀₁ ∧ Ω₀₁ + θ₀₂ ∧ Ω₀₂ + θ₁₂ ∧ Ω₁₂)` of Chern and
Simons, whose integral is their invariant of a metric. -/
def chernSimonsForm (θ : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  (1 / (8 * π ^ 2)) •
    (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ 0 1)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ 0 2) (θ 1 2)) +
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ 0 1) (curvature θ 0 1) +
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ 0 2) (curvature θ 0 2) +
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (θ 1 2) (curvature θ 1 2))

/-- For a skew matrix the form of Chern and Simons is `-1/16π²` times
`tr (θ ∧ dθ + (2/3) θ ∧ θ ∧ θ)`. -/
theorem matrixChernSimonsForm_eq
    {θ : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ∀ i j x v, θ i j x ![v] = -θ j i x ![v]) :
    matrixChernSimonsForm θ = (-(16 * π ^ 2)) • chernSimonsForm θ := by
  have hθ' : ∀ i j, θ i j = (-1 : ℝ) • θ j i := fun i j => by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, hθ, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, neg_one_smul]
  have hb : ∀ i j x u w,
      extDeriv (𝓡 3) (θ i j) x ![u, w] = -extDeriv (𝓡 3) (θ j i) x ![u, w] :=
    fun i j x u w => by
      rw [hθ' i j, Manifold.extDeriv_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        neg_one_smul]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have ha0 : ∀ i u, θ i i x ![u] = 0 := fun i u => self_eq_neg.1 (hθ i i x u)
  have hb0 : ∀ i u w, extDeriv (𝓡 3) (θ i i) x ![u, w] = 0 := fun i u w =>
    self_eq_neg.1 (hb i i x u w)
  rw [show v = ![v 0, v 1, v 2] from funext fun i => by fin_cases i <;> rfl]
  simp only [matrixChernSimonsForm, chernSimonsForm, curvature, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedgeOne_apply_two, wedgeOne_apply_one, ContinuousLinearMap.mul_apply', smul_eq_mul,
    Fin.sum_univ_three, ha0, hb0, hθ 1 0, hθ 2 0, hθ 2 1, hb 1 0, hb 2 0, hb 2 1]
  field_simp
  ring

variable {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {o : Manifold.Orientation (𝓡 3) M} {c : ℝ}

/-- The manifold `M` with the metric `h` is a hyperbolic manifold of finite volume: the projection
of the positive structure `S` is a local isometry from hyperbolic space to it. -/
def IsHyperbolicMetric (S : CompleteStructure M) (o : Manifold.Orientation (𝓡 3) M)
    (h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) : Prop :=
  S.IsPositive o ∧ S.volume ≠ ⊤ ∧
    IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint)

/-- The third vector of the frame `e` points into the cusps of `S`: high up in a cusp it is the
velocity of the vertical lines. -/
def PointsIntoCusps (S : CompleteStructure M) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) :
    Prop :=
  ∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
    IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T)

/-- The frame `e` is orthonormal for the metric `h`. -/
def IsOrthonormalFrame (h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ ∧
    ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0

variable [T2Space M]

/-- The invariant of Chern and Simons in an orthonormal frame: the integral of their form of the
Levi-Civita connection. -/
def metricInvariant [SigmaCompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (he : IsOrthonormalFrame h e) : ℝ :=
  Manifold.integral (𝓡 3) o (chernSimonsForm (frameConnectionEntry he.1))

/-- The integral of `1/8 tr (A ∧ dA + (2/3) A ∧ A ∧ A)` for the Levi-Civita connection `A` is `-2π²`
times the invariant of Chern and Simons. -/
theorem integral_matrixChernSimonsForm [SigmaCompactSpace M] (he : IsOrthonormalFrame h e) :
    1 / 8 * Manifold.integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he.1)) =
      -(2 * π ^ 2 * metricInvariant o he) := by
  rw [metricInvariant,
    matrixChernSimonsForm_eq fun i j x v => frameConnectionEntry_skew he.1 i j x v]
  refine (congrArg _ (Manifold.integral_smul (𝓡 3) o _ _)).trans ?_
  rw [smul_eq_mul]
  ring

end ChernSimonsSanity

open ChernSimonsSanity

variable [T2Space M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {o : Manifold.Orientation (𝓡 3) M} {c : ℝ}

/-- **The invariant is that of the hyperbolic metric, with cusps allowed.** On an oriented
hyperbolic manifold of finite volume the values are `2π²` times the invariant of Chern and Simons
of the metric, modulo `π²`, in any orthonormal frame whose third vector points into the cusps. -/
theorem isChernSimonsInvariant_iff_of_pointsIntoCusps [SigmaCompactSpace M]
    {S : CompleteStructure M} (hS : IsHyperbolicMetric S o h) (he : IsOrthonormalFrame h e)
    (hcusp : PointsIntoCusps S e) :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = 2 * π ^ 2 * metricInvariant o he + n * π ^ 2 := by
  rw [isChernSimonsInvariant_iff_of_isPositive hS.1 hS.2.1 hS.2.2 he.2 he.1 hcusp,
    integral_matrixChernSimonsForm]
  exact exists_congr fun n => by rw [sub_neg_eq_add, add_comm]

/-- Such frames exist. -/
theorem exists_pointsIntoCusps [SigmaCompactSpace M] {S : CompleteStructure M}
    (hS : IsHyperbolicMetric S o h) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (he : IsOrthonormalFrame h e),
      PointsIntoCusps S e ∧ IsChernSimonsInvariant o (2 * π ^ 2 * metricInvariant o he) := by
  obtain ⟨e, he, horth, hcusp⟩ := exists_orthonormal_frame hS.1.isOriented hS.2.1 hS.2.2
  exact ⟨e, ⟨he, horth⟩, hcusp,
    (isChernSimonsInvariant_iff_of_pointsIntoCusps hS ⟨he, horth⟩ hcusp).2 ⟨0, by simp⟩⟩

/-- **The invariant is that of the hyperbolic metric**: on a closed manifold with a metric of
curvature `-1` the values are `2π²` times the invariant of Chern and Simons of the metric, modulo
`π²`, in any orthonormal frame. -/
theorem isChernSimonsInvariant_iff_of_closed [CompactSpace M] [ConnectedSpace M]
    (hh : Riemannian.HasConstantCurvature h (-1)) (he : IsOrthonormalFrame h e) :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = 2 * π ^ 2 * metricInvariant o he + n * π ^ 2 := by
  obtain ⟨S, -, hΦ⟩ := CompleteStructure.exists_smooth_of_hasConstantCurvature h
    (Riemannian.IsComplete.of_compactSpace h) hh
  have key (o : Manifold.Orientation (𝓡 3) M) (hS : S.IsPositive o) (c : ℝ) :=
    isChernSimonsInvariant_iff_of_pointsIntoCusps (c := c)
      ⟨hS, volume_ne_top_of_compactSpace S, hΦ⟩ he
      fun B hB => absurd hB (not_isCuspHoroball_of_compactSpace S B)
  obtain hS | hS := isPositive_or_isPositive_neg o hΦ
  · exact key o hS c
  · have hn : IsChernSimonsInvariant o c ↔ IsChernSimonsInvariant (-o) (-c) :=
      ⟨fun h => h.neg, fun h => by simpa [Manifold.Orientation.neg_neg_self] using h.neg⟩
    have hi : metricInvariant (-o) he = -metricInvariant o he := integral_orientation_neg ..
    rw [hn, key (-o) hS, hi]
    exact ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩⟩

/-- In terms of the Chern–Simons integral `r` of the Levi-Civita connection in a framing, which is
`(1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)`, the values are `-π² r` modulo `π²`. -/
theorem isChernSimonsInvariant_iff_of_isGravitationalChernSimons [CompactSpace M]
    [ConnectedSpace M] (hh : Riemannian.HasConstantCurvature h (-1))
    {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {r : ℝ}
    (hr : IsGravitationalChernSimons o h f r) :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = -(π ^ 2 * r) + n * π ^ 2 := by
  obtain ⟨e, hfe, he, rfl⟩ := hr
  have he' : IsOrthonormalFrame h e := ⟨he, fun x i => (hfe x i).1⟩
  rw [isChernSimonsInvariant_iff_of_closed hh he',
    show 1 / (8 * π ^ 2) = 1 / π ^ 2 * (1 / 8) by ring, mul_assoc (1 / π ^ 2),
    integral_matrixChernSimonsForm he']
  refine exists_congr fun n => ?_
  rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul, neg_neg]

/-- Every oriented manifold with a positive structure of finite volume has the invariant. -/
theorem exists_isChernSimonsInvariant {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} (hS : S.IsPositive o)
    (hvol : S.volume ≠ ⊤) : ∃ c, IsChernSimonsInvariant o c :=
  Checks.ChernSimonsMetric.exists_isChernSimonsInvariant hS hvol

end Metric

end Hyperbolic

end
