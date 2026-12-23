/-
The area of a map in the charts of another surface.
-/
import Canon.Lemmas.BareCurves.HalfPlaneStokes
import Canon.Lemmas.BareCurves.HolomorphicSmooth
import Canon.Lemmas.BareCurves.Monotonicity

/-!
# The area in the charts of another surface

Let an open part of a surface be embedded in the domain of a map.  In the coordinates of this
surface the area of the map is the integral of a Jacobian, which bounds the energy if the map is
tame.

## Main definition

* `BareCurves.chartPart p O`: a set of the plane whose points in the closed half-plane are the
  coordinates of the points of `O` in the chart at `p`.

## Main results

* `BareCurves.integral_eq_setIntegral_jacobian`: the area is the integral of a Jacobian.
* `BareCurves.IsTameMap.sq_norm_fderiv_le`: a tame map is tame in these coordinates.
-/

open Filter Manifold MeasureTheory Module Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open FurtherProofs.OoguriVafa (formDensity_planeBasis partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The determinant and the columns of the multiplication by a complex number on the plane. -/
theorem det_eq_of_mul {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℂ}
    (h : ∀ v, planeEquiv (D v) = c * planeEquiv v) :
    LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        c.re ^ 2 + c.im ^ 2 ∧
      D (EuclideanSpace.single 1 1) =
        c.re • EuclideanSpace.single 1 1 + c.im • EuclideanSpace.single 0 1 ∧
      D (EuclideanSpace.single 0 1) =
        c.re • EuclideanSpace.single 0 1 - c.im • EuclideanSpace.single 1 1 := by
  have h1 := h (EuclideanSpace.single 1 1)
  have h0 := h (EuclideanSpace.single 0 1)
  simp only [planeEquiv_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im, PiLp.single_apply,
    ite_true, one_ne_zero, zero_ne_one, ite_false] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, h0, h1]
    ring
  · ext i
    fin_cases i <;> simp [h1]
  · ext i
    fin_cases i <;> simp [h0]

section Part

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The points of the plane that the chart at `p` sends to the part `O` of a surface, once the points
below the edge of the half-plane are moved up to the edge.  In the closed half-plane these are the
coordinates of the points of `O` (`BareCurves.mem_chartPart_iff`); below the edge the set goes on, so
that it is open in the plane if `O` is open. -/
def chartPart (p : S) (O : Set S) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (𝓡∂ 2).symm ⁻¹' ((chartAt (EuclideanHalfSpace 2) p).target ∩
    (chartAt (EuclideanHalfSpace 2) p).symm ⁻¹' O)

theorem isOpen_chartPart (p : S) {O : Set S} (hO : IsOpen O) : IsOpen (chartPart p O) :=
  ((chartAt (EuclideanHalfSpace 2) p).isOpen_inter_preimage_symm hO).preimage
    (𝓡∂ 2).continuous_symm

theorem mem_chartPart_iff {p : S} {O : Set S} {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    z ∈ chartPart p O ↔
      z ∈ (extChartAt (𝓡∂ 2) p).target ∧ (extChartAt (𝓡∂ 2) p).symm z ∈ O := by
  have h : z ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hz
  rw [extChartAt_target]
  exact ⟨fun h' => ⟨⟨h'.1, h⟩, h'.2⟩, fun h' => ⟨h'.1.1, h'.2⟩⟩

end Part

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {v : BareMap L} {w : X → V} {C : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {ψ : S → v.carrier} {O : Opens S} {p : S}

/-- The derivatives of a function of the embedded part, in the coordinates. -/
theorem fderiv_comp_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : v.carrier → W} {g : EuclideanSpace ℝ (Fin 2) → v.carrier} {z : EuclideanSpace ℝ (Fin 2)}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℂ}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, W) f (g z))
    (hD : ∀ v, planeEquiv (D v) = c * planeEquiv v)
    (hg : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z D) :
    fderiv ℝ (f ∘ g) z (EuclideanSpace.single 1 1) =
        c.re • partialDeriv f 1 (g z) + c.im • partialDeriv f 0 (g z) ∧
      fderiv ℝ (f ∘ g) z (EuclideanSpace.single 0 1) =
        c.re • partialDeriv f 0 (g z) - c.im • partialDeriv f 1 (g z) := by
  obtain ⟨-, h1, h0⟩ := det_eq_of_mul hD
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] W := mfderiv (𝓡∂ 2) 𝓘(ℝ, W) f (g z)
  have h2 : HasFDerivAt (f ∘ g) (A.comp D) z := (hf.hasMFDerivAt.comp z hg).hasFDerivAt
  have h3 (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (f ∘ g) z x = A (D x) := by
    rw [h2.fderiv]
    rfl
  rw [h3, h3, h1, h0, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

section Derivative

variable {g : EuclideanSpace ℝ (Fin 2) → v.carrier} {z : EuclideanSpace ℝ (Fin 2)}
  {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℂ}

/-- In the coordinates a primitive gives the density of the area as a Jacobian. -/
theorem jacobian_eq (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {κ : X → V →L[ℝ] ℝ}
    (hκ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ)
    (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (g z))
    (hd : ∀ a b, σ.toFun (v.toFun (g z)) ![a, b] =
      (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ (v.toFun (g z)) a)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (v.toFun (g z)) b) -
        (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ (v.toFun (g z)) b)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (v.toFun (g z)) a))
    (hD : ∀ v, planeEquiv (D v) = c * planeEquiv v)
    (hg : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z D) :
    jacobian ((κ ∘ v.toFun) ∘ g) ((w ∘ v.toFun) ∘ g) z =
      (c.re ^ 2 + c.im ^ 2) * areaDensity σ v (g z) := by
  obtain ⟨h1, h0⟩ := fderiv_comp_single (((hκ _).mdifferentiableAt (by simp)).comp _ hv) hD hg
  obtain ⟨h1', h0'⟩ := fderiv_comp_single (((hw _).mdifferentiableAt (by simp)).comp _ hv) hD hg
  rw [areaDensity_eq_partialDeriv hw hκ hv hd, jacobian, h1, h0, h1', h0']
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- In the coordinates a tame map is tame. -/
theorem IsTameMap.sq_norm_fderiv_le (hv : IsTameMap σ v w C) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hD : ∀ v, planeEquiv (D v) = c * planeEquiv v)
    (hg : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z D) :
    ‖fderiv ℝ ((w ∘ v.toFun) ∘ g) z (EuclideanSpace.single 0 1)‖ ^ 2 +
      ‖fderiv ℝ ((w ∘ v.toFun) ∘ g) z (EuclideanSpace.single 1 1)‖ ^ 2 ≤
        2 * C * ((c.re ^ 2 + c.im ^ 2) * areaDensity σ v (g z)) := by
  obtain ⟨h1, h0⟩ := fderiv_comp_single (((hw.comp hv.contMDiff) _).mdifferentiableAt (by simp)) hD
    hg
  have key (a b : ℝ) (x y : V) : ‖a • x + b • y‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h2 : ‖a • x + b • y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [← sq_abs a, ← sq_abs b]
    nlinarith [sq_nonneg (|a| * ‖y‖ - |b| * ‖x‖)]
  have h2 := key c.re c.im (partialDeriv (w ∘ v.toFun) 1 (g z)) (partialDeriv (w ∘ v.toFun) 0 (g z))
  have h3 := key c.re (-c.im) (partialDeriv (w ∘ v.toFun) 0 (g z))
    (partialDeriv (w ∘ v.toFun) 1 (g z))
  rw [neg_smul, ← sub_eq_add_neg, neg_sq] at h3
  rw [h1, h0]
  have h4 := mul_le_mul_of_nonneg_left (hv.sq_norm_le (g z)) (by positivity :
    0 ≤ 2 * (c.re ^ 2 + c.im ^ 2))
  linarith

end Derivative

/-- **The area in the coordinates** of the embedded part: the integral of a function `k` on the
domain of a map, whose expression in the coordinates is `h`. -/
theorem integral_eq_setIntegral_jacobian (hψ : IsOpenEmbedding fun p : O => ψ p)
    (hh : IsHolomorphic fun p : O => ψ p) (hp : p ∈ O)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {μ : Measure v.carrier} (hμ : IsAreaMeasure v σ μ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {κ : X → V →L[ℝ] ℝ}
    (hκ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ) {B : Set X}
    (hd : ∀ y ∈ B, ∀ a b, σ.toFun y ![a, b] =
      (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y a)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y b) -
        (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y b)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y a))
    {k : v.carrier → ℝ} (hk : Continuous k) {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hkh : ∀ z ∈ chartPart p O, 0 ≤ z 0 → k (ψ ((extChartAt (𝓡∂ 2) p).symm z)) = h z)
    (hk0 : ∀ x, k x ≠ 0 → ∃ z ∈ chartPart p O, 0 ≤ z 0 ∧ ψ ((extChartAt (𝓡∂ 2) p).symm z) = x)
    (h0 : ∀ z, 0 < z 0 → h z ≠ 0 →
      z ∈ chartPart p O ∧ v.toFun (ψ ((extChartAt (𝓡∂ 2) p).symm z)) ∈ B) :
    ∫ x, k x ∂μ = ∫ z in {z | 0 < z 0}, h z *
      jacobian ((κ ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm)
        ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z ∂planeBasis.addHaar := by
  set φ := extChartAt (𝓡∂ 2) p
  have hk2 : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0} ∩ chartPart p O
  have hU : IsOpen U := isOpen_halfPlane.inter (isOpen_chartPart p O.isOpen)
  have hUφ : ∀ z ∈ U, z ∈ φ.target ∧ φ.symm z ∈ O := fun z hz =>
    (mem_chartPart_iff (le_of_lt hz.1)).1 hz.2
  have hD : ∀ z ∈ U, ∃ (c : ℂ) (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v, planeEquiv (D v) = c * planeEquiv v) ∧
        HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (ψ ∘ φ.symm) z D := fun z hz =>
    exists_hasMFDerivAt_comp_symm hh hp (hUφ z hz).1 hz.1 (hUφ z hz).2
  have hα : IsSmoothForm (𝓡∂ 2) (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ.toFun) :=
    (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hv
  rw [hμ.2 k hk, integral_eq_setIntegral_of_null (𝓡∂ 2) _
    (fun c v => hk.continuousOn.smul (hα.continuousInCharts _ c v)) hk2 planeBasis
    hU.measurableSet (g := ψ ∘ φ.symm) (fun z hz => ?_) (fun z hz z' hz' hzz => ?_) fun x => ?_]
  · have h1 : ∀ z ∈ {z | 0 < z 0} \ U, h z * jacobian ((κ ∘ v.toFun) ∘ ψ ∘ φ.symm)
        ((w ∘ v.toFun) ∘ ψ ∘ φ.symm) z = 0 := fun z hz => by
      by_contra h1
      exact hz.2 ⟨hz.1, (h0 z hz.1 (left_ne_zero_of_mul h1)).1⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_halfPlane.measurableSet
      inter_subset_left h1]
    refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
    obtain ⟨c, D, hcD, hgD⟩ := hD z hz
    have h2 := frameSign_smul_apply_comp (𝓡∂ 2) (BorderedRiemannSurface.orientation v.carrier)
      (fun q => k q • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ.toFun q) hk2 planeBasis
      ((ψ ∘ φ.symm) z) D
    rw [formDensity_planeBasis, (det_eq_of_mul hcD).1, abs_of_nonneg (by positivity)] at h2
    rw [hgD.mfderiv]
    refine h2.trans ?_
    show (c.re ^ 2 + c.im ^ 2) * (k (ψ (φ.symm z)) * areaDensity σ v (ψ (φ.symm z))) = _
    rw [hkh z hz.2 (le_of_lt hz.1)]
    rcases eq_or_ne (h z) 0 with h3 | h3
    · rw [h3, zero_mul, mul_zero, zero_mul]
    · rw [jacobian_eq hw hκ ((hv _).mdifferentiableAt (by simp)) (hd _ (h0 z hz.1 h3).2) hcD hgD,
        Function.comp_apply]
      ring
  · obtain ⟨c, D, -, hgD⟩ := hD z hz
    exact hgD.mdifferentiableAt
  · exact φ.symm.injOn (hUφ z hz).1 (hUφ z' hz').1 (congrArg Subtype.val (hψ.injective
      (a₁ := ⟨_, (hUφ z hz).2⟩) (a₂ := ⟨_, (hUφ z' hz').2⟩) hzz))
  · refine measure_mono_null (fun y hy => ?_) (addHaar_wall planeBasis.addHaar)
    by_contra hy0
    obtain ⟨z, hz, hz0, hzy⟩ := hk0 _ fun h1 => hy.2.1 (by rw [h1, zero_smul])
    obtain ⟨h1, h2⟩ := (mem_chartPart_iff hz0).1 hz
    refine hy.2.2 ⟨z, ⟨lt_of_le_of_ne hz0 fun h3 => hy0 ?_, hz⟩, hzy⟩
    have h4 : (𝓡∂ 2).IsBoundaryPoint (φ.symm z) :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target h1)).2 (by
        rw [φ.right_inv h1]
        exact h3.symm)
    have h5 : (𝓡∂ 2).IsBoundaryPoint ((extChartAt (𝓡∂ 2) x).symm y) :=
      hzy ▸ ((contMDiffOn_of_isOpenEmbedding hψ hh).2 _ h2).2 h4
    have h6 := (isBoundaryPoint_iff_extChartAt_apply_zero
      ((extChartAt (𝓡∂ 2) x).map_target hy.1)).1 h5
    rwa [(extChartAt (𝓡∂ 2) x).right_inv hy.1] at h6

end BareCurves
