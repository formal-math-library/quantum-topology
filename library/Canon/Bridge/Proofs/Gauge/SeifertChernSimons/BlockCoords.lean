import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.PantsIntegral
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Other.Proofs.Manifold.ChernSimons
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinates on the Seifert blocks

The pants and the solid tori of Seifert blocks are read in three coordinates with the circle of
length one last: plane coordinates, or polar ones `(r, μ, λ)` with the angle in turns.  Composed
with an orientation preserving map to a manifold they are positive coordinates.

## Main definitions and results

* `Gauge.blockChart`, `Gauge.polarChart`: the coordinates.
* `Gauge.isPositiveFrame_comp`: positivity and bijectivity of the differential.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff Topology

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Gauge

/-- The circle coordinate in turns last, the plane scaled by `s` and moved by `z₀`. -/
def blockChart (s : ℝ) (z₀ : ℂ) (t : Fin 3 → ℝ) : ℝ × ℂ :=
  (2 * Real.pi * t 2, s • planeProj t + z₀)

/-- Polar coordinates on the cylinder, the angle in turns. -/
def polarChart (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * Real.cos (2 * Real.pi * p 1), p 0 * Real.sin (2 * Real.pi * p 1), p 2]

/-- The linear part of the block coordinates. -/
def blockLinear (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ :=
  (((2 * Real.pi) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)).prod (s • planeProj))

theorem hasFDerivAt_blockChart (s : ℝ) (z₀ : ℂ) (t : Fin 3 → ℝ) :
    HasFDerivAt (blockChart s z₀) (blockLinear s) t :=
  ((hasFDerivAt_apply 2 t).const_mul (2 * Real.pi)).prodMk
    ((planeProj.hasFDerivAt.const_smul s).add_const z₀)

theorem contDiff_blockChart (s : ℝ) (z₀ : ℂ) : ContDiff ℝ ∞ (blockChart s z₀) :=
  (contDiff_const.mul (contDiff_apply ℝ ℝ 2)).prodMk
    ((planeProj.contDiff.const_smul s).add contDiff_const)

theorem det_blockLinear (s : ℝ) :
    Manifold3.realComplexBasis.det (fun k => blockLinear s (Canon.coordinateVector k)) =
      2 * Real.pi * s ^ 2 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, blockLinear,
    planeProj, Canon.coordinateVector]
  ring

theorem contDiff_polarChart : ContDiff ℝ ∞ polarChart := by
  have hφ : ContDiff ℝ ∞ fun p : Fin 3 → ℝ => 2 * Real.pi * p 1 :=
    contDiff_const.mul (contDiff_apply ℝ ℝ 1)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  exacts [(contDiff_apply ℝ ℝ 0).mul hφ.cos, (contDiff_apply ℝ ℝ 0).mul hφ.sin,
    contDiff_apply ℝ ℝ 2]

theorem planeProj_polarChart (p : Fin 3 → ℝ) :
    planeProj (polarChart p) = p 0 • Complex.exp ((2 * Real.pi * p 1 : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.smul_re, Complex.exp_ofReal_mul_I_re]
    simp [planeProj, polarChart]
  · rw [Complex.smul_im, Complex.exp_ofReal_mul_I_im]
    simp [planeProj, polarChart]

theorem norm_planeProj_polarChart (p : Fin 3 → ℝ) : ‖planeProj (polarChart p)‖ = |p 0| := by
  rw [planeProj_polarChart, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

theorem polarChart_two (p : Fin 3 → ℝ) : polarChart p 2 = p 2 := by simp [polarChart]

/-- Every point of the cylinder off the axis has polar coordinates. -/
theorem exists_polarChart_eq {t : Fin 3 → ℝ} (ht : planeProj t ≠ 0) :
    ∃ p : Fin 3 → ℝ, 0 < p 0 ∧ polarChart p = t := by
  set z := planeProj t
  refine ⟨![‖z‖, z.arg / (2 * Real.pi), t 2], norm_pos_iff.2 ht, ?_⟩
  have h : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
  have hn := norm_ne_zero_iff.2 ht
  have hre : z.re = t 0 := by simp [z, planeProj]
  have him : z.im = t 1 := by simp [z, planeProj]
  ext i
  fin_cases i
  · simp [polarChart, h, Complex.cos_arg ht, mul_div_cancel₀ _ hn, hre]
  · simp [polarChart, h, Complex.sin_arg, mul_div_cancel₀ _ hn, him]
  · simp [polarChart]

theorem det_polarChart (s : ℝ) {p : Fin 3 → ℝ} :
    Manifold3.realComplexBasis.det
        (fun k => blockLinear s (fderiv ℝ polarChart p (Canon.coordinateVector k))) =
      (2 * Real.pi) ^ 2 * p 0 * s ^ 2 := by
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => 2 * Real.pi * q 1)
      ((2 * Real.pi) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)) p :=
    (hasFDerivAt_apply 1 p).const_mul _
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 0 p
  have hc : HasFDerivAt (fun q => polarChart q 0) _ p := (h0.mul h1.cos).congr_of_eventuallyEq
    (.of_forall fun q => by simp [polarChart])
  have hs : HasFDerivAt (fun q => polarChart q 1) _ p := (h0.mul h1.sin).congr_of_eventuallyEq
    (.of_forall fun q => by simp [polarChart])
  have h2 : HasFDerivAt (fun q => polarChart q 2) _ p :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 p).congr_of_eventuallyEq
      (.of_forall fun q => polarChart_two q)
  have hd : ∀ i v, fderiv ℝ polarChart p v i = fderiv ℝ (fun q => polarChart q i) p v :=
    fun i v => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v)
      ((hasFDerivAt_pi'.1 (contDiff_polarChart.differentiable (by simp) p).hasFDerivAt i).fderiv).symm
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, blockLinear,
    planeProj, Canon.coordinateVector, hd, hc.fderiv, hs.fderiv, h2.fderiv]
  linear_combination ((2 * Real.pi) ^ 2 * p 0 * s ^ 2) *
    Real.sin_sq_add_cos_sq (2 * Real.pi * p 1)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N}

/-- An orientation preserving map composed with coordinates of positive determinant has positive
frames and bijective differential. -/
theorem isPositiveFrame_comp {g : ℝ × ℂ → N} {c : (Fin 3 → ℝ) → ℝ × ℂ} {t : Fin 3 → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g (c t))
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofOther o) g (c t))
    (hc : DifferentiableAt ℝ c t)
    (hdet : 0 < Manifold3.realComplexBasis.det
      (fun k => fderiv ℝ c t (Canon.coordinateVector k))) :
    (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
      Canon.IsPositiveFrame (o.orient (g (c t))) fun k =>
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t (Canon.coordinateVector (Fin.cast h k))) ∧
      Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hdim, hiff⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ g (c t)).1 hpos
  have hchain : ∀ v, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g (c t) (fderiv ℝ c t v) := fun v => by
    rw [mfderiv_comp t hg hc.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have hv : Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex
      (fun i : Fin (finrank ℝ (ℝ × ℂ)) =>
        fderiv ℝ c t (Canon.coordinateVector (Fin.cast Manifold3.finrank_real_prod_complex i))) := by
    rw [Manifold3.stdOrientationRealComplex_eq, Canon.Basis.isPositiveFrame_orientation,
      Basis.det_reindex]
    simpa [comp_def] using hdet
  have hpf : Canon.IsPositiveFrame (o.orient (g (c t))) fun k =>
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t (Canon.coordinateVector (Fin.cast h3 k)) :
        EuclideanSpace ℝ (Fin 3)) :=
    (congrArg (Canon.IsPositiveFrame (o.orient (g (c t)))) (funext fun _ => hchain _)).mpr
      ((hiff _).1 hv)
  refine ⟨⟨h3, hpf⟩, ?_⟩
  obtain ⟨f, -, -, hp⟩ := hpf
  have hli : LinearIndependent ℝ fun k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) =>
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t (Canon.coordinateVector (Fin.cast h3 k)) :
        EuclideanSpace ℝ (Fin 3)) := by
    by_contra hdep
    exact hp.ne' (f.map_linearDependent _ hdep)
  set L : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (show (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (g ∘ c) t).toLinearMap
  have hli' : LinearIndependent ℝ fun k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) =>
      L (Canon.coordinateVector (Fin.cast h3 k)) := hli
  have hsurj : Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hli'.span_eq_top_of_card_eq_finrank'
      (Fintype.card_fin _), Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  have hinj : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h3, finrank_fin_fun])).2 hsurj
  exact ⟨hinj, hsurj⟩

end Gauge

end
