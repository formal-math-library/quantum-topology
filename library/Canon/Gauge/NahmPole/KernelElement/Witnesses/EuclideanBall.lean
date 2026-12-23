/-
The Euclidean metric of the closed four-ball.
-/
import Canon.Gauge.NahmPole.EdgeSobolev.Witnesses.Ball
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Gauge.NahmPole.Covariance.Divergence
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The Euclidean metric of the closed four-ball

The metric pulled back by the inclusion into `ℝ⁴`, on which explicit solutions of the linearised
equations are tested.

## Main definitions

* `KapustinWitten.BallModel.euclideanMetric`: the Euclidean metric of the closed four-ball.
* `KapustinWitten.BallModel.ambientDeriv`: the components in a chart of the differentials of the
  four ambient coordinates; they are closed and coclosed one-forms.
-/

open Set Bundle Filter Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

/-- The differential of the inclusion of the ball. -/
def valDeriv (x : Ball) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Manifold.ClosedBall.val : Ball → EuclideanSpace ℝ (Fin 4)) x

theorem bijective_valDeriv (x : Ball) : Function.Bijective (valDeriv x) :=
  Manifold.ClosedBall.bijective_mfderiv_val x

/-- The inner product pulled back by the inclusion. -/
def innerForm (x : Ball) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (valDeriv x) (valDeriv x)

theorem innerForm_apply (x : Ball) (v w : EuclideanSpace ℝ (Fin 4)) :
    innerForm x v w = ⟪valDeriv x v, valDeriv x w⟫ :=
  rfl

theorem isVonNBounded_innerForm (x : Ball) :
    Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin 4) | innerForm x v v < 1} := by
  obtain ⟨K, hK, hanti⟩ := (valDeriv x).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (bijective_valDeriv x).1)
  refine (NormedSpace.isVonNBounded_closedBall ℝ _ (K : ℝ)).subset fun v hv => ?_
  have h1 : ‖valDeriv x v‖ < 1 := by
    have : ‖valDeriv x v‖ ^ 2 < 1 := by
      simpa [innerForm_apply] using hv
    nlinarith [norm_nonneg (valDeriv x v)]
  have h2 := hanti.le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h2
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h2.trans (by
    calc (K : ℝ) * ‖valDeriv x v‖ ≤ K * 1 := mul_le_mul_of_nonneg_left h1.le K.2
      _ = K := mul_one _)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled back inner product is smooth. -/
theorem contMDiff_innerForm :
    ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun y : Ball => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun x : Ball => TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x →L[ℝ] ℝ)
        y (innerForm y)) := by
  intro x₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4)) x₀ with he
  have hx : x₀ ∈ (chartAt (EuclideanHalfSpace 4) x₀).source := mem_chart_source _ x₀
  rw [Trivialization.contMDiffAt_section_iff
    (trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (fun x : Ball => TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x →L[ℝ] ℝ) x₀)
    (by simp [hom_trivializationAt_baseSet])]
  set T := inTangentCoordinates (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) id
    (Manifold.ClosedBall.val : Ball → EuclideanSpace ℝ (Fin 4)) valDeriv x₀ with hT
  have hTs : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      T x₀ := ContMDiffAt.mfderiv_const (Manifold.ClosedBall.contMDiff_val x₀) (by simp)
  have hB : ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      ((innerSL ℝ).bilinearComp A A :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
    refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
    change ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => ⟪A v, A w⟫
    exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)
  refine (hB.contMDiff.contMDiffAt.comp x₀ hTs).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanHalfSpace 4) x₀).open_source.mem_nhds hx] with z hz
  have hTz : ∀ v, T z v = valDeriv z (e.symmL ℝ z v) := fun v => by
    simp [T, inTangentCoordinates, ContinuousLinearMap.inCoordinates, ← he]
    rfl
  have hz' : z ∈ e.baseSet := hz
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hz, ← he, innerForm_apply, hTz,
    Function.comp_apply, ContinuousLinearMap.bilinearComp_apply]

/-- The Euclidean metric of the closed four-ball. -/
def euclideanMetric : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : Ball => TangentSpace (𝓡∂ 4) x) where
  inner x := innerForm x
  symm x v w := (real_inner_comm _ _ : ⟪valDeriv x v, valDeriv x w⟫ = ⟪valDeriv x w, valDeriv x v⟫)
  pos x v hv := by
    change 0 < ⟪valDeriv x v, valDeriv x v⟫
    exact real_inner_self_pos.2 fun h => hv ((bijective_valDeriv x).1 (h.trans (map_zero _).symm))
  isVonNBounded x := isVonNBounded_innerForm x
  contMDiff := contMDiff_innerForm

/-- The ambient coordinates of a point in terms of its coordinates in a chart. -/
def ambient (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)) (z : Coord) : Coord :=
  EuclideanSpace.equiv (Fin 4) ℝ (param φ z).val

/-- The components of `dx^k` in a chart. -/
def ambientDeriv (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ k => valDeriv (param φ z) (frame φ z μ) k

theorem contDiffOn_ambient {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) : ContDiffOn ℝ ∞ (ambient φ) (domain φ) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).contDiff.comp_contDiffOn
    (contMDiffOn_iff_contDiffOn.1
      (Manifold.ClosedBall.contMDiff_val.comp_contMDiffOn (contMDiffOn_param hφ)))

theorem ambientDeriv_eq {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) {z : Coord} (hz : z ∈ domain φ)
    (μ k : Fin 4) :
    ambientDeriv φ z μ k = fderivWithin ℝ (ambient φ) (domain φ) z (Pi.single μ 1) k := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) (domain φ) z :=
    (uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin z
    ((Manifold.ClosedBall.contMDiff_val (param φ z)).mdifferentiableAt (by simp))
    ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_eq_fderivWithin] at h1
  rw [show ambient φ = (EuclideanSpace.equiv (Fin 4) ℝ) ∘ (Manifold.ClosedBall.val ∘ param φ)
    from rfl, (EuclideanSpace.equiv (Fin 4) ℝ).comp_fderivWithin (uniqueDiffOn_domain φ z hz), h1]
  rfl

/-- The Gram matrix of the Euclidean metric in a chart. -/
theorem gram_euclideanMetric (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)) (z : Coord) :
    gram euclideanMetric φ z = ambientDeriv φ z * (ambientDeriv φ z)ᵀ := by
  ext μ ν
  change ⟪valDeriv (param φ z) (frame φ z μ), valDeriv (param φ z) (frame φ z ν)⟫ = _
  simp [PiLp.inner_apply, Matrix.mul_apply, ambientDeriv, mul_comm]

theorem det_ambientDeriv_ne_zero {o : Manifold.Orientation (𝓡∂ 4) Ball}
    {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {z : Coord}
    (hz : z ∈ domain φ) : (ambientDeriv φ z).det ≠ 0 := fun h => by
  have h' := (posDef_gram euclideanMetric hφ hz).det_pos
  rw [gram_euclideanMetric, det_mul, det_transpose, h, mul_zero] at h'
  exact lt_irrefl _ h'

/-- In the interior the components are partial derivatives of the ambient coordinates. -/
theorem ambientDeriv_eventuallyEq {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) {z : Coord} (hz : z ∈ domain φ)
    (hy : 0 < z 3) : ambientDeriv φ =ᶠ[𝓝 z] jacobianOf (ambient φ) := by
  filter_upwards [(isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩] with w hw
  ext μ k
  rw [ambientDeriv_eq hφ hw.1, fderivWithin_of_mem_nhds
    (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hw) inter_subset_left)]
  rfl

/-- The differentials of the ambient coordinates are closed and coclosed for the Euclidean
metric. -/
theorem ambientDeriv_closed_coclosed {o : Manifold.Orientation (𝓡∂ 4) Ball}
    {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {z : Coord}
    (hz : z ∈ domain φ) (hy : 0 < z 3) (μ ν k : Fin 4) :
    fderiv ℝ (fun w => ambientDeriv φ w ν k) z (Pi.single μ 1) =
        fderiv ℝ (fun w => ambientDeriv φ w μ k) z (Pi.single ν 1) ∧
      ∑ n, divCoeff (gram euclideanMetric φ) (domain φ) z n * ambientDeriv φ z n 0 +
        ∑ m, ∑ n, (gram euclideanMetric φ z)⁻¹ m n *
          fderiv ℝ (fun w => ambientDeriv φ w n 0) z (Pi.single m 1) = 0 := by
  have hev := ambientDeriv_eventuallyEq hφ.1 hz hy
  have hdom : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩) inter_subset_left
  have hΦ : ContDiffAt ℝ 2 (ambient φ) z :=
    ((contDiffOn_ambient hφ.1).contDiffAt hdom).of_le (by norm_cast)
  have hd : ∀ a b m, fderiv ℝ (fun w => ambientDeriv φ w a b) z (Pi.single m 1) =
      hessianOf (ambient φ) z m a b := fun a b m => by
    have he : (fun w => ambientDeriv φ w a b) =ᶠ[𝓝 z] fun w => jacobianOf (ambient φ) w a b :=
      hev.mono fun w hw => congrFun (congrFun hw a) b
    rw [hessianOf, he.fderiv_eq]
  refine ⟨by rw [hd, hd, hessianOf_symm hΦ], ?_⟩
  have hne := det_ambientDeriv_ne_zero hφ hz
  set ε : ℝ := if 0 < (ambientDeriv φ z).det then 1 else -1 with hε
  set v : Fin 4 → ℝ := ![1, 1, 1, ε] with hv
  let D : Coord →L[ℝ] Coord :=
    ContinuousLinearMap.pi fun l => v l • ContinuousLinearMap.proj l
  have hdet : 0 < (jacobianOf (D ∘ ambient φ) z).det ∧ ∀ᶠ w in 𝓝 z,
      jacobianOf (D ∘ ambient φ) w = ambientDeriv φ w * Matrix.diagonal v := by
    have he : ∀ᶠ w in 𝓝 z, jacobianOf (D ∘ ambient φ) w =
        ambientDeriv φ w * Matrix.diagonal v := by
      filter_upwards [hev, (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩] with w hw hw'
      have hwd : DifferentiableAt ℝ (ambient φ) w :=
        ((contDiffOn_ambient hφ.1).contDiffAt (mem_of_superset
          ((isOpen_domain_inter_pos φ).mem_nhds hw') inter_subset_left)).differentiableAt (by simp)
      ext a b
      rw [hw, Matrix.mul_diagonal, jacobianOf,
        (D.hasFDerivAt.comp w hwd.hasFDerivAt).fderiv]
      simp [D, jacobianOf, mul_comm]
    refine ⟨?_, he⟩
    rw [he.self_of_nhds, det_mul, det_diagonal, Fin.prod_univ_four]
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, hε]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) hne
  obtain ⟨hpos, he⟩ := hdet
  have hvv : Matrix.diagonal v * (Matrix.diagonal v)ᵀ = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    fin_cases l <;> simp [hv, hε]
    split_ifs <;> norm_num
  have h := divCoeff_pull (g := gram euclideanMetric φ) (g' := fun _ => 1) (s' := univ)
    (Φ := D ∘ ambient φ) hdom univ_mem (D.contDiff.contDiffAt.comp z hΦ) hpos
    (fun _ _ => differentiableAt_const _) (by simp) (he.mono fun w hw => by
      rw [hw, transpose_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal v),
        hvv, Matrix.one_mul, gram_euclideanMetric]) 0
  have h1 : ∀ a m, hessianOf (D ∘ ambient φ) z m a 0 =
      fderiv ℝ (fun w => ambientDeriv φ w a 0) z (Pi.single m 1) := fun a m => by
    rw [hessianOf, Filter.EventuallyEq.fderiv_eq (f₁ := fun w => jacobianOf (D ∘ ambient φ) w a 0)
      (f := fun w => ambientDeriv φ w a 0) (he.mono fun w hw => by
        simp [hw, Matrix.mul_diagonal, hv])]
  simp only [he.self_of_nhds, Matrix.mul_diagonal, hv, Matrix.cons_val_zero, mul_one, h1] at h
  rw [h]
  simp [divCoeff]

end KapustinWitten.BallModel

end
