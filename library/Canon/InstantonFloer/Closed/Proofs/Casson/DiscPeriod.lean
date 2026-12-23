/-
The divergence of a two-form near a disc against a parallel function.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerVolume
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.CovariantForms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periods round a disc

On a disc in the plane the integral of a curl is that of its circulation.  In coordinates
`(t, u, v)` of height and disc with negative Jacobian in the frame, as for a positive disc in a
collar and a frame of the opposite orientation, the pairing of `d_A^* b` with a parallel function
is the integral of the exterior derivative of the pulled back two-form; for `ψ β du dv` it is
the increase of `ψ` times the integral of `β`.

## Main results

* `FarTopology.InstantonClosed.Casson.layerJacobian_mul_inner_covAdjoint`: the identity at a
  point.
* `FarTopology.InstantonClosed.Casson.CollarLayers.layerJacobian_disc_neg`: the sign for a collar.
* `FarTopology.InstantonClosed.Casson.integral_inner_covAdjoint_of_area`: the pairing of
  `ψ β du dv`.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace unitInterval
open InstantonFloer.Closed MeasureTheory Metric Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Plane

/-- The circle of radius `r` about the origin, counterclockwise. -/
def discCircle (r θ : ℝ) : E2 :=
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- The circle in the standard basis. -/
theorem discCircle_eq (r θ : ℝ) :
    discCircle r θ = (r * Real.cos θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (r * Real.sin θ) • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [discCircle]

/-- The velocity of the circle is the circle a quarter turn on. -/
theorem hasDerivAt_discCircle (r θ : ℝ) :
    HasDerivAt (discCircle r) (discCircle r (θ + Real.pi / 2)) θ := by
  rw [show discCircle r = _ from funext (discCircle_eq r)]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact (((Real.hasDerivAt_cos θ).const_mul r).smul_const _).add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const _)

/-- The circle is periodic. -/
theorem periodic_discCircle (r : ℝ) : Function.Periodic (discCircle r) (2 * Real.pi) := fun θ => by
  simp [discCircle]

/-- **The formula of Green on a disc.** -/
theorem setIntegral_closedBall_curl {P Q : E2 → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ v in closedBall (0 : E2) r, (fderiv ℝ Q v (EuclideanSpace.single 0 1) -
        fderiv ℝ P v (EuclideanSpace.single 1 1)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (P (discCircle r θ) * discCircle r (θ + Real.pi / 2) 0 +
        Q (discCircle r θ) * discCircle r (θ + Real.pi / 2) 1) := by
  set h : E2 → ℝ := fun v => fderiv ℝ Q v (EuclideanSpace.single 0 1) -
    fderiv ℝ P v (EuclideanSpace.single 1 1) with hh
  set F : ℝ × ℝ → E2 := fun p => discCircle p.1 p.2 with hF
  -- the two primitives of the area density in polar coordinates
  set a : ℝ × ℝ → ℝ := fun p =>
    p.1 * (-Real.sin p.2 * P (F p) + Real.cos p.2 * Q (F p)) with ha
  set b : ℝ × ℝ → ℝ := fun p => -(Real.cos p.2 * P (F p) + Real.sin p.2 * Q (F p)) with hb
  have hFd : ContDiff ℝ 1 F := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [F, discCircle] <;> fun_prop
  have hPF : ContDiff ℝ 1 fun p => P (F p) := hP.comp hFd
  have hQF : ContDiff ℝ 1 fun p => Q (F p) := hQ.comp hFd
  have had : ContDiff ℝ 1 a := by fun_prop
  have hbd : ContDiff ℝ 1 b := by fun_prop
  have hdiv : ∀ p : ℝ × ℝ,
      fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1) = p.1 * h (F p) := by
    intro p
    have hL : ∀ (L : E2 →L[ℝ] ℝ) (v : E2),
        L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) := by
      intro L v
      conv_lhs => rw [show v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1
        from by ext i; fin_cases i <;> simp]
      simp
    have hD : ∀ {G : E2 → ℝ}, ContDiff ℝ 1 G → ∀ {c : ℝ → ℝ × ℝ} {τ : ℝ} {w : E2}, c τ = p →
        HasDerivAt (fun s => F (c s)) w τ → HasDerivAt (fun s => G (F (c s)))
          (w 0 * fderiv ℝ G (F p) (EuclideanSpace.single 0 1) +
            w 1 * fderiv ℝ G (F p) (EuclideanSpace.single 1 1)) τ := by
      intro G hG c τ w hc hw
      rw [← hL]
      exact ((hG.differentiable one_ne_zero (F p)).hasFDerivAt).comp_hasDerivAt_of_eq τ hw
        (by rw [hc])
    have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hF1 : HasDerivAt (fun s => F (s, p.2)) (discCircle 1 p.2) p.1 := by
      simp only [F, discCircle_eq]
      exact (((hasDerivAt_id p.1).mul_const _).smul_const _).add
        (((hasDerivAt_id p.1).mul_const _).smul_const _)
    have hF2 : HasDerivAt (fun s => F (p.1, s)) (discCircle p.1 (p.2 + Real.pi / 2)) p.2 :=
      hasDerivAt_discCircle p.1 p.2
    have da : HasDerivAt (fun s => a (s, p.2)) _ p.1 :=
      (hasDerivAt_id p.1).mul (((hD hP rfl hF1).const_mul (-Real.sin p.2)).add
        ((hD hQ rfl hF1).const_mul (Real.cos p.2)))
    have db : HasDerivAt (fun s => b (p.1, s)) _ p.2 :=
      (((Real.hasDerivAt_cos p.2).mul (hD hP rfl hF2)).add
        ((Real.hasDerivAt_sin p.2).mul (hD hQ rfl hF2))).neg
    rw [((had.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq p.1 h1
        rfl).unique da,
      ((hbd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq p.2 h2
        rfl).unique db]
    simp [h, discCircle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, F]
    linear_combination p.1 *
      (fderiv ℝ Q !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] (EuclideanSpace.single 0 1) -
        fderiv ℝ P !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] (EuclideanSpace.single 1 1)) *
      Real.sin_sq_add_cos_sq p.2
  have hhc : Continuous h :=
    ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * h (F p))
      (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) :=
    (continuous_fst.mul (hhc.comp hFd.continuous)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hgreen := integral2_divergence_prod_of_hasFDerivAt a b (fderiv ℝ a) (fderiv ℝ b)
    0 (-Real.pi) r Real.pi had.continuous.continuousOn hbd.continuous.continuousOn
    (fun x _ => (had.differentiable one_ne_zero x).hasFDerivAt)
    (fun x _ => (hbd.differentiable one_ne_zero x).hasFDerivAt)
    (by simp only [hdiv, uIcc_of_le hr, uIcc_of_le hπ]; exact hint)
  simp only [hdiv] at hgreen
  -- the area in polar coordinates
  set T : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  have hT : ∀ z : ℂ, T z = !₂[z.re, z.im] := fun z => by
    ext i
    fin_cases i <;> simp [T, Complex.orthonormalBasisOneI]
  have hpol : ∫ v in closedBall (0 : E2) r, h v =
      ∫ x in (0 : ℝ)..r, ∫ y in (-Real.pi)..Real.pi, x * h (F (x, y)) := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding,
      ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • (closedBall (0 : E2) r).indicator h (T (Complex.polarCoord.symm p)) =
          (Iic r ×ˢ univ).indicator (fun q : ℝ × ℝ => q.1 * h (F q)) p := by
      intro p hp
      have hn : ‖T (Complex.polarCoord.symm p)‖ = p.1 := by
        rw [T.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      have hTF : T (Complex.polarCoord.symm p) = F p := by
        rw [hT, Complex.polarCoord_symm_apply]
        simp [F, discCircle, -Complex.ofReal_cos, -Complex.ofReal_sin]
      by_cases hpr : p.1 ≤ r
      · rw [indicator_of_mem (by rw [mem_closedBall_zero_iff, hn]; exact hpr),
          indicator_of_mem (show p ∈ Iic r ×ˢ univ from ⟨hpr, mem_univ _⟩), hTF, smul_eq_mul]
      · rw [indicator_of_notMem (fun hm => hpr (by rwa [mem_closedBall_zero_iff, hn] at hm)),
          indicator_of_notMem (fun hm => hpr hm.1), smul_zero]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt,
      setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ), prod_inter_prod,
      inter_univ, Ioi_inter_Iic, Measure.volume_eq_prod, setIntegral_prod _
        (hint.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)),
      intervalIntegral.integral_of_le hr]
    simp only [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo]
  have hper : ∀ x, b (x, Real.pi) = b (x, -Real.pi) := fun x => by simp [b, F, discCircle]
  rw [hpol, hgreen]
  simp only [hper, sub_self, zero_add]
  have h0 : ∀ y, a (0, y) = 0 := fun y => by simp [a]
  simp only [h0, intervalIntegral.integral_zero, sub_zero]
  have hg : Function.Periodic (fun θ => P (discCircle r θ) * discCircle r (θ + Real.pi / 2) 0 +
      Q (discCircle r θ) * discCircle r (θ + Real.pi / 2) 1) (2 * Real.pi) := fun θ => by
    simp only [periodic_discCircle r θ, show θ + 2 * Real.pi + Real.pi / 2 =
      θ + Real.pi / 2 + 2 * Real.pi by ring, periodic_discCircle r (θ + Real.pi / 2)]
  have he := hg.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at he
  rw [← he]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [a, F, discCircle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × E2 → M}

section Pointwise

/-- A two-form with given values on the pairs of the frame. -/
theorem exists_twoForm {c : Fin 3 → M → ℝ} (hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c a)) :
    ∃ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) η ∧
      ∀ a y, η y ![e.toFun (a + 1) y, e.toFun (a + 2) y] = c a y := by
  set u : Fin 3 → Fin 3 → M → ℝ := fun i k => if k = i + 1 then c i else 0 with hu
  set w : Fin 3 → Fin 3 → M → ℝ := fun i k _ => if k = i + 2 then 1 else 0 with hw
  have hus : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (u i k) := fun i k => by
    simp only [hu]
    split_ifs
    exacts [hc i, contMDiff_const]
  set T := fun i => Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
    (Manifold.ofFrame e.isFrame (u i)) (Manifold.ofFrame e.isFrame (w i))
  have hT : ∀ i, Manifold.IsSmoothForm (𝓡 3) (T i) := fun i =>
    Manifold.IsSmoothForm.wedgeOne _ (Manifold.isSmoothForm_ofFrame e.isFrame (hus i))
      (Manifold.isSmoothForm_ofFrame e.isFrame fun k => contMDiff_const)
  refine ⟨T 0 + T 1 + T 2, ((hT 0).add (hT 1)).add (hT 2), fun a y => ?_⟩
  change T 0 y _ + T 1 y _ + T 2 y _ = _
  simp only [T, Manifold.wedgeOne_apply_one, Manifold.ofFrame_apply_frame]
  fin_cases a <;> simp [hu, hw]

/-- **The divergence in coordinates**: the exterior derivative of the pulled back two-form. -/
theorem layerJacobian_mul_frameDiv (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    {c : Fin 3 → M → ℝ} (hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c a)) (t : ℝ × E2) :
    layerJacobian e φ t * frameDiv e c (φ t) =
      fderiv ℝ (fun s => ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a * c a (φ s)) t
          (layerVec 0) -
        fderiv ℝ (fun s => ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a * c a (φ s)) t
          (layerVec 1) +
        fderiv ℝ (fun s => ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a * c a (φ s)) t
          (layerVec 2) := by
  obtain ⟨η, hη, hval⟩ := exists_twoForm (e := e) hc
  set β : (ℝ × E2) → (ℝ × E2) [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, ℝ × E2) (𝓡 3) φ η with hβ
  have hβv : ∀ s v w, β s ![v, w] = ∑ a, layerMinor e φ s v w a * c a (φ s) := fun s v w => by
    have h : β s ![v, w] = η (φ s) ![mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ s v,
        mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ s w] := by
      rw [hβ]
      exact congrArg (η (φ s)) (funext fun k => by fin_cases k <;> rfl)
    rw [h, twoForm_eq_sum_minor (e := e)]
    exact Finset.sum_congr rfl fun a _ => by rw [hval, smul_eq_mul]; rfl
  have hd : DifferentiableAt ℝ β t :=
    (((Manifold.isSmoothForm_self_iff β).1 (hη.pullback hφ)).differentiable (by simp)) t
  have hleft : Manifold.extDeriv (𝓡 3) η (φ t)
      (fun i => mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ t (layerVec i)) =
      layerJacobian e φ t * frameDiv e c (φ t) := by
    have htop : frameDiv e c (φ t) = Manifold.extDeriv (𝓡 3) η (φ t)
        ![e.toFun 0 (φ t), e.toFun 1 (φ t), e.toFun 2 (φ t)] := by
      rw [extDeriv_twoForm_frame e hη]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [funext (hval a), hval, smul_eq_mul]
    set bx := e.isFrame.toBasisAt (mem_univ (φ t))
    have hk := (Manifold.extDeriv (𝓡 3) η (φ t)).toAlternatingMap.eq_smul_basis_det bx
    have hbx : (bx : Fin 3 → TangentSpace (𝓡 3) (φ t)) =
        ![e.toFun 0 (φ t), e.toFun 1 (φ t), e.toFun 2 (φ t)] :=
      funext fun i => by fin_cases i <;> exact e.isFrame.toBasisAt_coe _ _
    have hdet : bx.det (fun i => mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ t (layerVec i)) =
        layerJacobian e φ t := by
      rw [Module.Basis.det_apply]
      refine congrArg Matrix.det (Matrix.ext fun a i => ?_)
      rw [Module.Basis.toMatrix_apply]
      exact (e.isFrame.coeff_apply_of_mem (mem_univ (φ t)) (fun _ => _) a).symm
    rw [htop, ← hdet, ← hbx]
    refine (congrArg (fun f : TangentSpace (𝓡 3) (φ t) [⋀^Fin 3]→ₗ[ℝ] ℝ =>
      f fun i => mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ t (layerVec i)) hk).trans ?_
    simp [mul_comm]
  rw [← hleft, show Manifold.extDeriv (𝓡 3) η (φ t)
    (fun i => mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ t (layerVec i)) = _root_.extDeriv β t layerVec by
      rw [← Manifold.extDeriv_self, hβ, Manifold.extDeriv_pullback hη hφ]; rfl,
    _root_.extDeriv_apply hd, Fin.sum_univ_three]
  have hr : ∀ i : Fin 3, (fun s => β s (i.removeNth layerVec)) =
      fun s => β s (![![layerVec 1, layerVec 2], ![layerVec 0, layerVec 2],
        ![layerVec 0, layerVec 1]] i) := fun i => by
    funext s
    refine congrArg (β s) (funext fun k => ?_)
    fin_cases i <;> fin_cases k <;> rfl
  simp only [hr, ← hβv]
  simp [sub_eq_add_neg]

variable {A b : Form M} {γ : M → ℍ[ℝ]}

/-- **The pairing with a parallel function at a point.** -/
theorem layerJacobian_mul_inner_covAdjoint (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (t : ℝ × E2)
    (hpar : ∀ a, covDeriv e A γ a (φ t) = 0) :
    layerJacobian e φ t * ⟪γ (φ t), covAdjoint e A b (φ t)⟫ =
      -(fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s)⟫) t (layerVec 0) -
        fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a • b a (φ s)⟫) t (layerVec 1) +
        fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a • b a (φ s)⟫) t (layerVec 2)) := by
  have hdiv : ⟪γ (φ t), covAdjoint e A b (φ t)⟫ =
      -frameDiv e (fun a y => ⟪γ y, b a y⟫) (φ t) := by
    rw [covAdjoint, inner_neg_right, inner_sum, frameDiv]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [frameDeriv_inner e a ((hA a).2 _) ((hγ _).mdifferentiableAt (by simp))
      ((hb a _).mdifferentiableAt (by simp)), hpar a, inner_zero_left, zero_add]
    simp [covDeriv, inner_add_right, real_inner_smul_right]
    ring
  rw [hdiv, mul_neg, layerJacobian_mul_frameDiv hφ (fun a => contMDiff_inner hγ (hb a))]
  simp only [inner_sum, real_inner_smul_right]

end Pointwise

section Volume

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The integrals in coordinates** over a compact set of them. -/
theorem setIntegral_image_eq_of_isCompact (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    {K : Set (ℝ × E2)} (hK : IsCompact K) (hinj : InjOn φ K) {g : M → ℝ}
    (hg : ContinuousOn g (φ '' K)) :
    ∫ x in φ '' K, g x ∂Manifold.frameVolume e.toFun =
      ∫ t in K, |layerJacobian e φ t| * g (φ t) := by
  obtain ⟨T, hTv, hT⟩ := exists_coordEquiv
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hgi : IntegrableOn g (φ '' K) (Manifold.frameVolume e.toFun) :=
    hg.integrableOn_compact (hK.image hφ.continuous)
  have hJ : Continuous fun t => layerJacobian e φ t := Continuous.matrix_det
    (continuous_matrix fun a i => (contDiff_layerCoeff hφ (layerVec i) a).continuous)
  have hdi : IntegrableOn (fun t => |layerJacobian e φ t| * g (φ t)) K :=
    ((continuous_abs.comp hJ).continuousOn.mul
      (hg.comp hφ.continuous.continuousOn (mapsTo_image φ K))).integrableOn_compact hK
  obtain ⟨s, hs⟩ := (hK.image hφ.continuous).elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (fun x => (chartAt _ x).open_source) (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩)
  suffices H : ∀ W ⊆ K, MeasurableSet W →
      φ '' W ⊆ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) x).source →
      ∫ x in φ '' W, g x ∂Manifold.frameVolume e.toFun =
        ∫ t in W, |layerJacobian e φ t| * g (φ t) from H K subset_rfl hK.measurableSet hs
  clear hs
  classical
  induction s using Finset.induction with
  | empty =>
    intro W _ _ hW
    have : W = ∅ := by simpa using hW
    simp [this]
  | insert x s _ ih =>
    intro W hWK hWm hW
    set V := (chartAt (EuclideanSpace ℝ (Fin 3)) x).source
    have hV : MeasurableSet (φ ⁻¹' V) :=
      hφ.continuous.measurable (chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.measurableSet
    have hdisj : Disjoint (φ '' (W ∩ φ ⁻¹' V)) (φ '' (W \ φ ⁻¹' V)) := by
      rw [image_inter_preimage, image_sdiff_preimage]
      exact disjoint_sdiff_right.mono_left inter_subset_right
    have h₂ : φ '' (W \ φ ⁻¹' V) ⊆ ⋃ y ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) y).source := by
      rw [image_sdiff_preimage, sdiff_subset_iff]
      simpa [Finset.set_biUnion_insert] using hW
    rw [← inter_union_sdiff W (φ ⁻¹' V), image_union,
      setIntegral_union hdisj ((hWm.diff hV).image_of_continuousOn_injOn hφ.continuous.continuousOn
          (hinj.mono (sdiff_subset.trans hWK)))
        (hgi.mono_set (image_mono (inter_subset_left.trans hWK)))
        (hgi.mono_set (image_mono (sdiff_subset.trans hWK))),
      setIntegral_union disjoint_sdiff_inter.symm (hWm.diff hV)
        (hdi.mono_set (inter_subset_left.trans hWK)) (hdi.mono_set (sdiff_subset.trans hWK)),
      ih _ (sdiff_subset.trans hWK) (hWm.diff hV) h₂]
    congr 1
    exact setIntegral_image_eq T hT hφ hTv (hWm.inter hV)
      (hinj.mono (inter_subset_left.trans hWK)) (x₀ := x) (by rintro _ ⟨q, hq, rfl⟩; exact hq.2)
      (hgi.mono_set (image_mono (inter_subset_left.trans hWK))).aestronglyMeasurable

/-- The open box of heights and disc is almost all of the closed one. -/
theorem box_ae_eq (a₀ a₁ r : ℝ) :
    (Icc a₀ a₁ ×ˢ closedBall (0 : E2) r : Set (ℝ × E2)) =ᵐ[volume]
      (Ioo a₀ a₁ ×ˢ ball (0 : E2) r : Set (ℝ × E2)) := by
  rw [Measure.volume_eq_prod]
  refine Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm ?_
  refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
    measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top (x := (0 : E2))).ne).symm
  rw [← ball_union_sphere]
  exact (measure_union_le _ _).trans (by rw [Measure.addHaar_sphere, add_zero])

variable {A b : Form M} {γ : M → ℍ[ℝ]} {a₀ a₁ r : ℝ}

/-- The pairing as an integral over the coordinates, of a function which is the divergence on
the open box and zero off the closed one. -/
theorem integral_inner_covAdjoint_box (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ)
    (hinj : InjOn φ (Icc a₀ a₁ ×ˢ closedBall 0 r))
    (hJ : ∀ t ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r, layerJacobian e φ t < 0)
    (hpar : ∀ t ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r, ∀ a, covDeriv e A γ a (φ t) = 0)
    {F : M → ℍ[ℝ]} (hF : Continuous F)
    (heq : ∀ t ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r, F (φ t) = covAdjoint e A b (φ t))
    (hsupp : ∀ x ∉ φ '' (Icc a₀ a₁ ×ˢ closedBall 0 r), F x = 0) :
    ∫ x, ⟪γ x, F x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ t in Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
        (fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s)⟫) t (layerVec 0) -
        fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a • b a (φ s)⟫) t (layerVec 1) +
        fderiv ℝ (fun s => ⟪γ (φ s),
            ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a • b a (φ s)⟫) t (layerVec 2)) := by
  have hc : Continuous fun x => ⟪γ x, F x⟫ := hγ.continuous.inner hF
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := φ '' (Icc a₀ a₁ ×ˢ closedBall 0 r)) (fun x hx => by rw [hsupp x hx, inner_zero_right]),
    setIntegral_image_eq_of_isCompact hφ (isCompact_Icc.prod (isCompact_closedBall _ _)) hinj
      hc.continuousOn,
    setIntegral_congr_set (box_ae_eq a₀ a₁ r)]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_ball) fun t ht => ?_
  have ht' : t ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r :=
    prod_mono Ioo_subset_Icc_self ball_subset_closedBall ht
  rw [heq t ht, abs_of_neg (hJ t ht'), neg_mul,
    layerJacobian_mul_inner_covAdjoint hφ hA hb hγ t (hpar t ht'), neg_neg]

end Volume

section Periods

variable {A b : Form M} {γ : M → ℍ[ℝ]} {a₀ a₁ r : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The pairing of `ψ β du dv`**: the increase of `ψ` times the integral of `β`, for a
function which is the divergence on the open box and zero off the closed one. -/
theorem integral_inner_covAdjoint_of_area (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (ha : a₀ ≤ a₁)
    (hinj : InjOn φ (Icc a₀ a₁ ×ˢ closedBall 0 r))
    (hJ : ∀ t ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r, layerJacobian e φ t < 0)
    (hpar : ∀ t ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r, ∀ a, covDeriv e A γ a (φ t) = 0)
    {F : M → ℍ[ℝ]} (hF : Continuous F)
    (heq : ∀ t ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r, F (φ t) = covAdjoint e A b (φ t))
    (hsupp : ∀ x ∉ φ '' (Icc a₀ a₁ ×ˢ closedBall 0 r), F x = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {β : E2 → ℝ}
    (h12 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ⟪γ (φ s), ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s)⟫ = ψ s.1 * β s.2)
    (h01 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a • b a (φ s) = 0)
    (h02 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a • b a (φ s) = 0) :
    ∫ x, ⟪γ x, F x⟫ ∂Manifold.frameVolume e.toFun =
      (ψ a₁ - ψ a₀) * ∫ v in closedBall (0 : E2) r, β v := by
  rw [integral_inner_covAdjoint_box hφ hA hb hγ hinj hJ hpar hF heq hsupp,
    setIntegral_congr_fun (g := fun s => deriv ψ s.1 * β s.2)
      (measurableSet_Ioo.prod measurableSet_ball) fun s hs => ?_, Measure.volume_eq_prod,
    setIntegral_prod_mul (deriv ψ) β, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hψ.differentiable one_ne_zero x)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _),
    setIntegral_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top (x := (0 : E2))).ne)]
  · rw [← ball_union_sphere]
    exact (measure_union_le _ _).trans (by rw [Measure.addHaar_sphere, add_zero])
  · have hU : Ioo a₀ a₁ ×ˢ ball (0 : E2) r ∈ 𝓝 s := (isOpen_Ioo.prod isOpen_ball).mem_nhds hs
    have e12 : (fun s => ⟪γ (φ s),
        ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s)⟫) =ᶠ[𝓝 s]
        fun q => ψ q.1 * β q.2 := mem_of_superset hU fun q hq => h12 q hq
    have e01 : (fun s => ⟪γ (φ s),
        ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a • b a (φ s)⟫) =ᶠ[𝓝 s]
        fun _ => (0 : ℝ) := mem_of_superset hU fun q hq => by simp [h01 q hq]
    have e02 : (fun s => ⟪γ (φ s),
        ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a • b a (φ s)⟫) =ᶠ[𝓝 s]
        fun _ => (0 : ℝ) := mem_of_superset hU fun q hq => by simp [h02 q hq]
    have hd : DifferentiableAt ℝ (fun q : ℝ × E2 => ψ q.1 * β q.2) s := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ e12.symm
      exact ((contMDiff_iff_contDiff.1 (hγ.comp hφ)).inner ℝ (ContDiff.sum fun a _ =>
        (((contDiff_layerCoeff hφ _ _).mul (contDiff_layerCoeff hφ _ _)).sub
          ((contDiff_layerCoeff hφ _ _).mul (contDiff_layerCoeff hφ _ _))).smul
            (contMDiff_iff_contDiff.1 ((hb a).comp hφ)))).differentiable (by simp) s
    rw [e12.fderiv_eq, e01.fderiv_eq, e02.fderiv_eq]
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq s.1 (f := fun τ => (τ, s.2))
      ((hasDerivAt_id s.1).prodMk (hasDerivAt_const s.1 s.2)) rfl
    rw [show fderiv ℝ (fun q : ℝ × E2 => ψ q.1 * β q.2) s (layerVec 0) = deriv ψ s.1 * β s.2 from
      h.unique ((hψ.differentiable one_ne_zero s.1).hasDerivAt.mul_const (β s.2))]
    simp

end Periods

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)

/-- **The sign of the disc in a collar**: negative in a frame of the opposite orientation. -/
theorem layerJacobian_disc_neg (e : OrientedFrame (-o)) (t : ℝ × E2) :
    layerJacobian e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) t < 0 := by
  let P₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 ℝ).comp
    (Canon.planeLineSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] E2 × ℝ)
  let P₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E2 ℝ).comp
    (Canon.planeLineSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] E2 × ℝ)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × E2 := P₂.prod P₁
  obtain ⟨x, hx⟩ : ∃ x, L x = t := ⟨Canon.planeLineSplit.symm (t.2, t.1), by simp [L, P₁, P₂]⟩
  subst hx
  set φ : ℝ × E2 → M := fun s => C.collar (C.disc s.2, s.1)
  have hφ : MDifferentiableAt 𝓘(ℝ, ℝ × E2) (𝓡 3) φ (L x) :=
    ((C.isLocalDiffeomorph.mdifferentiable (by simp) _).comp (L x)
      (((C.isLocalDiffeomorph_disc.mdifferentiable (by simp) _).comp (L x)
        differentiableAt_snd.mdifferentiableAt).prodMk differentiableAt_fst.mdifferentiableAt))
  have hD : HasMFDerivAt (𝓡 3) (𝓡 3) (C.collar ∘ fun w => (C.disc (P₁ w), P₂ w)) x
      ((Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.collar (C.disc (P₁ x), P₂ x)).comp
        (((Canon.differential (𝓡 2) (𝓡 2) C.disc (P₁ x)).comp P₁).prod P₂)) :=
    (C.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt.comp x
      (((C.isLocalDiffeomorph_disc.mdifferentiable (by simp) _).hasMFDerivAt.comp x
        P₁.hasFDerivAt.hasMFDerivAt).prodMk P₂.hasFDerivAt.hasMFDerivAt)
  have hpres := (Canon.preservesOrientation_planeLineSplit.comp
      (Canon.PreservesOrientation.prodMap (C.preservesOrientation_disc (P₁ x))
        (Canon.preservesOrientation_id Canon.realOrientation))).comp
      (C.preservesOrientation (C.disc (P₁ x), P₂ x))
  set b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  obtain ⟨h, hpos⟩ := hpres
  have hv := (hpos b).1 (Canon.isPositiveFrame_orientation_self b)
  set bx := (e.isFrame.toBasisAt (mem_univ (φ (L x)))).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have ho : o.toOther.orient (φ (L x)) = -bx.orientation :=
    (neg_neg _).symm.trans (congrArg Neg.neg (e.positive (φ (L x))).symm)
  have hv' : Canon.IsPositiveFrame (-bx.orientation) _ := ho ▸ hv
  have hneg := (Canon.isPositiveFrame_neg_rayOfNeZero
    (E := TangentSpace (𝓡 3) (φ (L x))) _).1 hv'
  have hkey : layerJacobian e φ (L x) = bx.det fun i =>
      mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) φ (L x) (L (b i)) := by
    have hperm : ∀ j : Fin 3, L (EuclideanSpace.single j 1) = layerVec (j + 1) := fun j => by
      refine Prod.ext ?_ ?_
      · fin_cases j <;> simp [L, P₂, Canon.planeLineSplit, layerVec]
      · ext i
        fin_cases j <;> fin_cases i <;> simp [L, P₁, Canon.planeLineSplit, layerVec]
    simp only [bx, b, Module.Basis.det_reindex, Function.comp_def, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, hperm]
    rw [Module.Basis.det_apply, layerJacobian]
    refine Eq.trans (b := (Matrix.of fun a i : Fin 3 =>
      layerCoeff e φ (L x) (layerVec (i + 1)) a).det) ?_
        (congrArg Matrix.det (Matrix.ext fun a i => ?_))
    swap
    · rw [Module.Basis.toMatrix_apply]
      exact e.isFrame.coeff_apply_of_mem (mem_univ (φ (L x))) (fun _ => _) a
    simp only [Matrix.det_fin_three, Matrix.of_apply, layerCoeff,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    ring
  rw [hkey]
  refine lt_of_eq_of_lt (congrArg bx.det (funext fun i => ?_)) hneg
  have hc := (hφ.hasMFDerivAt.comp x L.hasFDerivAt.hasMFDerivAt).mfderiv
  exact (congrFun (congrArg DFunLike.coe (hc.symm.trans hD.mfderiv)) (b i))

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
