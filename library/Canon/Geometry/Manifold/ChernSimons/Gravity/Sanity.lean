import Canon.Geometry.Manifold.ChernSimons.Gravity
import Canon.Geometry.Manifold.ChernSimons.Gravity.Witnesses.SolidTorus
import Canon.Geometry.Manifold.ChernSimons.Perturbative.Sanity
import Canon.Lemmas.ComplementaryLemmas.Manifold.RiemannianVolume
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature

/-!
# Tests of three-dimensional gravity and its relation to Chern–Simons theory

* The metric that a vielbein induces on the boundary of a filling.
* The gravity action of the manifolds of constant curvature.
* `ComplementaryLemmas.GravitySanity.exp_chernSimonsAction_flatField`: on a flat metric the weight of the
  Chern–Simons path integral is the weight of the gravity path integral.
* `ComplementaryLemmas.GravitySanity.exists_wave_functions_eq`: the two wave functions on the solid torus.
* The action of a spinless particle on the mass shell and its invariance under rotations.
-/

namespace ComplementaryLemmas.GravitySanity

noncomputable section

open MeasureTheory Complex Set Matrix ChernSimons SolidTorusFilling EuclideanGravity
open scoped Manifold ContDiff Real Topology

/-- The smooth Riemannian metrics on the surface `S`. -/
abbrev SurfaceMetric (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] : Type _ :=
  Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : S → Type _)

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

section Metric

variable (F : Filling S N) (A : GaugeField ι N)

/-- The metric induced by a vielbein gives no tangent vector a negative square. -/
theorem inducedMetric_self_nonneg (ε : ℝ) (x : S) (u : TangentSpace (𝓡 2) x) :
    0 ≤ F.inducedMetric A ε x u u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- For a compact real form, where `Tr(T_a T_a) = -1` for every generator, the metric induced by the
vielbein is `-Tr(e(u) e(v))`. -/
theorem inducedMetric_eq_neg_form (tr : GaugeTrace 𝔤 ι)
    (htr : ∀ a, tr.form (tr.basis a) (tr.basis a) = -1) (ε : ℝ) (x : S)
    (u v : TangentSpace (𝓡 2) x) :
    let e (w : EuclideanSpace ℝ (Fin 2)) : 𝔤 := ∑ a, A.im (F.collar (x, ε))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε)
        ((w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) a • tr.basis a
    F.inducedMetric A ε x u v = -tr.form (e u) (e v) := by
  classical
  have h (a b : ι) : tr.form (tr.basis a) (tr.basis b) = if a = b then -1 else 0 := by
    split_ifs with hab
    · exact hab ▸ htr a
    · exact tr.isOrthonormal.2 hab
  simp only [Filling.inducedMetric, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h,
    smul_eq_mul, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [IsManifold (𝓡 2) ∞ S]

/-- A gauge field induces the metric that the Riemannian metric with the orthonormal coframe `e`
induces. -/
theorem inducesMetric_iff {g : Metric N}
    (hg : ∀ y v w, g.inner y v w = ∑ a, A.im y v a * A.im y w a) (h : SurfaceMetric S) :
    F.InducesMetric h A ↔ EuclideanGravity.InducesMetric F h g := by
  simp only [Filling.InducesMetric, Filling.inducedMetric, ← hg]
  rfl

/-- The induced metric on the boundary is unique. -/
theorem inner_eq_of_inducesMetric {h h' : SurfaceMetric S} (H : F.InducesMetric h A)
    (H' : F.InducesMetric h' A) (x : S) (u v : TangentSpace (𝓡 2) x) :
    h.inner x u v = h'.inner x u v :=
  tendsto_nhds_unique (H x u v) (H' x u v)

/-- Non-example: the field `A = 0` of the trivial vacuum induces no metric. -/
theorem not_inducesMetric_zero [Nonempty S] (h : SurfaceMetric S) :
    ¬ F.InducesMetric h (⟨0, 0⟩ : GaugeField ι N) := by
  intro H
  obtain ⟨x⟩ := ‹Nonempty S›
  have h0 := H x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ F.inducedMetric (⟨0, 0⟩ : GaugeField ι N) ε x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simp [Filling.inducedMetric]
  have h3 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  have h2 := h.pos x (EuclideanSpace.single 0 1) h3
  exact h2.ne' (tendsto_nhds_unique h0 h1)

end Metric

section Action

variable [MeasurableSpace N] [BorelSpace N]

/-- The gravity action of a manifold of constant curvature `κ`. -/
theorem action_of_hasConstantCurvature {g : Metric N} {κ : ℝ}
    (hg : Riemannian.HasConstantCurvature g κ) :
    EuclideanGravity.action g =
      -((3 * κ + 1) / (2 * π)) * (Riemannian.volumeMeasure g).real univ := by
  have h (x : N) : Published3.Riemannian.scalarCurvatureAt g x = 6 * κ := by
    rw [Published3.Riemannian.scalarCurvatureAt_of_hasConstantCurvature hg x]
    norm_num
  simp only [EuclideanGravity.action, h, integral_const, smul_eq_mul]
  field_simp
  ring

/-- The gravity action of a hyperbolic manifold is its volume divided by `π`. -/
theorem action_of_hyperbolic {g : Metric N} (hg : Riemannian.HasConstantCurvature g (-1)) :
    EuclideanGravity.action g = (Riemannian.volumeMeasure g).real univ / π := by
  rw [action_of_hasConstantCurvature hg]
  field_simp
  ring

end Action

section WaveFunction

variable [IsManifold (𝓡 2) ∞ S] {T : Type*} [Fintype T] {M : T → Type*} [∀ t, TopologicalSpace (M t)]
  [∀ t, ChartedSpace E3 (M t)] [∀ t, IsManifold (𝓡 3) ∞ (M t)] [∀ t, MeasurableSpace (M t)]
  (F : ∀ t, Filling S (M t)) {h : SurfaceMetric S}

/-- If on every filling the measure at `h` is concentrated at one metric `g_t`, the wave function is
the sum of the weights `exp(-σ I_grav(g_t))`. -/
theorem hartleHawkingWaveFunction_of_eq_dirac [∀ t, BorelSpace (M t)]
    [∀ t, MeasurableSpace (Metric (M t))] [∀ t, MeasurableSingletonClass (Metric (M t))]
    (Dg : ∀ t, SurfaceMetric S → Measure (Metric (M t)))
    (hDg : ∀ t h, ∀ᵐ g ∂Dg t h, EuclideanGravity.InducesMetric (F t) h g) {g : ∀ t, Metric (M t)}
    (hg : ∀ t, Dg t h = Measure.dirac (g t)) (σ : ℝ) :
    hartleHawkingWaveFunction F Dg hDg σ h = ∑ t, exp (-σ * EuclideanGravity.action (g t)) := by
  simp [hartleHawkingWaveFunction, hg, tsum_fintype]

/-- If on every filling the measure at `h` is concentrated at one gauge field `A_t`, the wave
functional is the sum of the weights `exp(i I(A_t))`. -/
theorem chernSimonsWaveFunctional_of_eq_dirac (tr : GaugeTrace 𝔤 ι)
    {o : ∀ t, HQFT.ManifoldOrientation (𝓡 3) (M t)} (V : ∀ t, OrientedVolume (M t) (o t)) {n : ℕ}
    (hS : Nonempty (S ≃ₜ Fin n × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
    [∀ t, MeasurableSpace (GaugeField ι (M t))]
    [∀ t, MeasurableSingletonClass (GaugeField ι (M t))]
    (DA : ∀ t, SurfaceMetric S → Measure (GaugeField ι (M t)))
    (hDA : ∀ t h, ∀ᵐ A ∂DA t h, (F t).InducesMetric h A) {A : ∀ t, GaugeField ι (M t)}
    (hA : ∀ t, DA t h = Measure.dirac (A t)) (k : ℤ) (s : ℂ) :
    chernSimonsWaveFunctional tr V n hS F DA hDA k s h =
      ∑ t, exp (I * chernSimonsAction tr (V t) k s (A t)) := by
  simp [chernSimonsWaveFunctional, partitionFunction, hA, tsum_fintype]

end WaveFunction

section Flat

/-- The flat vielbein of a local diffeomorphism `F` to `ℝ³`, with the spin connection `w = 0`: the
forms `e^a` are the differentials of the components of `F`. -/
def flatField (F : N → E3) : GaugeField (Fin 3) N :=
  ⟨0, fun q ↦ (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap ∘L endDeriv F q⟩

theorem flatField_isSmooth {F : N → E3} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F) :
    (flatField F).IsSmooth where
  contMDiff_re := by
    have h : (fun v : TangentBundle (𝓡 3) N ↦ (flatField F).re v.1 v.2) =
        fun _ ↦ (0 : Fin 3 → ℝ) := rfl
    rw [h]
    exact contMDiff_const
  contMDiff_im := by
    have h := hF.contMDiff_tangentMap (m := ∞) le_rfl
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.contMDiff.comp
      ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).comp h)

/-- The vielbein is an orthonormal coframe of the flat metric. -/
theorem sum_flatField_im (F : N → E3) (q : N) (v w : E3) :
    ∑ a, (flatField F).im q v a * (flatField F).im q w a =
      inner ℝ (endDeriv F q v) (endDeriv F q w) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- The forms `e^a` of the flat vielbein are closed. -/
theorem dForm_flatField {F : N → E3} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F) (q : N) (v z : E3) :
    dForm (flatField F).im q v z = 0 := by
  set e := extChartAt (𝓡 3) q
  set G : E3 → E3 := F ∘ e.symm
  have hs {y : E3} (hy : y ∈ e.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (extChartAt_target_mem_nhds' hy)
  have hG : ContDiffAt ℝ ∞ G (e q) := contMDiffAt_iff_contDiffAt.1
    (hF.contMDiffAt.comp _ (hs (mem_extChartAt_target q)))
  have hG' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (e q)) (e q) :=
    ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  let L : E3 →L[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have hd : HasFDerivAt (fun y ↦ (flatField F).im (e.symm y) ∘L mfderiv (𝓡 3) (𝓡 3) e.symm y)
      (ContinuousLinearMap.compL ℝ E3 E3 (Fin 3 → ℝ) L ∘L fderiv ℝ (fderiv ℝ G) (e q)) (e q) := by
    refine ((ContinuousLinearMap.compL ℝ E3 E3 (Fin 3 → ℝ) L).hasFDerivAt.comp _
      hG').congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with y hy
    have h := mfderiv_comp y (hF.contMDiffAt.mdifferentiableAt (by simp))
      ((hs hy).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun B : E3 →L[ℝ] E3 ↦ L ∘L B) h.symm
  rw [PerturbativeSanity.dForm_eq_fderiv _ q _ hd]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  exact sub_eq_zero.2 (congrArg L (hG.isSymmSndFDerivAt h2 v z))

open PerturbativeSanity in
theorem crossTrace_sum (α β γ : Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, crossTrace.form ⁅crossTrace.basis a, crossTrace.basis b⁆ (crossTrace.basis c) *
      α a * β b * γ c = -Matrix.det !![α 0, β 0, γ 0; α 1, β 1, γ 1; α 2, β 2, γ 2] := by
  have h (a b c : Fin 3) : crossTrace.form ⁅crossTrace.basis a, crossTrace.basis b⁆
      (crossTrace.basis c) = -(crossProduct (Pi.single a 1 : Fin 3 → ℝ) (Pi.single b 1) ⬝ᵥ
        (Pi.single c 1 : Fin 3 → ℝ)) := by
    rw [crossTrace_basis, crossTrace_basis, crossTrace_basis]
    rfl
  simp only [h, Matrix.det_fin_three, Fin.sum_univ_three, cross_apply]
  simp
  ring

omit [IsManifold (𝓡 3) ∞ N] in
theorem dForm_zero (q : N) (v z : E3) :
    dForm (0 : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) q v z = 0 := by
  have h : HasFDerivAt (fun y ↦ (0 : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ))
      ((extChartAt (𝓡 3) q).symm y) ∘L mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) 0
      (extChartAt (𝓡 3) q q) :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : E3 →L[ℝ] (Fin 3 → ℝ)) _
  rw [PerturbativeSanity.dForm_eq_fderiv _ q 0 h]
  exact sub_self _

open PerturbativeSanity in
/-- The Chern–Simons form of the flat vielbein is `2i` times the pulled back volume form. -/
theorem csForm_flatField {F : N → E3} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F) (q : N) :
    csForm crossTrace (flatField F) q
      (EuclideanSpace.single 0 1 : E3) (EuclideanSpace.single 1 1 : E3)
      (EuclideanSpace.single 2 1 : E3) = 2 * I * (endDeriv F q).det := by
  have h0 (v z : E3) (b : Fin 3) : dForm (flatField F).re q v z b = 0 :=
    congrFun (dForm_zero q v z) b
  have h1 (v z : E3) (b : Fin 3) : dForm (flatField F).im q v z b = 0 :=
    congrFun (dForm_flatField hF q v z) b
  have h2 (u : E3) (a : Fin 3) : (flatField F).coeff q u a = I * (endDeriv F q u a : ℝ) :=
    (congrArg (· + _) ofReal_zero).trans (zero_add _)
  have h3 := crossTrace_sum (endDeriv F q (EuclideanSpace.single 0 1))
    (endDeriv F q (EuclideanSpace.single 1 1)) (endDeriv F q (EuclideanSpace.single 2 1))
  have h4 : (endDeriv F q).det = Matrix.det !![endDeriv F q (EuclideanSpace.single 0 1) 0,
      endDeriv F q (EuclideanSpace.single 1 1) 0, endDeriv F q (EuclideanSpace.single 2 1) 0;
      endDeriv F q (EuclideanSpace.single 0 1) 1, endDeriv F q (EuclideanSpace.single 1 1) 1,
      endDeriv F q (EuclideanSpace.single 2 1) 1; endDeriv F q (EuclideanSpace.single 0 1) 2,
      endDeriv F q (EuclideanSpace.single 1 1) 2, endDeriv F q (EuclideanSpace.single 2 1) 2] := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [← h4] at h3
  have h5 := congrArg ofReal h3
  push_cast at h5
  simp only [csForm, h0, h1, h2, ofReal_zero, mul_zero, add_zero, sub_zero,
    Finset.sum_const_zero, zero_add]
  rw [show (2 * I * ((endDeriv F q).det : ℂ)) = 2 * (I ^ 3 * -((endDeriv F q).det : ℂ)) by
    rw [I_pow_three]; ring, ← h5]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

theorem conj_flatField (F : N → E3) :
    (⟨(flatField F).re, -(flatField F).im⟩ : GaugeField (Fin 3) N) = flatField (-F) := by
  have h (q : N) : endDeriv (-F) q = -endDeriv F q := mfderiv_neg
  simp only [flatField, h]
  rfl

variable [MeasurableSpace N] [BorelSpace N]

open PerturbativeSanity in
/-- The weight `exp(i I)` of the flat vielbein at `k = 0`, `s = iσ` is the gravity weight
`exp(-σ I_grav)` of the flat metric. -/
theorem exp_chernSimonsAction_flatField {F : N → E3} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    {o : HQFT.ManifoldOrientation (𝓡 3) N}
    (ho : ∀ q, 0 < ((o.sign q : ℤ) : ℝ) * (endDeriv F q).det) {g : Metric N}
    (hg : ∀ q v w, g.inner q v w = inner ℝ (endDeriv F q v) (endDeriv F q w)) :
    ∃ V : OrientedVolume N o, ∀ σ : ℝ,
      exp (I * chernSimonsAction crossTrace V 0 (I * σ) (flatField F)) =
        exp (-σ * EuclideanGravity.action g) := by
  obtain ⟨V, hμ, hν⟩ := exists_orientedVolume_eq_volumeMeasure o g
  have hdet (q : N) : V.ν q (fun i ↦ EuclideanSpace.single i 1) = (endDeriv F q).det := by
    set B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (endDeriv F q).toLinearMap
    have hB : B.det = (endDeriv F q).det := LinearMap.det_toMatrix _ _
    have h1 : (Matrix.of fun i j : Fin 3 ↦ g.inner q (EuclideanSpace.single i 1 : E3)
        (EuclideanSpace.single j 1 : E3)) = Bᵀ * B := by
      ext i j
      refine (hg q _ _).trans ?_
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [B, LinearMap.toMatrix_apply, mul_comm]
    rw [hν, h1, Matrix.det_mul, Matrix.det_transpose, hB, Real.sqrt_mul_self_eq_abs]
    have h2 := ho q
    rcases Int.units_eq_one_or (o.sign q) with h | h <;> rw [h] at h2 ⊢ <;>
      push_cast at h2 ⊢
    · rw [one_mul] at h2 ⊢
      exact abs_of_pos h2
    · rw [abs_of_neg (by linarith)]
      ring
  have h0 (q : N) : (endDeriv F q).det ≠ 0 := fun h ↦ by simpa [h] using ho q
  refine ⟨V, fun σ ↦ congrArg exp ?_⟩
  have key {G : N → E3} (hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G) {c : ℝ}
      (hc : ∀ q, (endDeriv G q).det = c * (endDeriv F q).det) :
      OrientedVolume.integral V (csForm crossTrace (flatField G)) =
        2 * I * c * (Riemannian.volumeMeasure g).real univ := by
    have h (q : N) : (V.ν q fun i ↦ EuclideanSpace.single i 1)⁻¹ • csForm crossTrace (flatField G) q
        (EuclideanSpace.single 0 1 : E3) (EuclideanSpace.single 1 1 : E3)
        (EuclideanSpace.single 2 1 : E3) = 2 * I * c := by
      rw [csForm_flatField hG, hdet, hc, real_smul, mul_left_comm, ← ofReal_mul, mul_left_comm,
        inv_mul_cancel₀ (h0 q), mul_one]
    refine (integral_congr_ae (.of_forall h)).trans ?_
    rw [integral_const, hμ, real_smul, mul_comm]
  have h1 := key hF (c := 1) fun q ↦ (one_mul _).symm
  have h2 := key hF.neg (c := -1) fun q ↦ by
    rw [show endDeriv (fun x ↦ -F x) q = (-1 : ℝ) • endDeriv F q from
      mfderiv_neg.trans (neg_one_smul ℝ _).symm, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
    norm_num
  have h3 := action_of_hasConstantCurvature
    (hasConstantCurvature_zero_of_pullback hF hg)
  have h4 := conj_flatField F
  rw [chernSimonsAction, h4, h3, h1]
  refine (congrArg (fun z ↦ I * (_ + _ * z)) h2).trans ?_
  push_cast
  linear_combination (σ * (Riemannian.volumeMeasure g).real univ / (2 * π) : ℂ) * I_pow_four

end Flat

section SolidTorus

open QT.Witnesses.Geometry.Manifold.ChernSimons.Gravity (Torus SolidTorus unknotFill)
open PerturbativeSanity

/-- Example (the source's case `Σ = T²`): the flat vielbein on the solid torus is smooth and induces a
metric on the boundary torus. -/
theorem exists_inducesMetric_flatField :
    (flatField solidMap).IsSmooth ∧ ∃ h : SurfaceMetric Torus, unknotFill.InducesMetric h (flatField solidMap) := by
  obtain ⟨h, g, hg, H⟩ := exists_inducesMetric
  exact ⟨flatField_isSmooth contMDiff_solidMap, h, (inducesMetric_iff _ _ (fun y v w ↦
    (hg y v w).trans (sum_flatField_im _ y v w).symm) h).2 H⟩

theorem nonempty_torus_homeomorph :
    Nonempty (Torus ≃ₜ Fin 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  let e : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm
  exact ⟨(e.prodCongr e).trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩

open Classical in
/-- The measures that are `δ_y` at the metric `h` of the boundary and `0` at every other one. -/
def pointMeasure {Y : Type*} [MeasurableSpace Y] (h : SurfaceMetric Torus) (y : Y) (h' : SurfaceMetric Torus) :
    Measure Y :=
  if h' = h then Measure.dirac y else 0

theorem ae_pointMeasure {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {h : SurfaceMetric Torus} {y : Y} {p : SurfaceMetric Torus → Y → Prop} (hp : p h y) (h' : SurfaceMetric Torus) :
    ∀ᵐ z ∂pointMeasure h y h', p h' z := by
  rw [pointMeasure]
  split_ifs with hh
  · rw [ae_dirac_eq, Filter.eventually_pure]
    exact hh ▸ hp
  · exact ae_zero.symm ▸ Filter.eventually_bot

variable [MeasurableSpace SolidTorus] [BorelSpace SolidTorus] [MeasurableSpace (Metric SolidTorus)]
  [MeasurableSingletonClass (Metric SolidTorus)] [MeasurableSpace (GaugeField (Fin 3) SolidTorus)]
  [MeasurableSingletonClass (GaugeField (Fin 3) SolidTorus)]

/-- Example: the solid torus in `ℝ³` is the one filling, and the measures on the metrics and on the
gauge fields are concentrated at the flat metric and at its vielbein. At the metric of the torus of
revolution the wave functional of Chern–Simons theory with `k = 0`, `s = iσ` and the Hartle–Hawking
wave function have the same value, which is not `0`. -/
theorem exists_wave_functions_eq (σ : ℝ) :
    ∃ (h : SurfaceMetric Torus) (g : Metric SolidTorus) (hg : EuclideanGravity.InducesMetric unknotFill h g)
      (hA : unknotFill.InducesMetric h (flatField solidMap))
      (o : HQFT.ManifoldOrientation (𝓡 3) SolidTorus) (V : OrientedVolume SolidTorus o),
      let Ψ := hartleHawkingWaveFunction (fun _ : Unit ↦ unknotFill) (fun _ ↦ pointMeasure h g)
        (fun _ ↦ ae_pointMeasure (p := EuclideanGravity.InducesMetric unknotFill) hg) σ h
      chernSimonsWaveFunctional crossTrace (fun _ : Unit ↦ V) 1 nonempty_torus_homeomorph
          (fun _ ↦ unknotFill) (fun _ ↦ pointMeasure h (flatField solidMap))
          (fun _ ↦ ae_pointMeasure (p := unknotFill.InducesMetric) hA) 0 (I * σ) h = Ψ ∧
        Ψ ≠ 0 := by
  obtain ⟨h, g, hg, H⟩ := exists_inducesMetric
  have hA := (inducesMetric_iff _ (flatField solidMap) (fun y v w ↦
      (hg y v w).trans (sum_flatField_im _ y v w).symm) h).2 H
  obtain ⟨o, ho⟩ := exists_manifoldOrientation_of_injective_mfderiv contMDiff_solidMap
    injective_mfderiv_solidMap
  obtain ⟨V, hV⟩ := exp_chernSimonsAction_flatField contMDiff_solidMap ho hg
  have h1 := hartleHawkingWaveFunction_of_eq_dirac (fun _ : Unit ↦ unknotFill)
    (fun _ ↦ pointMeasure h g)
    (fun _ ↦ ae_pointMeasure (p := EuclideanGravity.InducesMetric unknotFill) H)
    (fun _ ↦ if_pos rfl) σ
  have h2 := chernSimonsWaveFunctional_of_eq_dirac (fun _ : Unit ↦ unknotFill) crossTrace
    (fun _ ↦ V) nonempty_torus_homeomorph (fun _ ↦ pointMeasure h (flatField solidMap))
    (fun _ ↦ ae_pointMeasure (p := unknotFill.InducesMetric) hA) (fun _ ↦ if_pos rfl) 0 (I * σ)
  rw [Fintype.sum_unique] at h1 h2
  refine ⟨h, g, H, hA, o, V, (h2.trans ?_).trans h1.symm, h1 ▸ exp_ne_zero _⟩
  rw [Int.cast_zero]
  exact hV σ

end SolidTorus

section Worldline

variable (tr : GaugeTrace 𝔤 ι) (γ : SmoothLoop N)

/-- On the mass shell, where `Σ_a p_a² = m²` for the real momentum `p`, a particle at rest in the
trivial vacuum has the action `0`, whatever the multiplier `λ` is. -/
theorem worldlineAction_of_onShell {p : ι → ℝ} {m : ℝ} (hp : ∑ a, p a ^ 2 = m ^ 2) (x : ι → ℂ)
    (l : ℝ → ℝ) :
    worldlineAction tr (⟨0, 0⟩ : GaugeField ι N) γ m ⟨fun _ ↦ x, fun _ a ↦ p a, l⟩ = 0 := by
  have h : (∑ a, (p a : ℂ) ^ 2) = (m : ℂ) ^ 2 := by exact_mod_cast hp
  simp [worldlineAction, h]

/-- Off the mass shell the multiplier `λ = 1` gives the action `m² - Σ_a p_a²`. -/
theorem worldlineAction_of_rest (p : ι → ℝ) (m : ℝ) (x : ι → ℂ) :
    worldlineAction tr (⟨0, 0⟩ : GaugeField ι N) γ m ⟨fun _ ↦ x, fun _ a ↦ p a, fun _ ↦ 1⟩ =
      ((m ^ 2 - ∑ a, p a ^ 2 : ℝ) : ℂ) := by
  simp [worldlineAction]

variable [DecidableEq ι]

/-- The matrix of an endomorphism `φ` of `𝔤` in the generators `T_a`. -/
def rotation (φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Matrix ι ι ℝ := LinearMap.toMatrix tr.basis tr.basis φ

variable {tr} in
theorem map_basis (φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (b : ι) :
    φ (tr.basis b) = ∑ a, rotation tr φ a b • tr.basis a := by
  simp only [rotation, LinearMap.toMatrix_apply]
  exact (tr.basis.sum_repr _).symm

theorem rotation_transpose_mul {φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤}
    (htr : ∀ a, tr.form (tr.basis a) (tr.basis a) = -1)
    (hφ : ∀ X Y, tr.form (φ X) (φ Y) = tr.form X Y) :
    (rotation tr φ)ᵀ * rotation tr φ = 1 := by
  have h (a b : ι) : tr.form (tr.basis a) (tr.basis b) = if a = b then -1 else 0 := by
    split_ifs with hab
    · exact hab ▸ htr a
    · exact tr.isOrthonormal.2 hab
  ext b c
  have h1 := hφ (tr.basis b) (tr.basis c)
  rw [map_basis, map_basis, h] at h1
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h, smul_eq_mul,
    mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_neg_distrib] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, mul_comm (rotation tr φ _ b)]
  split_ifs at h1 ⊢ with hbc
  · linarith
  · linarith

/-- The bracket of rotated generators. -/
theorem sum_rotation_mul_repr (φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (a d e : ι) :
    ∑ c, ∑ b, rotation tr φ c d * rotation tr φ b e * tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a =
      ∑ g, rotation tr φ a g * tr.basis.repr ⁅tr.basis d, tr.basis e⁆ g := by
  have h1 : φ ⁅tr.basis d, tr.basis e⁆ =
      ∑ c, ∑ b, (rotation tr φ c d * rotation tr φ b e) • ⁅tr.basis c, tr.basis b⁆ := by
    rw [LieHom.map_lie, map_basis, map_basis, sum_lie]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lie_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_lie, lie_smul, smul_smul]
  have h2 : φ ⁅tr.basis d, tr.basis e⁆ =
      ∑ g, tr.basis.repr ⁅tr.basis d, tr.basis e⁆ g • φ (tr.basis g) := by
    conv_lhs => rw [← tr.basis.sum_repr ⁅tr.basis d, tr.basis e⁆]
    simp only [map_sum, map_smul]
  have h3 := congrArg (fun X ↦ tr.basis.repr X a) (h1.symm.trans h2)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_comm, rotation, LinearMap.toMatrix_apply]
  rfl

/-- The action of a particle does not change when an isometric automorphism of `su(2)`, a rotation,
is applied to the connection, the vielbein, the position and the momentum. -/
theorem worldlineAction_rotation {φ : 𝔤 →ₗ⁅ℝ⁆ 𝔤}
    (htr : ∀ a, tr.form (tr.basis a) (tr.basis a) = -1)
    (hφ : ∀ X Y, tr.form (φ X) (φ Y) = tr.form X Y) (A : GaugeField ι N) (m : ℝ)
    (f : WorldlineField ι) (hf : ∀ a, Differentiable ℝ fun s ↦ f.pos s a) :
    let R := rotation tr φ
    let L := (toLin' R).toContinuousLinearMap
    worldlineAction tr ⟨fun x ↦ L ∘L A.re x, fun x ↦ L ∘L A.im x⟩ γ m
      ⟨fun s ↦ R.map ofReal *ᵥ f.pos s, fun s ↦ R.map ofReal *ᵥ f.mom s, f.mult⟩ =
      worldlineAction tr A γ m f := by
  intro R L
  set C : Matrix ι ι ℂ := R.map ofReal with hC
  have hR : Cᵀ * C = 1 := by
    have h := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofRealHom) (rotation_transpose_mul tr htr hφ)
    simp only [Matrix.map_mul, Matrix.transpose_map, map_one, Matrix.map_one, map_zero] at h
    exact h
  have hdot (v w : ι → ℂ) : ∑ a, (C *ᵥ v) a * (C *ᵥ w) a = ∑ a, v a * w a := by
    have : (C *ᵥ v) ⬝ᵥ (C *ᵥ w) = v ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]
    exact this
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  set v : TangentSpace (𝓡 3) (γ.toFun s) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun s (1 : ℝ)
  set D : ι → ℂ := fun a ↦ deriv (fun s' ↦ f.pos s' a) s +
    ∑ c, ∑ b, (A.re (γ.toFun s) v c : ℂ) * (tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a : ℂ) *
      f.pos s b + I * A.im (γ.toFun s) v a with hD
  have hderiv (a : ι) : deriv (fun s' ↦ (C *ᵥ f.pos s') a) s =
      (C *ᵥ fun b ↦ deriv (fun s' ↦ f.pos s' b) s) a := by
    simp only [mulVec, dotProduct]
    rw [deriv_fun_sum fun b _ ↦ (hf b s).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ deriv_const_mul _ (hf b s)
  have hL (u : ι → ℝ) (c : ι) : ((L u c : ℝ) : ℂ) = (C *ᵥ fun d ↦ (u d : ℂ)) c := by
    simp [L, mulVec, dotProduct, hC]
  have hF (a d e : ι) : ∑ c, ∑ b, C c d * C b e * (tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a : ℂ) =
      ∑ g, C a g * (tr.basis.repr ⁅tr.basis d, tr.basis e⁆ g : ℂ) := by
    simp only [hC, map_apply]
    exact_mod_cast sum_rotation_mul_repr tr φ a d e
  have hbr (w x : ι → ℂ) (a : ι) :
      ∑ c, ∑ b, (C *ᵥ w) c * (tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a : ℂ) * (C *ᵥ x) b =
        (C *ᵥ fun g ↦ ∑ d, ∑ e, w d * (tr.basis.repr ⁅tr.basis d, tr.basis e⁆ g : ℂ) * x e) a := by
    have h1 (c b : ι) (F : ℂ) : (C *ᵥ w) c * F * (C *ᵥ x) b =
        ∑ d, ∑ e, C c d * C b e * F * (w d * x e) := by
      simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    have h2 (G : ι → ι → ι → ι → ℂ) : ∑ c, ∑ b, ∑ d, ∑ e, G c b d e =
        ∑ d, ∑ e, ∑ c, ∑ b, G c b d e := by
      calc _ = ∑ c, ∑ d, ∑ e, ∑ b, G c b d e := Finset.sum_congr rfl fun c _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm)
        _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm)
    simp only [h1]
    rw [h2]
    simp only [← Finset.sum_mul, hF]
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ d, ∑ g, ∑ e, _ := Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d _ ↦
        Finset.sum_congr rfl fun e _ ↦ by ring
  have hD' (a : ι) : deriv (fun s' ↦ (C *ᵥ f.pos s') a) s +
      ∑ c, ∑ b, ((L (A.re (γ.toFun s) v) c : ℝ) : ℂ) *
        (tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a : ℂ) * (C *ᵥ f.pos s) b +
      I * ((L (A.im (γ.toFun s) v) a : ℝ) : ℂ) = (C *ᵥ D) a := by
    have h : D = (fun b ↦ deriv (fun s' ↦ f.pos s' b) s) + (fun g ↦ ∑ d, ∑ e,
        (A.re (γ.toFun s) v d : ℂ) * (tr.basis.repr ⁅tr.basis d, tr.basis e⁆ g : ℂ) * f.pos s e) +
        I • fun b ↦ (A.im (γ.toFun s) v b : ℂ) := rfl
    rw [h, mulVec_add, mulVec_add, mulVec_smul]
    simp only [hL, hbr, hderiv]
    rfl
  have h1 := hdot (f.mom s) D
  have h2 := hdot (f.mom s) (f.mom s)
  simp only [← sq] at h2
  simp only [← hD'] at h1
  exact congrArg₂ (· - ·) h1 (by simp only [h2])

end Worldline

end

end ComplementaryLemmas.GravitySanity
