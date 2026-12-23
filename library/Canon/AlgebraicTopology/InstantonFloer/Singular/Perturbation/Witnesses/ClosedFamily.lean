/-
Holonomy perturbations for the empty link from those of the trivial bundle on a closed
three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.GaugeInvariance
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.GradientExtension
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FiniteData

/-!
# Holonomy perturbations for the empty link

On a closed framed three-manifold a sequence of cylinder functions with gradients and dominating
weights for the trivial `SU(2)` bundle is such a sequence for the singular connections of the empty
link, in every Sobolev class `L²_k` with `k ≥ 3`.

* `InstantonFloer.singularData`: the solid tori and class functions.
* `InstantonFloer.cylinderFunction_singularData`: the cylinder functions are the same.
* `InstantonFloer.exists_holonomyPerturbationData`: the data.
* `InstantonFloer.exists_data_of_closed`: data for a sequence of finitely many cylinder functions.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The lifted holonomy around a closed curve of period `1` is the quaternionic holonomy around the
same curve with period `2π`. -/
theorem holonomy_eq_toMatrix {A : Form M} (hA : IsConnection A) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    (holonomy e.isFrame (fun _ _ => 0) A fun t => c (2 * Real.pi * t) :
      Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (Closed.holonomy e A c) := by
  have hA' : ∀ a, Continuous (A a) := fun a => (hA a).1.continuous
  let κ : Fin 3 → ℝ → ℝ := fun i τ =>
    e.isFrame.coeff i (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ))
  have hκ : ∀ i, Continuous (κ i) := fun i =>
    Manifold.continuous_frame_coeff_comp e.isFrame i
      (s := fun τ : ℝ => tangentMap 𝓘(ℝ, ℝ) (𝓡 3) c ⟨τ, (1 : ℝ)⟩)
      ((hc.continuous_tangentMap (by simp)).comp Manifold.continuous_unitSection)
  have hcv : ∀ i t, e.isFrame.coeff i (c (2 * Real.pi * t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (2 * Real.pi * t)) t (1 : ℝ)) =
        2 * Real.pi * κ i (2 * Real.pi * t) := fun i t => by
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h1 := mfderiv_comp t (g := c) (f := fun t : ℝ => 2 * Real.pi * t)
      ((hc _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h1
    refine (congrArg (e.isFrame.coeff i (c (2 * Real.pi * t)))
      ((congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_)).trans
        ((e.isFrame.coeff i (c (2 * Real.pi * t))).map_smul (2 * Real.pi) _)
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (2 * Real.pi * t)) ?_).trans
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (2 * Real.pi * t)).map_smul (2 * Real.pi) (1 : ℝ))
    exact (one_smul ℝ _).trans (mul_one (2 * Real.pi)).symm
  obtain ⟨w, hw0, hw, hhol⟩ := FurtherTheory.EmptyLink.exists_holonomy_eq e.isFrame
    (θ := fun _ _ => 0) (fun _ => continuous_const) hA' (fun i => (hA i).2)
    (c := fun t => c (2 * Real.pi * t)) (hc.continuous.comp (by fun_prop))
    (v := fun i t => 2 * Real.pi * κ i (2 * Real.pi * t))
    (fun i => ((hκ i).comp (by fun_prop)).const_mul _) hcv
  have hu : IsTransport e A c fun τ => w (τ / (2 * Real.pi)) := by
    refine ⟨by simp [hw0], fun τ _ => ?_⟩
    have h2 := (hw (τ / (2 * Real.pi))).scomp τ ((hasDerivAt_id τ).div_const (2 * Real.pi))
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have hτ : 2 * Real.pi * (τ / (2 * Real.pi)) = τ := mul_div_cancel₀ _ (by positivity)
    simp only [hτ, mul_smul (2 * Real.pi), ← Finset.smul_sum, ← smul_neg, smul_mul_assoc]
    rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
    rfl
  rw [hhol, holonomy_eq_of_isTransport e hA' (hc.of_le (by simp)) hu, div_self (by positivity)]
  simp

/-- The change of scale from solid tori of period `1` to solid tori of period `2π`. -/
def discScale : (ℝ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'))
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The solid tori of closed cylinder data, with loops of period `1` and a class function on
`U(2)`. -/
def singularData (D : Closed.CylinderData M) (hl : 0 < D.l) (h : (Fin D.l → U2) → ℝ)
    (hh : IsSmoothClassFunction h) : CylinderData (𝓡 3) M where
  len := D.l
  len_pos := hl
  loop j t z := D.q j (2 * Real.pi * t) (Complex.orthonormalBasisOneI.repr z)
  periodic j z t := by
    beta_reduce
    rw [mul_add, mul_one]
    exact D.periodic_q j _ _
  contMDiff_loop j := (D.contMDiff_q j).comp discScale.contDiff.contMDiff
  injective_mfderiv j t z hz := by
    have h1 := mfderiv_comp (t, z)
      (g := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q j p.1 p.2) (f := discScale)
      ((D.contMDiff_q j _).mdifferentiableAt (by simp)) discScale.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, discScale.fderiv] at h1
    have h2 := (D.immersion_q j (2 * Real.pi * t) (Complex.orthonormalBasisOneI.repr z)
      (by simpa using hz)).comp discScale.injective
    rw [← ContinuousLinearEquiv.coe_coe] at h2
    exact (congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Function.Injective L)
      h1).mpr h2
  loop_zero j j' z hz := by
    obtain ⟨η, hη, h1⟩ := D.base_q
    exact h1 j j' _ _ (by simpa using hη.le) (by simpa using hz)
  classFunction := h
  isSmoothClassFunction := hh

variable [MeasurableSpace M] [BorelSpace M] {k : ℕ} {B₀ : Form M}

/-- The cylinder functions of the two kinds of data agree on connections. -/
theorem cylinderFunction_singularData (D : Closed.CylinderData M) (hl : 0 < D.l)
    {h : (Fin D.l → U2) → ℝ} (hh : IsSmoothClassFunction h) {μ : DiscDensity}
    (hμ : ∀ z, μ.toFun z = D.μ (Complex.orthonormalBasisOneI.repr z))
    (hD : ∀ (x : Fin D.l → U2) (w : Fin D.l → ℍ[ℝ]),
      (∀ j, (x j : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (w j)) → h x = D.h w)
    {A : Form M} (hA : IsConnection A) :
    cylinderFunction e.isFrame (fun _ _ => 0) μ (singularData D hl h hh) A = D.eval e A := by
  have hrep : continuousRep e.toFun A = A := funext fun a =>
    FurtherTheory.EmptyLink.continuousRep_eq e.isFrame (hA a).1.continuous (ae_eq_refl _)
  rw [CylinderData.eval, ← (Complex.orthonormalBasisOneI.measurePreserving_repr).integral_comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hrep, hμ]
  have hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ =>
      D.q j τ (Complex.orthonormalBasisOneI.repr z) := fun j =>
    (D.contMDiff_q j).comp (f := fun τ : ℝ => (τ, Complex.orthonormalBasisOneI.repr z))
      (contDiff_id.prodMk contDiff_const).contMDiff
  have key : ∀ j : Fin D.l, (holonomy e.isFrame (fun _ _ => 0) A
      (fun t => D.q j (2 * Real.pi * t) (Complex.orthonormalBasisOneI.repr z)) :
        Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (Closed.holonomy e A fun τ =>
          D.q j τ (Complex.orthonormalBasisOneI.repr z)) := fun j =>
    holonomy_eq_toMatrix (c := fun τ => D.q j τ (Complex.orthonormalBasisOneI.repr z)) hA (hc j)
  simp only [singularData]
  exact congrArg (· * _) (hD _ _ key)

/-- Larger weights give holonomy perturbation data, too. -/
theorem HolonomyPerturbationData.exists_weight_eq (d : HolonomyPerturbationData e.isFrame B₀ k)
    {w : ℕ → ℝ} (hw0 : ∀ i, 0 < w i) {C : ℝ} (hw : ∀ i, d.weight i ≤ C * w i) :
    ∃ d' : HolonomyPerturbationData e.isFrame B₀ k, d'.det = d.det ∧ d'.density = d.density ∧
      d'.cylinder = d.cylinder ∧ d'.weight = w ∧ d'.gradient = d.gradient := by
  have hle : ∀ (K : ℝ) i, |K * d.weight i| ≤ |K| * C * w i := fun K i => by
    rw [abs_mul, abs_of_pos (d.weight_pos i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg K)
  refine ⟨{ d with
    weight := w
    weight_pos := hw0
    derivative_bound := fun n => ?_
    gradient_bound := fun R => ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨K, hK⟩ := d.derivative_bound n
    exact ⟨|K| * C, fun i B hB b hb hb1 => ⟨(hK i B hB b hb hb1).1.trans
      ((le_abs_self _).trans (hle K i)), fun j x => ((hK i B hB b hb hb1).2 j x).trans
        ((le_abs_self _).trans (hle K i))⟩⟩
  · obtain ⟨K, hK⟩ := d.gradient_bound R
    exact ⟨|K| * C, fun i B hB hR => (hK i B hB hR).trans (ENNReal.ofReal_le_ofReal
      (sq_le_sq' ((neg_le_neg (hle K i)).trans (neg_abs_le _)) ((le_abs_self _).trans (hle K i))))⟩

variable [T2Space M] [CompactSpace M]

open FurtherTheory.EmptyLink in
/-- **Holonomy perturbations of the trivial bundle give those of the empty link.** -/
theorem exists_holonomyPerturbationData (hk : 3 ≤ k) (hB₀ : IsConnection B₀)
    (P : PerturbationFamily e) (c : ℕ → ℕ) (μ : DiscDensity) (q : ℕ → CylinderData (𝓡 3) M)
    (hq : ∀ i A, IsConnection A →
      cylinderFunction e.isFrame (fun _ _ => 0) μ (q i) A = (P.data (c i)).eval e A) :
    ∃ d : HolonomyPerturbationData e.isFrame B₀ k, d.det = (fun _ _ => 0) ∧ d.density = μ ∧
      d.cylinder = q ∧ d.weight = P.weight ∘ c ∧
        ∀ i A, IsConnection A → d.gradient i A = (8⁻¹ : ℝ) • P.grad (c i) A := by
  obtain ⟨K, G, -, hG⟩ := exists_gradientExtension P
  obtain ⟨L, hL0, hL1, -⟩ := exists_clm_im
  set V : ℕ → Form M → Form M := fun i B a x =>
    L ((8⁻¹ : ℝ) • G (c i) (continuousRep e.toFun B) a x) with hV
  -- the gradient in terms of a continuous representative
  have hVb : ∀ i {B b : Form M}, (∀ a, Continuous (b a)) → (∀ a x, (b a x).re = 0) →
      (∀ a, B a =ᵐ[frameVolume e.toFun] b a) → V i B = (8⁻¹ : ℝ) • G (c i) b :=
    fun i B b hb hbre hBb => by
      funext a x
      simp only [hV, (funext fun a => continuousRep_eq e.isFrame (hb a) (hBb a) :
        continuousRep e.toFun B = b), Pi.smul_apply]
      exact hL1 _ (by simp [(hG.continuous_and_re hb hbre (c i) a).2 x])
  have hline : ∀ i {B b v : Form M}, (∀ a, Continuous (b a)) → (∀ a x, (b a x).re = 0) →
      (∀ a, B a =ᵐ[frameVolume e.toFun] b a) → IsConnection v → ∀ s : ℝ,
        V i (B + s • v) = (8⁻¹ : ℝ) • G (c i) (b + s • v) := fun i B b v hb hbre hBb hv s =>
    hVb i (fun a => (hb a).add ((hv a).1.continuous.const_smul s))
      (fun a x => by simp [hbre, (hv a).2]) fun a => (hBb a).mono fun x hx => by simp [hx]
  have hconn : ∀ {v : Form M}, IsTestVariation (𝓡 3) v → IsConnection v := fun hv a =>
    ⟨(hv a).1, (hv a).2.2⟩
  choose K₁ hK₁0 hK₁ using abs_iteratedDeriv_eval_le P
  choose K₂ hK₂0 hK₂ using norm_iteratedDeriv_grad_le P
  have hl := fun (i : ℕ) {B b v : Form M} (hb : ∀ a, Continuous (b a))
      (hbre : ∀ a x, (b a x).re = 0) (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a)
      (hv : IsConnection v) {R : ℝ} (hR : 0 < R) (hvR : ∀ a x, ‖v a x‖ ≤ R) =>
    hG.line hb hbre hBb hv (hq i) (C := fun j => K₁ j * R ^ j * P.weight (c i))
      (C' := fun j => K₂ j * R ^ j * P.weight (c i))
      (fun j A hA s => hK₁ j (c i) A v R hA hv hR hvR s)
      fun j A hA s a x => hK₂ j (c i) A v R hA hv hR hvR s a x
  have hgrad : ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k, IsFormalL2Gradient (I := 𝓡 3) e.toFun
      (cylinderFunction e.isFrame (fun _ _ => 0) μ (q i)) B (V i B) := fun i B hB v hv => by
    obtain ⟨-, b, hb, hbre, hBb⟩ := exists_continuous_of_mem hk hB₀ hB
    obtain ⟨R, hR, hvR⟩ := (hconn hv).exists_norm_le
    refine (hl i hb hbre hBb (hconn hv) hR hvR).2.2.congr_deriv ?_
    rw [hVb i hb hbre hBb, formPairing_eq (hconn hv · |>.2), l2Inner]
    simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]
    ring
  have hsmooth : ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k, ∀ v, IsTestVariation (𝓡 3) v →
      ContDiff ℝ ∞ (fun s : ℝ => cylinderFunction e.isFrame (fun _ _ => 0) μ (q i) (B + s • v)) ∧
        ∀ j x, ContDiff ℝ ∞ fun s : ℝ => V i (B + s • v) j x := fun i B hB v hv => by
    obtain ⟨-, b, hb, hbre, hBb⟩ := exists_continuous_of_mem hk hB₀ hB
    obtain ⟨R, hR, hvR⟩ := (hconn hv).exists_norm_le
    have h := hl i hb hbre hBb (hconn hv) hR hvR
    refine ⟨h.1.1, fun j x => ?_⟩
    simp only [hline i hb hbre hBb (hconn hv)]
    exact (h.2.1 j x).1.const_smul (8⁻¹ : ℝ)
  have hbound : ∀ n, ∃ C, ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k, ∀ v,
      IsTestVariation (𝓡 3) v → (∀ j x, ‖v j x‖ ≤ 1) →
        |iteratedDeriv n (fun s : ℝ => cylinderFunction e.isFrame (fun _ _ => 0) μ (q i)
          (B + s • v)) 0| ≤ C * P.weight (c i) ∧
        ∀ j x, ‖iteratedDeriv n (fun s : ℝ => V i (B + s • v) j x) 0‖ ≤ C * P.weight (c i) := by
    refine fun n => ⟨max (K₁ n) (K₂ n), fun i B hB v hv hv1 => ?_⟩
    obtain ⟨-, b, hb, hbre, hBb⟩ := exists_continuous_of_mem hk hB₀ hB
    have h := hl i hb hbre hBb (hconn hv) one_pos hv1
    have hw := (P.weight_pos (c i)).le
    refine ⟨(h.1.2 n 0).trans ?_, fun j x => ?_⟩
    · rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    · have h1 := (h.2.1 j x).2 n 0
      simp only [hline i hb hbre hBb (hconn hv), Pi.smul_apply, iteratedDeriv_fun_const_smul_field]
      rw [one_pow, mul_one] at h1
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw))
  have hV1 : ∀ (K₁ : ℝ≥0), ∃ D : ℝ≥0, ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k,
      (∀ a, HasSobolevBound e.isFrame K₁ k (B a)) →
        ∀ a, HasSobolevBound e.isFrame (D * (P.weight (c i)).toNNReal) k (V i B a) := fun K₁ => by
    obtain ⟨D, hD⟩ := hG.exists_hasSobolevBound hk K₁
    refine ⟨D, fun i B hB hBK a => ?_⟩
    obtain ⟨-, b, hb, hbre, hBb⟩ := exists_continuous_of_mem hk hB₀ hB
    rw [hVb i hb hbre hBb]
    exact (hD (c i) hBK hb hbre hBb a).const_smul (by norm_num [abs_of_pos])
  have hmem : ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k,
      MemCovariantL2Sobolev e.isFrame B₀ k fun J : Fin 1 → Fin 3 => V i B (J 0) := fun i B hB => by
    choose K hK using fun a => HasSobolevBound.exists_of_memFrameL2Sobolev
      ((exists_continuous_of_mem hk hB₀ hB).1 a)
    obtain ⟨D, hD⟩ := hV1 (Finset.univ.sup K)
    exact (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).2 fun J =>
      (hD i B hB (fun a => (hK a).mono (Finset.le_sup (Finset.mem_univ a))) (J 0)).memFrameL2Sobolev
  have hbd : ∀ R : ℝ, ∃ K : ℝ, ∀ i, ∀ B ∈ singularConnections e.isFrame B₀ k,
      sobolevEnergy e.isFrame B₀ k (fun J : Fin 1 → Fin 3 => B (J 0) - B₀ (J 0)) ≤
        ENNReal.ofReal R → sobolevEnergy e.isFrame B₀ k (fun J : Fin 1 → Fin 3 => V i B (J 0)) ≤
          ENNReal.ofReal ((K * P.weight (c i)) ^ 2) := fun R => by
    obtain ⟨C₁, hC₁⟩ := exists_hasSobolevBound_of_energy e.isFrame (fun a => (hB₀ a).1) k 1
    obtain ⟨C₂, hC₂⟩ := exists_sobolevEnergy_le e.isFrame (fun a => (hB₀ a).1) k 1
    choose K hK using fun a => HasSobolevBound.exists_of_memFrameL2Sobolev
      (memFrameL2Sobolev_of_contMDiff e.isFrame k (hB₀ a).1)
    set K₀ : ℝ≥0 := (|R| + 1).toNNReal
    obtain ⟨D, hD⟩ := hV1 (C₁ * K₀ + Finset.univ.sup K)
    refine ⟨C₂ * D, fun i B hB hBR => ?_⟩
    have h1 := hC₁ K₀ _ hB.2 (hBR.trans ?_)
    · refine (hC₂ _ _ fun J => hD i B hB (fun a => ?_) (J 0)).trans_eq ?_
      · exact ((h1 fun _ => a).add ((hK a).mono (Finset.le_sup (Finset.mem_univ a)))).congr_ae
          (ae_of_all _ fun x => by simp)
      · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _), NNReal.coe_mul,
          NNReal.coe_mul, Real.coe_toNNReal _ (P.weight_pos (c i)).le, mul_assoc]
    · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        Real.coe_toNNReal _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [le_abs_self R, abs_nonneg R])
  refine ⟨{
    det := fun _ _ => 0
    contMDiff_det := fun _ => contMDiff_const
    density := μ
    cylinder := q
    weight := P.weight ∘ c
    weight_pos := fun i => P.weight_pos (c i)
    gradient := V
    gradient_re := fun i B j x => hL0 _
    gauge_invariant := fun i B hB B' _ h => cylinderFunction_eq_of_isSingularGaugeTransform hk hB₀
      (fun _ => continuous_const) hB h μ (q i)
    isFormalL2Gradient := hgrad
    smooth := hsmooth
    derivative_bound := hbound
    gradient_mem := hmem
    gradient_bound := hbd }, rfl, rfl, rfl, rfl, fun i A hA => ?_⟩
  exact (hVb i (fun a => (hA a).1.continuous) (fun a => (hA a).2) fun a => ae_eq_refl _).trans
    (congrArg _ (hG.eq_grad _ hA))

/-- **A sequence of finitely many cylinder functions** belongs to holonomy perturbation data for the
empty link with the weights `2`. -/
theorem exists_data_of_closed (hk : 3 ≤ k) (hB₀ : IsConnection B₀) {m : ℕ}
    (D : Fin m → Closed.CylinderData M) (c : ℕ → Fin m) (hl : ∀ j, 0 < (D j).l)
    {h : ∀ j, (Fin (D j).l → U2) → ℝ} (hh : ∀ j, IsSmoothClassFunction (h j)) {μ : DiscDensity}
    (hμ : ∀ j z, μ.toFun z = (D j).μ (Complex.orthonormalBasisOneI.repr z))
    (hD : ∀ j (x : Fin (D j).l → U2) (w : Fin (D j).l → ℍ[ℝ]),
      (∀ i, (x i : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (w i)) → h j x = (D j).h w) :
    ∃ (P : PerturbationSpace e) (d : HolonomyPerturbationData e.isFrame B₀ k),
      (∀ j : Fin m, P.data j = D j) ∧ d.det = (fun _ _ => 0) ∧ d.density = μ ∧
        ∀ i, d.weight i = 2 ∧
          d.cylinder i = singularData (D (c i)) (hl (c i)) (h (c i)) (hh (c i)) ∧
            ∀ A, IsConnection A → d.gradient i A = (8⁻¹ : ℝ) • P.grad (c i) A := by
  obtain ⟨P, hP⟩ := FarTopology.InstantonClosed.exists_perturbationSpace_data e D
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := exists_holonomyPerturbationData hk hB₀
    P.toPerturbationFamily (fun i => c i) μ
    (fun i => singularData (D (c i)) (hl (c i)) (h (c i)) (hh (c i))) fun i A hA => by
      rw [hP]
      exact cylinderFunction_singularData (D (c i)) (hl (c i)) (hh (c i)) (hμ (c i)) (hD (c i)) hA
  obtain ⟨d', e1, e2, e3, e4, e5⟩ := d.exists_weight_eq (w := fun _ => 2) (fun _ => two_pos)
    (C := (∑ j : Fin m, P.weight j) / 2) fun i => by
      rw [div_mul_cancel₀ _ (two_ne_zero' ℝ), h4]
      exact Finset.single_le_sum (f := fun j : Fin m => P.weight j)
        (fun j _ => (P.weight_pos j).le) (Finset.mem_univ (c i))
  exact ⟨P, d', hP, e1.trans h1, e2.trans h2, fun i =>
    ⟨by rw [e4], by rw [e3, h3], fun A hA => by rw [e5, h5 _ A hA]⟩⟩

end InstantonFloer
