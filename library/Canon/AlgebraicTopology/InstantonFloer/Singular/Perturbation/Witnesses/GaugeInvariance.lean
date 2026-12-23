/-
Cylinder functions are invariant under gauge transformations of Sobolev class.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.CylinderGradient

/-!
# Gauge invariance of cylinder functions

On a closed framed three-manifold the holonomies of a gauge transform of class `C¹` around the
circles of the solid tori are conjugate, by one element, to those of the connection.  So cylinder
functions are invariant under the gauge transformations of singular connections for the empty link.

* `InstantonFloer.holonomy_gaugeTransform`: the holonomies.
* `InstantonFloer.cylinderFunction_eq_of_isSingularGaugeTransform`: the invariance.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

open FurtherTheory.EmptyLink in
/-- The holonomies of a gauge transform of class `C¹` around the circles of a solid torus are
conjugate by the value of the gauge transformation at the base point. -/
theorem holonomy_gaugeTransform {θ : Fin 3 → M → ℝ} (hθ : ∀ i, Continuous (θ i)) {b : Form M}
    (hb : ∀ a, Continuous (b a)) (hbre : ∀ a x, (b a x).re = 0) {u : M → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 u) (hu1 : ∀ x, ‖u x‖ = 1) (q : CylinderData (𝓡 3) M)
    (j : Fin q.len) (z : ℂ) :
    (holonomy e.isFrame θ (gaugeTransform e u b) fun t => q.loop j t z :
      Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (star (u (q.loop j 0 z))) *
        holonomy e.isFrame θ b (fun t => q.loop j t z) *
          Quaternion.toMatrix (u (q.loop j 0 z)) := by
  set c : ℝ → M := fun t => q.loop j t z
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := (q.contMDiff_loop j).comp
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hu0 : ∀ x, u x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hu1 x])
  have hd : ∀ a, Continuous (e.deriv a u) := fun a =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a).continuous hu le_rfl
  have hb' : ∀ a, Continuous (gaugeTransform e u b a) := fun a =>
    (((hu.continuous.inv₀ hu0).mul (hb a)).mul hu.continuous).add
      ((hu.continuous.inv₀ hu0).mul (hd a))
  have hbre' := re_gaugeTransform (e := e) hu hu1 hbre
  have hv : ∀ i, Continuous fun t => circleSpeed e.isFrame q j i (t, z) := fun i =>
    (continuous_circleSpeed e.isFrame q j i).comp (by fun_prop)
  obtain ⟨w, hw0, hw, hhol⟩ := exists_holonomy_eq e.isFrame hθ hb hbre hc.continuous hv
    fun i t => coeff_velocity_loop e.isFrame q j z i t
  obtain ⟨w', hw0', hw', hhol'⟩ := exists_holonomy_eq e.isFrame hθ hb' hbre' hc.continuous hv
    fun i t => coeff_velocity_loop e.isFrame q j z i t
  have hα : ∀ (A : Form M) t, ∑ i, circleSpeed e.isFrame q j i (t, z) • A i (c t) =
      alongCurve e A c t := fun A t =>
    Finset.sum_congr rfl fun i _ => by rw [← coeff_velocity_loop e.isFrame q j z i t]
  have hh : ∀ t, HasDerivAt (fun t => u (c t)) (deriv (u ∘ c) t) t := fun t =>
    (((hu.mdifferentiableAt one_ne_zero).comp t
      (hc.mdifferentiableAt (by simp))).differentiableAt.hasDerivAt : _)
  have hinv : ∀ x, (u x)⁻¹ = star (u x) := fun x => inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1, mul_one,
      Quaternion.coe_one])
  have hw1 : w' 1 = (u (c 1))⁻¹ * w 1 * u (c 0) := by
    have h1 : ∀ t, HasDerivAt (fun t => (u (c t))⁻¹ * w t * u (c 0))
        (-(∑ i, circleSpeed e.isFrame q j i (t, z) • gaugeTransform e u b i (c t)) *
          ((u (c t))⁻¹ * w t * u (c 0))) t := fun t => by
      have hd1 : HasDerivAt (fun s => (u (c s))⁻¹)
          (-((u (c t))⁻¹ * deriv (u ∘ c) t * (u (c t))⁻¹)) t :=
        ((hasFDerivAt_inv' (hu0 (c t))).comp_hasDerivAt (f := fun t => u (c t)) t
          (hh t)).congr_deriv (by simp)
      refine ((hd1.mul (hw t)).mul_const (u (c 0))).congr_deriv ?_
      rw [hα, hα, alongCurve_gaugeTransform e u b c t (hu.mdifferentiableAt one_ne_zero)
        (hc.mdifferentiableAt (by simp))]
      have := hu0 (c t)
      simp [mul_assoc, add_mul, this]
    have hre' : ∀ t, (∑ i, circleSpeed e.isFrame q j i (t, z) •
        gaugeTransform e u b i (c t)).re = 0 := fun t => by simp [Fin.sum_univ_three, hbre']
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (norm_imaginaryTransport_sub_le hre' hre'
      (by simp [hw0, hu0]) h1 hw0' hw' (δ := 0) fun t _ => by simp))
  have hc1 : c 1 = c 0 := by simpa using q.periodic j z 0
  rw [show (holonomy e.isFrame θ (gaugeTransform e u b) fun t => q.loop j t z :
    Matrix (Fin 2) (Fin 2) ℂ) = _ from hhol', show (holonomy e.isFrame θ b fun t => q.loop j t z :
      Matrix (Fin 2) (Fin 2) ℂ) = _ from hhol, hw1, hc1, hinv, map_mul, map_mul, Matrix.mul_smul,
    Matrix.smul_mul]

variable [MeasurableSpace M] [BorelSpace M]

open FurtherTheory.EmptyLink in
/-- **Cylinder functions are invariant** under gauge transformations of class `C¹`. -/
theorem cylinderFunction_gaugeTransform {θ : Fin 3 → M → ℝ} (hθ : ∀ i, Continuous (θ i))
    {B B' b : Form M} (hb : ∀ a, Continuous (b a)) (hbre : ∀ a x, (b a x).re = 0) {u : M → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a)
    (hB' : ∀ a, B' a =ᵐ[frameVolume e.toFun] gaugeTransform e u b a) (μ : DiscDensity)
    (q : CylinderData (𝓡 3) M) :
    cylinderFunction e.isFrame θ μ q B = cylinderFunction e.isFrame θ μ q B' := by
  have hu0 : ∀ x, u x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hu1 x])
  have hb' : ∀ a, Continuous (gaugeTransform e u b a) := fun a =>
    (((hu.continuous.inv₀ hu0).mul (hb a)).mul hu.continuous).add
      ((hu.continuous.inv₀ hu0).mul (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a).continuous hu le_rfl))
  have hrep : continuousRep e.toFun B = b :=
    funext fun a => continuousRep_eq e.isFrame (hb a) (hBb a)
  have hrep' : continuousRep e.toFun B' = gaugeTransform e u b :=
    funext fun a => continuousRep_eq e.isFrame (hb' a) (hB' a)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hrep, hrep']
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · set j₀ : Fin q.len := ⟨0, q.len_pos⟩
    set g : U2 := ⟨_, (Quaternion.toMatrix_mem_specialUnitaryGroup
      (q := star (u (q.loop j₀ 0 z))) (by rw [norm_star, hu1])).1⟩ with hg
    rw [← q.isSmoothClassFunction.1 g]
    congr 2
    funext j
    refine Subtype.ext ?_
    rw [holonomy_gaugeTransform hθ hb hbre hu hu1 q j z, q.loop_zero j j₀ z hz]
    simp only [hg, Submonoid.coe_mul, Matrix.UnitaryGroup.inv_val]
    rw [← Quaternion.toMatrix_star, star_star]
  · rw [image_eq_zero_of_notMem_tsupport fun h =>
      absurd (mem_ball_zero_iff.1 (μ.tsupport_subset h)) hz.not_gt, mul_zero, mul_zero]

variable [T2Space M] [CompactSpace M] {B₀ B B' : Form M} {k : ℕ}

open FurtherTheory.EmptyLink

/-- Singular connections of class `L²_k`, `3 ≤ k`, have continuous imaginary representatives. -/
theorem exists_continuous_of_mem (hk : 3 ≤ k) (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) :
    (∀ a, MemFrameL2Sobolev e.isFrame k (B a)) ∧ ∃ b : Form M, (∀ a, Continuous (b a)) ∧
      (∀ a x, (b a x).re = 0) ∧ ∀ a, B a =ᵐ[frameVolume e.toFun] b a := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hBk : ∀ a, MemFrameL2Sobolev e.isFrame k (B a) := fun a =>
    (((memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).1 hB.2 fun _ => a).add
      (memFrameL2Sobolev_of_contMDiff e.isFrame k (hB₀ a).1)).congr_ae
        (ae_of_all _ fun x => by simp)
  choose b hb hBb using fun a => exists_contMDiff_ae_eq_of_memFrameL2Sobolev e.isFrame 0
    (memFrameL2Sobolev_mono (by simpa using hk) (hBk a))
  refine ⟨hBk, b, fun a => (hb a).continuous, fun a => congrFun
    (((Quaternion.continuous_re.comp (hb a).continuous).ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 ?_), hBb⟩
  filter_upwards [hB.1 a, hBb a] with x hx hbx
  simpa [← hbx] using hx

/-- **Cylinder functions are invariant** under gauge transformations of class `L²_{k+1}`. -/
theorem cylinderFunction_eq_of_isSingularGaugeTransform (hk : 3 ≤ k) (hB₀ : IsConnection B₀)
    {θ : Fin 3 → M → ℝ} (hθ : ∀ i, Continuous (θ i)) (hB : B ∈ singularConnections e.isFrame B₀ k)
    (h : IsSingularGaugeTransform e.isFrame B₀ k B B') (μ : DiscDensity)
    (q : CylinderData (𝓡 3) M) :
    cylinderFunction e.isFrame θ μ q B = cylinderFunction e.isFrame θ μ q B' := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  obtain ⟨-, b, hb, hbre, hBb⟩ := exists_continuous_of_mem hk hB₀ hB
  obtain ⟨g, D, hg1, hgD, hD, hB'⟩ := (isSingularGaugeTransform_iff fun a => (hB₀ a).1).1 h
  obtain ⟨u, hu, hgu⟩ := exists_contMDiff_ae_eq_of_memFrameL2Sobolev e.isFrame 1
    (memFrameL2Sobolev_mono (by simpa using hk)
      (show MemFrameL2Sobolev e.isFrame (k + 1) g from
        ⟨memLp_two_of_norm_eq_one hg1 (hgD 0), D, fun a => ⟨hgD a, hD a⟩⟩))
  have hu1 : ∀ x, ‖u x‖ = 1 := congrFun ((hu.continuous.norm.ae_eq_iff_eq (frameVolume e.toFun)
    continuous_const).1 (by filter_upwards [hg1, hgu] with x hx hux; rwa [← hux]))
  refine cylinderFunction_gaugeTransform hθ hb hbre (by exact_mod_cast hu) hu1 hBb (fun a => ?_) μ q
  filter_upwards [hB' a, hgu, hBb a, ((hgD a).congr hgu (ae_eq_refl _)).ae_eq
    (isWeakFrameDeriv_frameDeriv e.isFrame a (by exact_mod_cast hu))] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

end InstantonFloer
