/-
Zeros of a map on the product of two surfaces near a point.
-/
import Canon.Lemmas.EmbeddedContact.Ends.SmallCircles
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.Manifold.SignedZeros.Parts
import Canon.Lemmas.Manifold.SignedZeros.Polydisc

/-!
# Zeros over a graph

On the product of two surfaces let a map be `(η - A ζ, B ζ)` in the coordinates `ζ` and `η` near a
point.  If `B` has an isolated zero there, then its order is the number of zeros of the map on small
polydiscs.

## Main results

* `EmbeddedContact.exists_hasZeroNumber_graph`
-/

open Complex Filter Module Set SignedZeros Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

/-- Dilations of two complex numbers and their exchange keep the orientation. -/
theorem det_prodMap_comp_prodComm (r R : ℝ) :
    (((r • ContinuousLinearMap.id ℝ ℂ).prodMap (R • ContinuousLinearMap.id ℝ ℂ)).comp
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ)).det = r ^ 2 * R ^ 2 := by
  have h1 (c : ℝ) : LinearMap.det
      ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = c ^ 2 := by
    have h2 := LinearMap.det_smul c (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rwa [LinearMap.det_id, mul_one, finrank_real_complex] at h2
  refine (map_mul LinearMap.det _ _).trans ((congrArg _ det_prodComm).trans ?_)
  rw [mul_one, ← h1, ← h1]
  exact LinearMap.det_prodMap _ _

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']

/-- **The number of zeros over a graph** near a point. -/
theorem exists_hasZeroNumber_graph (z : D) (w : D') {A B : ℂ → ℂ}
    (hA : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), ContinuousAt A ζ)
    (hB : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), ContinuousAt B ζ) (hA0 : A (chartAt ℂ z z) = chartAt ℂ w w)
    {m : ℤ} (hm : HasOrder B (chartAt ℂ z z) m) {f : D × D' → ℂ × ℂ}
    (hf : ∀ᶠ p in 𝓝 (chartAt ℂ z z, chartAt ℂ w w),
      f ((chartAt ℂ z).symm p.1, (chartAt ℂ w).symm p.2) = (p.2 - A p.1, B p.1))
    {N : Set (D × D')} (hN : N ∈ 𝓝 (z, w)) :
    ∃ Ω ⊆ N, IsOpen Ω ∧ (z, w) ∈ Ω ∧ HasZeroNumber pairChart Ω f m := by
  set a := chartAt ℂ z z
  set b := chartAt ℂ w w
  let κ : OpenPartialHomeomorph (D × D') (ℂ × ℂ) := pairChart (z, w)
  have hκ : (z, w) ∈ κ.source := ⟨mem_chart_source ℂ z, mem_chart_source ℂ w⟩
  have hT : ∀ᶠ p in 𝓝 (a, b), p ∈ κ.target ∧ κ.symm p ∈ N := (κ.open_target.eventually_mem
    (κ.map_source hκ)).and ((κ.tendsto_symm hκ).eventually_mem hN)
  obtain ⟨R, hR, hTR⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hT.and hf).and ((hA.and hB).prod_inl_nhds b))
  have hAR : ∀ᶠ ζ in 𝓝 a, ‖A ζ - b‖ < R :=
    (hA.self_of_nhds.sub continuousAt_const).norm.eventually_lt continuousAt_const (by
      show ‖A a - b‖ < R
      rwa [hA0, sub_self, norm_zero])
  obtain ⟨r₀, hr₀, hAr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hAR
  obtain ⟨r, hw, hr, hrr⟩ := ((Ends.eventually_hasWinding_of_hasOrder hm).and
    (Ioo_mem_nhdsGT (lt_min hR hr₀))).exists
  have hrR := hrr.le.trans (min_le_left _ _)
  have hrr₀ := hrr.le.trans (min_le_right _ _)
  let V : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  let M : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (r • ContinuousLinearMap.id ℝ ℂ).prodMap (R • ContinuousLinearMap.id ℝ ℂ)
  let Φ (p : ℂ × ℂ) : ℂ × ℂ := (a, b) + M p
  have hΦ (p : ℂ × ℂ) : Φ p = (a + r * p.1, b + R * p.2) :=
    Prod.ext (by simp [Φ, M]) (by simp [Φ, M])
  have hr1 {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖r * x‖ ≤ r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  have hR1 {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖R * x‖ ≤ R := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hx
  have hΦR {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1) (h2 : ‖p.2‖ ≤ 1) : Φ p ∈ Metric.closedBall (a, b) R := by
    rw [hΦ, mem_closedBall_iff_norm, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
    exact max_le ((hr1 h1).trans hrR) (hR1 h2)
  have hin {p : ℂ × ℂ} (hp : p ∈ V) := hTR (hΦR hp.1.le hp.2.le)
  have hc {x : ℂ} (hx : ‖x‖ ≤ 1) : ContinuousAt A (a + r * x) ∧ ContinuousAt B (a + r * x) := by
    have h1 := (hTR (hΦR (p := (x, 0)) hx (by simp))).2
    rwa [hΦ] at h1
  have h1 : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) V
      (fun p => (B (a + r * p.1), b + R * p.2 - A (a + r * p.1))) (m * 1) := by
    refine hasZeroNumber_mul (a := fun p => B (a + r * p.1))
      (b := fun p => b + R * p.2 - A (a + r * p.1)) ?_ ?_ ?_ ?_ hw ?_
    · exact fun p hp => ((hc hp.1).2.comp (f := fun p : ℂ × ℂ => a + r * p.1)
        (by fun_prop)).continuousWithinAt
    · exact fun p hp => ((by fun_prop : ContinuousAt (fun p : ℂ × ℂ => b + R * p.2) p).sub
        ((hc hp.1).1.comp (f := fun p : ℂ × ℂ => a + r * p.1) (by fun_prop))).continuousWithinAt
    · intro p h1 _
      obtain ⟨θ, hθ⟩ := (norm_eq_one_iff _).1 h1
      have h2 := hw.1 (θ / (2 * π))
      have h3 : (2 * π * (θ / (2 * π) : ℝ) * I : ℂ) = θ * I := by
        push_cast
        field_simp
      dsimp only at h2
      rwa [h3, hθ] at h2
    · intro p h1 h2 h3
      have h4 := hAr (x := a + r * p.1) (by simpa using (hr1 h1).trans hrr₀)
      rw [← sub_eq_zero.1 h3, add_sub_cancel_left, norm_mul, h2, norm_real,
        Real.norm_of_nonneg hR.le, mul_one] at h4
      exact h4.false
    · have h2 (t : ℝ) : b + R * exp (2 * π * t * I) - A (a + r * 0) = R * exp (2 * π * t * I) := by
        rw [mul_zero, add_zero, hA0, add_sub_cancel_left]
      simp only [h2]
      refine ⟨fun t => mul_ne_zero (by simpa using hR.ne') (exp_ne_zero _), id, continuous_id,
        fun t => ?_, by simp⟩
      have h3 : ‖exp (2 * π * t * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (2 * π * t)
      rw [norm_mul, h3, norm_real, Real.norm_of_nonneg hR.le, mul_one, id]
  let L := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hdet (p : ℂ × ℂ) : 0 < ((fderiv ℝ Φ p).comp (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ)).det := by
    rw [((M.hasFDerivAt (x := p)).const_add (a, b)).fderiv]
    exact (by positivity : 0 < r ^ 2 * R ^ 2).trans_eq (det_prodMap_comp_prodComm r R).symm
  have hΦs : ContDiffOn ℝ ∞ Φ V := (contDiff_const.add M.contDiff).contDiffOn
  have hΦt : MapsTo Φ V κ.target := fun p hp => (hin hp).1.1.1
  have h2 := isOrientedAtlas_pairChart.hasZeroNumber_image (f := f) (z, w) L hV hΦs
    (fun p _ q _ h => ?_) hΦt one_ne_zero (fun p _ => sign_pos (hdet p)) (fun p hp => ?_) h1
  · refine ⟨κ.symm '' (Φ '' V), ?_, isOpen_image_of_det_ne_zero L hV hΦs
      (fun p _ => (hdet p).ne') hΦt, ?_, by simpa using h2⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact (hin hp).1.1.2
    · exact ⟨(a, b), ⟨0, by simp [V], by simp [Φ]⟩, κ.left_inv hκ⟩
  · rw [hΦ, hΦ] at h
    simpa [hr.ne', hR.ne', Prod.ext_iff] using h
  · have h3 := (hin hp).1.2
    rw [hΦ] at h3 ⊢
    exact h3

end EmbeddedContact
