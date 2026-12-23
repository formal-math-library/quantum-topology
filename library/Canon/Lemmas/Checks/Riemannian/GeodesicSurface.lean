/-
The sectional curvature as the curvature of a surface swept by geodesics.
-/
import Canon.Lemmas.Checks.Riemannian.GaussEquation
import Canon.Lemmas.Riemannian.Geodesic.Exponential

/-!
# The sectional curvature of a surface swept by geodesics

Milne, in his introduction to Shimura varieties (page 9), defines the sectional curvature of a
Riemannian manifold at a point `p`, for a plane `P` of tangent vectors, as the curvature of the
surface that the geodesics tangent to `P` sweep out.  The definition
`Riemannian.sectionalCurvature` uses the curvature tensor instead.  This file shows that both
give the same number: the surface exists, and the second fundamental form vanishes at `p`.

## Main statements

* `Checks.IsSweptByGeodesics.secondForm_zero`: a map that takes the lines through the origin to
  geodesics has no second fundamental form at the origin.
* `Checks.IsSweptByGeodesics.sectionalCurvature_eq`: the curvature of such a surface at the
  origin.
* `Checks.exists_isSweptByGeodesics_and_forall_sectionalCurvature_eq`: the surface swept by the
  geodesics tangent to `P` exists, and its curvature is the sectional curvature.
-/

open Filter Metric Riemannian Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : F → F →L[ℝ] F →L[ℝ] ℝ} {V : Set F} {P : Submodule ℝ F} {s : P → F} {r : ℝ}

/-- The map `s` from the ball of radius `r` in the plane `P` sweeps out the geodesics tangent to
`P`: it is smooth, and takes the line through a vector to the geodesic which starts with this
vector as velocity. -/
structure IsSweptByGeodesics (g : F → F →L[ℝ] F →L[ℝ] ℝ) (V : Set F) (r : ℝ) (s : P → F) :
    Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ s (ball 0 r)
  /-- The lines through the origin go to geodesics. -/
  geodesic : ∀ v : P, IsGeodesicOn g V (fun t : ℝ => s (t • v)) {t | t • v ∈ ball 0 r}
  /-- The geodesic has the given velocity at the origin. -/
  deriv_zero : ∀ v : P, deriv (fun t : ℝ => s (t • v)) 0 = v

namespace IsSweptByGeodesics

omit [FiniteDimensional ℝ F] in
/-- The derivative at the origin is the inclusion of the plane. -/
theorem fderiv_zero (h : IsSweptByGeodesics g V r s) (v : P) : fderiv ℝ s 0 v = v := by
  have hd : HasFDerivAt s (fderiv ℝ s 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact ((h.contDiffOn.contDiffAt (ball_mem_nhds _ h.pos)).differentiableAt
      (by simp)).hasFDerivAt
  rw [← h.deriv_zero v]
  exact (hd.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => t • v)
    (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)).deriv.symm

omit [FiniteDimensional ℝ F] in
/-- The second derivative at the origin, by the geodesic equation. -/
theorem fderiv_fderiv_zero (h : IsSweptByGeodesics g V r s) (v : P) :
    fderiv ℝ (fderiv ℝ s) 0 v v = -christoffel g (s 0) v v := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • v) v t := fun t => by
    simpa using (hasDerivAt_id t).smul_const v
  have h0 : (0 : ℝ) ∈ {t : ℝ | t • v ∈ ball (0 : P) r} := by simpa using h.pos
  have hd : ∀ t ∈ {t : ℝ | t • v ∈ ball (0 : P) r},
      deriv (fun t : ℝ => s (t • v)) t = fderiv ℝ s (t • v) v := fun t ht =>
    ((((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t (hl t)).deriv
  have h2 : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (((h.contDiffOn.contDiffAt (ball_mem_nhds _ h.pos)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ s (t • v) v) (fderiv ℝ (fderiv ℝ s) 0 v v) 0 := by
    have h5 := h2.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => t • v) (hl 0)
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5
  have h4 := ((h.geodesic v).hasDerivAt_deriv 0 h0).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((h.geodesic v).isOpen.mem_nhds h0) fun t ht => (hd t ht).symm)
  rw [h3.unique h4, h.deriv_zero v, zero_smul]

/-- The map is an immersion near the origin, so it induces a metric there. -/
theorem exists_isMetricOn (h : IsSweptByGeodesics g V r s) (hg : IsMetricOn g V) :
    ∃ U ⊆ ball (0 : P) r, (0 : P) ∈ U ∧ MapsTo s U V ∧ IsMetricOn (inducedMetric g s) U := by
  have hd : ContinuousOn (fderiv ℝ s) (ball 0 r) :=
    (h.contDiffOn.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn
  have hU := hd.isOpen_inter_preimage isOpen_ball
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := P) (F := F))
  have hV : MapsTo s (ball 0 r) V := fun z hz => by
    simpa using (h.geodesic z).mem 1 (by simpa using hz)
  have h0 : Function.Injective (fderiv ℝ s 0) := fun u v huv => by
    rw [h.fderiv_zero, h.fderiv_zero] at huv
    exact Subtype.ext huv
  exact ⟨_, inter_subset_left, ⟨mem_ball_self h.pos, h0⟩, hV.mono_left inter_subset_left,
    isMetricOn_inducedMetric hg hU (h.contDiffOn.mono inter_subset_left)
      (hV.mono_left inter_subset_left) fun z hz => hz.2⟩

/-- **A surface swept by geodesics has no second fundamental form at the origin.** -/
theorem secondForm_zero (h : IsSweptByGeodesics g V r s) (hg : IsMetricOn g V) (u v : P) :
    secondForm g s 0 u v = 0 := by
  obtain ⟨U, hUr, h0, hUV, hm⟩ := h.exists_isMetricOn hg
  have hs : ContDiffAt ℝ 2 s 0 := (h.contDiffOn.contDiffAt (ball_mem_nhds _ h.pos)).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hq : ∀ w : P, fderiv ℝ (fderiv ℝ s) 0 w w + christoffelCLM g (s 0) w w = 0 := fun w => by
    rw [h.fderiv_fderiv_zero, christoffelCLM_apply, neg_add_cancel]
  have hB : fderiv ℝ (fderiv ℝ s) 0 u v + christoffelCLM g (s 0) u v = 0 := by
    have h1 := hq (u + v)
    have h2 := (hs.isSymmSndFDerivAt (by simp)).eq v u
    have h3 : christoffelCLM g (s 0) v u = christoffelCLM g (s 0) u v :=
      christoffel_comm hg.symm _ _ _
    have h4 := hq u
    have h5 := hq v
    simp only [map_add, add_apply, Submodule.coe_add] at h1
    rw [h2, h3] at h1
    have h6 : (2 : ℝ) • (fderiv ℝ (fderiv ℝ s) 0 u v + christoffelCLM g (s 0) u v) = 0 := by
      linear_combination (norm := module) h1 - h4 - h5
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have hN : secondForm g s 0 u v = fderiv ℝ s 0 (-christoffel (inducedMetric g s) 0 u v) := by
    rw [christoffelCLM_apply] at hB
    rw [secondForm, h.fderiv_zero u, h.fderiv_zero v, hB, zero_sub, map_neg]
  by_contra hne
  have := hg.pos _ (hUV h0) _ hne
  nth_rw 2 [hN] at this
  exact this.ne' (apply_secondForm_fderiv hg hm h0 (hUV h0) hs u v _)

/-- The curvature at the origin of a surface swept by geodesics is the sectional curvature. -/
theorem sectionalCurvature_eq (h : IsSweptByGeodesics g V r s) (hg : IsMetricOn g V) (u v : P) :
    sectionalCurvature (inducedMetric g s) 0 u v = sectionalCurvature g (s 0) u v := by
  obtain ⟨U, hUr, h0, hUV, hm⟩ := h.exists_isMetricOn hg
  rw [sectionalCurvature_inducedMetric hg hm h0 hUV (h.contDiffOn.mono hUr), h.fderiv_zero,
    h.fderiv_zero]
  simp [h.secondForm_zero hg]

end IsSweptByGeodesics

/-- **The sectional curvature of a plane is the curvature of the surface swept by the geodesics
tangent to it.** The surface exists, and every such surface has this curvature. -/
theorem exists_isSweptByGeodesics_and_forall_sectionalCurvature_eq (hg : IsMetricOn g V) {p : F}
    (hp : p ∈ V) (P : Submodule ℝ F) :
    (∃ (r : ℝ) (s : P → F), IsSweptByGeodesics g V r s ∧ s 0 = p ∧ InjOn s (ball 0 r)) ∧
      ∀ (r : ℝ) (s : P → F), IsSweptByGeodesics g V r s → s 0 = p → ∀ u v : P,
        sectionalCurvature g p u v = sectionalCurvature (inducedMetric g s) 0 u v := by
  refine ⟨?_, fun r s hs h0 u v => by rw [hs.sectionalCurvature_eq hg, h0]⟩
  obtain ⟨r, Ex, Lg, h⟩ := exists_isExpNear hg hp
  have hp' : p ∈ ball p r := mem_ball_self h.pos
  have hb : ∀ v : P, v ∈ ball (0 : P) r ↔ (v : F) ∈ ball (0 : F) r := fun v => by simp
  refine ⟨r, fun v => Ex (p, v), ⟨h.pos, ?_, fun v => ?_, fun v => ?_⟩, ?_, fun u hu v hv huv => ?_⟩
  · exact (h.contDiffOn_right hp').comp P.subtypeL.contDiff.contDiffOn fun v hv => (hb v).1 hv
  · simpa [hb] using h.geodesic p hp' v
  · simpa using h.deriv_zero p hp' v
  · simpa using h.map_zero p hp'
  · have h1 := h.log_exp (p, u) ⟨hp', (hb u).1 hu⟩
    have h2 := h.log_exp (p, v) ⟨hp', (hb v).1 hv⟩
    simp only at huv h1 h2
    exact Subtype.ext (h1.symm.trans (huv ▸ h2))

end Checks
