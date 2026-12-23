/-
Functions on the cylinder with bounded Cauchy-Riemann derivative are compact over bounded parts.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderSpace
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Modulus
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Rellich
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Compactness on the cylinder

The fields on the cylinder are equicontinuous.  So potentials that tend to zero at both ends are
limits of operators of finite rank.

## Main results

* `FarFloer.Taubes.isRellich_cylinderSpace`
-/

open Set Filter Metric Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- The point of `ℝ × S¹` with the coordinates `s` and `t`. -/
private def wrap (q : ℝ × ℝ) : ℝ × Circle := (q.1, Circle.exp (2 * Real.pi * q.2))

private theorem wrap_eq_iff {q q' : ℝ × ℝ} (h : wrap q = wrap q') :
    ∃ n : ℤ, q = (q'.1, q'.2 + n) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  refine ⟨n, Prod.ext h1 ?_⟩
  have h3 : 2 * Real.pi * (q.2 - (q'.2 + n)) = 0 := by linear_combination hn
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))

private theorem contMDiff_wrap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ wrap :=
  contDiff_fst.contMDiff.prodMk (contMDiff_circleExp.comp
    (contDiff_const.mul contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2).contMDiff)

private theorem isOpenMap_wrap : IsOpenMap wrap := by
  have h : IsOpenMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  exact IsOpenMap.id.prodMap h

/-- The fields are equicontinuous. -/
theorem exists_forall_dist_lt_cylinderSpace (x : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, dist y x < δ → ∀ w : cylinderSpace.fields,
      ‖w.1.1 y - w.1.1 x‖ ≤ ε * ‖w‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_dist_lt_norm_sub_le (isCompact_closedBall x 1) isOpen_univ
    (subset_univ _) hε
  refine ⟨min δ 1, by positivity, fun y hy w => ?_⟩
  refine TestSpace.fields_induction (p := fun w => ‖w.1 y - w.1 x‖ ≤ ε * ‖w‖) ?_ (fun f => ?_) w.2
  · exact isClosed_le (((BoundedMap.continuous_apply y).comp continuous_fst).sub
      ((BoundedMap.continuous_apply x).comp continuous_fst)).norm
      (continuous_const.mul continuous_norm)
  · set N := ‖cylinderSpace.graph f‖
    have h1 : ∀ q, ‖f.1 q‖ ≤ N := fun q =>
      ((cylinderSpace.graph f).1.norm_apply_le q).trans (norm_fst_le _)
    have h2 : ∀ q : ℝ × ℝ, ‖dbarField (fun s t => f.1 (s, t)) q.1 q.2‖ ≤ N := fun q =>
      ((cylinderSpace.graph f).2.norm_apply_le q).trans (norm_snd_le _)
    rcases (norm_nonneg _ : 0 ≤ N).eq_or_lt with hN | hN
    · have h3 : ∀ q, f.1 q = 0 := fun q => norm_le_zero_iff.1 ((h1 q).trans_eq hN.symm)
      change ‖f.1 y - f.1 x‖ ≤ ε * N
      rw [h3, h3, sub_zero, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
    · have h3 : ∀ z : ℂ, ‖((N⁻¹ : ℝ) : ℂ) * z‖ = ‖z‖ / N := fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      have h4 := h (fun s t => ((N⁻¹ : ℝ) : ℂ) * f.1 (s, t))
        (contDiff_const.mul f.2.1.smooth).contDiffOn
        (fun q _ => (h3 _).trans_le ((div_le_one hN).2 (h1 q)))
        (fun q _ => by
          rw [dbarField_const_mul]
          exact (h3 _).trans_le ((div_le_one hN).2 (h2 q)))
        y (mem_closedBall.2 (hy.le.trans (min_le_right _ _))) x (mem_closedBall_self zero_le_one)
        (hy.trans_le (min_le_left _ _))
      rw [← mul_sub, h3, div_le_iff₀ hN] at h4
      exact h4

/-- Fields are periodic. -/
theorem cylinderSpace_apply_add_int {w : Bounded (ℝ × ℝ) × Bounded (ℝ × ℝ)}
    (hw : w ∈ cylinderSpace.fields) (s t : ℝ) (n : ℤ) : w.1 (s, t + n) = w.1 (s, t) :=
  TestSpace.fields_induction (p := fun w => w.1 (s, t + n) = w.1 (s, t))
    (isClosed_eq ((BoundedMap.continuous_apply _).comp continuous_fst)
      ((BoundedMap.continuous_apply _).comp continuous_fst))
    (fun f => by simpa using (f.2.1.periodic s).int_mul n t) hw

/-- **Compactness** on the cylinder. -/
theorem isRellich_cylinderSpace : cylinderSpace.IsRellich cylinderEnds := by
  refine TestSpace.isRellich_of_equicontinuous (𝓘(ℝ).prod (𝓡 1)) (π := wrap) isOpen_univ
    (fun ρ hρ hc _ c => ?_) (fun m _ ε hε => ?_) fun K hK => ?_
  · refine ⟨⟨?_, fun s t => ?_⟩, ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp (hρ.comp contMDiff_wrap).contDiff).mul contDiff_const
    · have h1 : wrap (s, t + 1) = wrap (s, t) := Prod.ext rfl (Circle.exp_eq_exp.2 ⟨1, by
        push_cast
        ring⟩)
      exact congrArg (fun m => (ρ m : ℂ) * c) h1
    · obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_fst).isBounded.exists_norm_le
      refine ⟨R, fun s t hs => ?_⟩
      have h1 : ρ (wrap (s, t)) = 0 := by
        by_contra h1
        exact hs.not_ge (hR s ⟨_, subset_tsupport _ h1, rfl⟩)
      change (ρ (wrap (s, t)) : ℂ) * c = 0
      rw [h1, Complex.ofReal_zero, zero_mul]
  · obtain ⟨x, rfl⟩ : ∃ x, wrap x = m :=
      ⟨(m.1, Complex.arg m.2 / (2 * Real.pi)), Prod.ext rfl (by
        rw [wrap, mul_div_cancel₀ _ (by positivity), Circle.exp_arg])⟩
    obtain ⟨δ, hδ, h⟩ := exists_forall_dist_lt_cylinderSpace x hε
    refine ⟨x, ?_⟩
    filter_upwards [isOpenMap_wrap.image_mem_nhds (ball_mem_nhds x hδ)] with m' ⟨y, hy, h1⟩ z hz w
    obtain ⟨n, rfl⟩ := wrap_eq_iff (hz.trans h1.symm)
    rw [cylinderSpace_apply_add_int w.2]
    exact h y hy w
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 hK)
    refine ⟨Icc (-R) R ×ˢ univ, isCompact_Icc.prod isCompact_univ, subset_univ _, fun x hx =>
      ⟨abs_le.1 (le_of_not_gt fun h => hR _ h.le x rfl hx), mem_univ _⟩⟩

end FarFloer.Taubes
