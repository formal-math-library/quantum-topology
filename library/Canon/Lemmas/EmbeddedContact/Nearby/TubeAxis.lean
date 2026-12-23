/-
The almost complex structure of a symplectisation along a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds
import Canon.Lemmas.EmbeddedContact.Nearby.FramedTerm
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# The axis of a tube about a closed orbit

On the axis of a contact tube about a closed orbit, the almost complex structure of the
symplectisation is standard in the coordinates of the tube.

## Main results

* `EmbeddedContact.tubeStructure_axis`: the structure on the axis.
* `EmbeddedContact.coprod_complexLine_axis`: the planes of the cylinder over the orbit.
* `EmbeddedContact.exists_tubeCoordinates`: the coordinates of the tube as functions on a chart.
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
  (hα : IsContactForm o α) (h : IsContactTube α τ ρ Ψ H)
include hα h

/-- On the axis the coordinates of the tube are regular. -/
theorem isInvertible_tubeDeriv_axis (t : ℝ) : (tubeDeriv 1 Ψ (t, 0)).IsInvertible :=
  isInvertible_tubeDeriv fun v v' hv => by
    rw [tubeDeriv_apply, tubeDeriv_apply, one_mul, one_mul, Prod.ext_iff] at hv
    exact Prod.ext hv.1 ((h.bijective_modelDeriv hα t).1 hv.2)

/-- The coordinates of a tube as functions on a chart. -/
theorem exists_tubeCoordinates (hτ : 0 < τ) {x₀ : M} {s : ℝ}
    (hx : Ψ (s, 0) ∈ (extChartAt (𝓡 3) x₀).source) : ∃ g : Space → ℝ × ℂ,
      g (extChartAt (𝓡 3) x₀ (Ψ (s, 0))) = (s, 0) ∧
      ContDiffAt ℝ ∞ g (extChartAt (𝓡 3) x₀ (Ψ (s, 0))) ∧
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 3) x₀ (Ψ (s, 0))), ‖(g y).2‖ < ρ ∧
        Ψ (g y) ∈ (extChartAt (𝓡 3) x₀).source ∧ (tubeDeriv 1 Ψ (g y)).IsInvertible ∧
          extChartAt (𝓡 3) x₀ (Ψ (g y)) = y := by
  obtain ⟨r, ⟨hr, hrρ⟩, hi⟩ := exists_forall_isInvertible_tubeDeriv hα h hτ
  have hx' := hx
  rw [extChartAt_source] at hx'
  have hs := h.contMDiffAt (h.norm_axis_lt s)
  have hf : ContDiffAt ℝ ∞ (fun q => extChartAt (𝓡 3) x₀ (Ψ q)) (s, 0) :=
    ((contMDiffAt_extChartAt' hx').comp (s, (0 : ℂ)) hs).contDiffAt
  have h1 := (isInvertible_chartTubeDeriv_iff (hs.mdifferentiableAt (by simp)) hx).2
    (hi (s, 0) (by simpa using hr.le))
  have hbij : Function.Bijective (fderiv ℝ (fun q => extChartAt (𝓡 3) x₀ (Ψ q)) (s, 0)) := by
    refine ⟨fun a b hab => (Prod.ext_iff.1 (h1.injective (a₁ := (0, a)) (a₂ := (0, b)) ?_)).2,
      fun y => ?_⟩
    · exact Prod.ext rfl hab
    · obtain ⟨a, ha⟩ := h1.surjective (0, y)
      exact ⟨a.2, (Prod.ext_iff.1 ha).2⟩
  obtain ⟨g, hg, hgs, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    hf.contMDiffAt (by rwa [mfderiv_eq_fderiv])
  have hgc : Tendsto g (𝓝 (extChartAt (𝓡 3) x₀ (Ψ (s, 0)))) (𝓝 (s, 0)) := by
    have h2 := hgs.continuousAt.tendsto
    rwa [hg] at h2
  refine ⟨g, hg, hgs.contDiffAt, ?_⟩
  have h2 : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, 0), ‖q.2‖ < r :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [hgr, hgc.eventually h2, hgc.eventually (hs.continuousAt.eventually
    ((isOpen_extChartAt_source x₀).mem_nhds hx))] with y h3 h4 h5
  exact ⟨h4.trans hrρ, h5, hi _ h4.le, h3⟩

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  (hJ : IsCompatibleStructure α J)
  (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
include hJ hΨJ

/-- On the axis the structure of the symplectisation is standard. -/
theorem complexStructure_tubeDeriv (t : ℝ) (a : ℝ × ℝ × ℂ) :
    complexStructure α J (Ψ (t, 0)) (tubeDeriv 1 Ψ (t, 0) a) =
      tubeDeriv 1 Ψ (t, 0) (-a.2.1, a.1, I * a.2.2) := by
  have h1 : complexStructure α J (Ψ (t, 0)) (tubeDeriv 1 Ψ (t, 0) (1, 0, 0)) =
      tubeDeriv 1 Ψ (t, 0) (0, 1, 0) := by
    have h2 : IsReebVector α (Ψ (t, 0)) (modelDeriv Ψ (t, 0)
        ((1 : ℝ)⁻¹ • (1, I * gradient (fun w => H (t, w)) 0))) :=
      h.isReebVector (h.norm_axis_lt t) (by simp [h.apply_zero]) one_ne_zero
    rw [gradient_axis h.contDiff (h.fderiv_zero t), mul_zero, inv_one, one_smul] at h2
    have h3 := (Reeb.existsUnique_isReebVector hα (Ψ (t, 0))).unique
      (isReebVector_reebVector hα (Ψ (t, 0))) h2
    rw [tubeDeriv_apply, tubeDeriv_apply, mul_one, mul_zero, ← h3, ← complexStructure_apply_height]
    exact congrArg (fun x => complexStructure α J (Ψ (t, 0)) (1, x))
      (map_zero (modelDeriv Ψ (t, 0)))
  have h2 : complexStructure α J (Ψ (t, 0)) (tubeDeriv 1 Ψ (t, 0) (0, 1, 0)) =
      -tubeDeriv 1 Ψ (t, 0) (1, 0, 0) := by
    rw [← h1]
    exact complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ) _ _
  have h3 (z : ℂ) : complexStructure α J (Ψ (t, 0)) (tubeDeriv 1 Ψ (t, 0) (0, 0, z)) =
      tubeDeriv 1 Ψ (t, 0) (0, 0, I * z) := by
    rw [tubeDeriv_apply, tubeDeriv_apply, mul_zero]
    refine Prod.ext (neg_eq_zero.2 ((contactCovector_apply _ _).trans
      ((h.form_apply (t, 0) (0, z) (h.norm_axis_lt t)).trans (by simp)))) ?_
    exact ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)).trans (hΨJ t z)
  have h4 : a = a.1 • (1, 0, 0) + a.2.1 • (0, 1, 0) + (0, 0, a.2.2) := by simp
  have h5 : (-a.2.1, a.1, I * a.2.2) =
      a.1 • (0, 1, 0) - a.2.1 • (1, 0, 0) + ((0, 0, I * a.2.2) : ℝ × ℝ × ℂ) := by simp
  conv_lhs => rw [h4]
  rw [h5]
  simp only [map_add, map_smul, h1, h2, h3, smul_neg, sub_eq_add_neg, map_neg]

/-- The structure of the symplectisation on the axis, in the coordinates of the tube. -/
theorem tubeStructure_axis (t : ℝ) (a : ℝ × ℝ × ℂ) :
    tubeStructure (complexStructure α J) Ψ (t, 0) a = (-a.2.1, a.1, I * a.2.2) := by
  rw [tubeStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    complexStructure_tubeDeriv hα h hJ hΨJ,
    (isInvertible_tubeDeriv_axis hα h t).inverse_apply_self]

/-- The tangent plane of the cylinder over the orbit and its normal plane. -/
theorem coprod_complexLine_axis {ψ : (x : M) → TangentSpace (𝓡 3) x} {b : ℝ → ℂ} {s : ℝ}
    (hb : modelDeriv Ψ (s, 0) (0, b s) = ψ (Ψ (s, 0))) (c : ℝ) (a a' : ℂ) :
    ((complexLine α J (Ψ (s, 0)) (c, 0)).comp (a • ContinuousLinearMap.id ℝ ℂ)).coprod
      ((complexLine α J (Ψ (s, 0)) (0, ψ (Ψ (s, 0)))).comp (a' • ContinuousLinearMap.id ℝ ℂ)) =
      (tubeDeriv 1 Ψ (s, 0)).comp (cylinderFrame (c * a) (b s * a')) := by
  have h1 (X : ℝ × ℝ × ℂ) (a : ℂ) : complexLine α J (Ψ (s, 0)) (tubeDeriv 1 Ψ (s, 0) X) a =
      tubeDeriv 1 Ψ (s, 0) (a.re • X + a.im • (-X.2.1, X.1, I * X.2.2)) := by
    rw [complexLine_apply, complexStructure_tubeDeriv hα h hJ hΨJ, map_add, map_smul, map_smul]
  have h2 (a : ℂ) : complexLine α J (Ψ (s, 0)) (c, 0) a =
      tubeDeriv 1 Ψ (s, 0) (a.re • (c, 0, 0) + a.im • (0, c, 0)) := by
    have h3 : tubeDeriv 1 Ψ (s, 0) (c, 0, 0) = (c, 0) := by
      rw [tubeDeriv_apply, one_mul]
      exact Prod.ext rfl (map_zero (modelDeriv Ψ (s, 0)))
    refine (congrArg (fun X => complexLine α J (Ψ (s, 0)) X a) h3.symm).trans ((h1 _ a).trans ?_)
    simp
  have h3 (a : ℂ) : complexLine α J (Ψ (s, 0)) (0, ψ (Ψ (s, 0))) a =
      tubeDeriv 1 Ψ (s, 0) (a.re • (0, 0, b s) + a.im • (0, 0, I * b s)) := by
    have h4 : tubeDeriv 1 Ψ (s, 0) (0, 0, b s) = (0, ψ (Ψ (s, 0))) := by
      rw [tubeDeriv_apply, mul_zero, hb]
      rfl
    refine (congrArg (fun X => complexLine α J (Ψ (s, 0)) X a) h4.symm).trans ((h1 _ a).trans ?_)
    simp
  refine ContinuousLinearMap.ext fun w => ?_
  refine (congrArg₂ (· + ·) (h2 (a * w.1)) (h3 (a' * w.2))).trans ((map_add _ _ _).symm.trans
    (congrArg (tubeDeriv 1 Ψ (s, 0)) (Eq.trans ?_ (cylinderFrame_apply _ _ w).symm)))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
    ring
  · simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, real_smul]
    linear_combination b s * re_add_im (a' * w.2)

end EmbeddedContact
