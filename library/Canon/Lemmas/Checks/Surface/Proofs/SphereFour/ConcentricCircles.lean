/-
Concentric circles in a plane chart of a marked surface.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SymmetricChart

/-!
# Concentric circles

Two concentric circles in a plane chart with no marked point between them are isotopic.  So in a
chart of four points of a sphere the circle round the points `-1` and `0` can be replaced by one
which the inversion `z ↦ -1 / z` keeps.

## Main results

* `Checks.SphereFour.exists_image_sphere_eq`: the isotopy;
* `Checks.SphereFour.exists_image_circleSet_eq`: the circle round two points;
* `Checks.SphereFour.image_invariantCircle_eq`: the inversion keeps the invariant circle.
-/

noncomputable section

open Set Function Metric Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour

/-- The points of the round curve are those of the circle. -/
theorem range_roundCircle (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (SimpleClosedCurve.roundCircle a r hr.ne').range = sphere a r := by
  ext z
  rw [mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨u, rfl⟩
    simp [SimpleClosedCurve.roundCircle, SimpleClosedCurve.norm_unitCircle, abs_of_pos hr]
  · intro hz
    refine ⟨Complex.arg (z - a) / (2 * Real.pi), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (z - a)
    rw [hz] at h
    have e : 2 * (Real.pi : ℂ) * ((Complex.arg (z - a) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        Complex.arg (z - a) * Complex.I := by
      push_cast
      field_simp
    show a + r * Complex.exp _ = z
    rw [e]
    linear_combination h

/-- Two concentric circles in a plane chart with no marked point between them are carried to each
other by a diffeomorphism of the trivial class. -/
theorem exists_image_sphere_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P) {a : ℂ}
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hP : ∀ z ∈ points, dist z a ∉ Icc r s) :
    ∃ D : markedDiffeomorphismGroup o (P : Set M), MappingClassGroup.mk o _ D = 1 ∧
      (D : M ≃ₜ M) '' (ψ '' sphere a r) = ψ '' sphere a s := by
  let ρ : ℝ → ℝ := fun t => r + (s - r) * Real.smoothTransition t
  have hρ : ∀ t, ρ t ∈ Icc r s := fun t => by
    have h := sub_nonneg.2 hrs
    have h0 := mul_nonneg h (Real.smoothTransition.nonneg t)
    have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) h
    constructor <;> simp only [ρ] <;> linarith
  have hρ0 : ∀ t, 0 < ρ t := fun t => hr.trans_le (hρ t).1
  let Γ : ℝ → SimpleClosedCurve (𝓡 2) M := fun t =>
    hψ.pushCurve (Homeomorph.refl ℂ) (one_mem (diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ))
      (SimpleClosedCurve.roundCircle a (ρ t) (hρ0 t).ne')
  have hΓ : ∀ t, (Γ t).range = ψ '' sphere a (ρ t) := fun t => by
    rw [← range_roundCircle a (hρ0 t), SimpleClosedCurve.range, SimpleClosedCurve.range,
      ← range_comp]
    rfl
  have hiso : (Γ 0).IsIsotopicRel (Γ 1) (P : Set M) := by
    refine ⟨Γ, ?_, fun t => ?_, rfl, rfl⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 :=
        contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst))
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => SimpleClosedCurve.unitCircle q.2 :=
        (contMDiff_iff_contDiff.1 SimpleClosedCurve.unitCircle.contMDiff_toFun).comp contDiff_snd
      have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => a + (ρ q.1 : ℂ) * SimpleClosedCurve.unitCircle q.2 :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h1).mul h2)
      have h := hψ.contMDiff.comp h3.contMDiff
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    · rw [hΓ, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzP
      exact hP z ((chart_mem_iff hψ).1 hzP) (mem_sphere.1 hz ▸ hρ t)
  obtain ⟨D, hD1, hD⟩ := hiso.exists_image_eq o P.finite_toSet.isClosed
  refine ⟨D, hD1, ?_⟩
  rwa [hΓ, hΓ, show ρ 0 = r by simp [ρ], show ρ 1 = s by simp [ρ]] at hD

/-- In a plane chart a diffeomorphism of the trivial class carries the circle round `-1` and `0` to
the invariant circle. -/
theorem exists_image_circleSet_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P) :
    ∃ D : markedDiffeomorphismGroup o (P : Set M), MappingClassGroup.mk o _ D = 1 ∧
      (D : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' invariantCircle := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 5
  rw [circleSet_eq]
  refine exists_image_sphere_eq o hψ (by norm_num) (by nlinarith) fun z hz h => ?_
  rw [dist_eq_norm] at h
  have h3 : Real.sqrt 5 / 2 < 3 / 2 := by nlinarith
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> norm_num at h
  linarith

/-- A map read as the inversion keeps the image of the invariant circle. -/
theorem image_invariantCircle_eq {X : Type*} {ψ : ℂ → X} {s : X → X}
    (hs : ∀ z ≠ 0, s (ψ z) = ψ (-1 / z)) : s '' (ψ '' invariantCircle) = ψ '' invariantCircle := by
  have hmem : ∀ z ∈ invariantCircle, s (ψ z) ∈ ψ '' invariantCircle := fun z hz =>
    ⟨_, (neg_one_div_mem_invariantCircle hz).2, (hs z (neg_one_div_mem_invariantCircle hz).1).symm⟩
  refine Subset.antisymm (image_subset_iff.2 (image_subset_iff.2 hmem)) (image_subset_iff.2 ?_)
  intro z hz
  obtain ⟨hz0, hz'⟩ := neg_one_div_mem_invariantCircle hz
  refine ⟨_, ⟨_, hz', rfl⟩, ?_⟩
  rw [hs _ (neg_one_div_mem_invariantCircle hz').1, div_div_eq_mul_div, mul_div_cancel_left₀ _
    (neg_ne_zero.2 one_ne_zero)]

end Checks.SphereFour
