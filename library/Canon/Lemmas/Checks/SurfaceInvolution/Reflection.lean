/-
A planar map that reflects a Jordan curve in itself reverses orientation.
-/
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.PlanarSign
import Canon.Topology.Plane.JordanSchoenflies

/-!
# Reflections of Jordan curves

Let a continuous injective map of an open set of the plane that contains a Jordan curve and its
inside act on the curve like the complex conjugation on the unit circle. Then it reverses
orientation: after a change of coordinates the curve is the unit circle, and the map followed by
the conjugation extends by the identity outside the disc.

## Main result

* `Checks.SurfaceInvolution.not_isOrientationPreservingAt_of_reflection`
-/

open Set Metric Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Checks.SurfaceInvolution

/-- **Reflections of Jordan curves reverse orientation.** -/
theorem not_isOrientationPreservingAt_of_reflection {σ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hc : ContinuousOn σ V) (hi : InjOn σ V) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hγi : Function.Injective γ) (hsub : Jordan.cell (range γ) ⊆ V)
    (hσ : ∀ z, σ (γ z) = γ z⁻¹) : ¬ IsOrientationPreservingAt σ (γ 1) := by
  intro hpres
  obtain ⟨Φ, hΦ, -⟩ := Schoenflies.schoenflies_plane γ hγ hγi
  have hΦs : Φ '' sphere 0 1 = range γ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hΦ _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, by simp [Circle.norm_coe], hΦ z⟩
  have hJs : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun z => z, continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
  have hΦc : Φ '' closedBall 0 1 = Jordan.cell (range γ) := by
    rw [← MarkedSurface.cell_sphere, ← hΦs]
    exact (Jordan.image_cell_eq hJs Φ.continuous.continuousOn Φ.injective.injOn).2
  -- in the coordinate `Φ` the map acts on the unit circle as the conjugation
  set f : ℂ → ℂ := Φ.symm ∘ σ ∘ Φ
  have hVΦ : MapsTo Φ (Φ ⁻¹' V) V := mapsTo_preimage _ _
  have hfc : ContinuousOn f (Φ ⁻¹' V) :=
    Φ.symm.continuous.comp_continuousOn (hc.comp Φ.continuous.continuousOn hVΦ)
  have hfi : InjOn f (Φ ⁻¹' V) := fun z hz w hw h =>
    Φ.injective (hi hz hw (Φ.symm.injective h))
  have hball : closedBall 0 1 ⊆ Φ ⁻¹' V := fun z hz => hsub (hΦc ▸ mem_image_of_mem Φ hz)
  have hcirc : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z := fun z hz => ⟨⟨z, hz⟩, rfl⟩
  have hfs : ∀ z ∈ sphere (0 : ℂ) 1, f z = conj z := fun z hz => by
    obtain ⟨u, rfl⟩ := hcirc z hz
    rw [← Circle.coe_inv_eq_conj, ← Φ.injective.eq_iff, hΦ, ← hσ, ← hΦ]
    exact Φ.apply_symm_apply _
  -- it preserves orientation at the fixed point `1`, so in the whole disc
  have hV' : IsOpen (Φ ⁻¹' V) := hV.preimage Φ.continuous
  have hf1 : IsOrientationPreservingAt f (1 : ℂ) := by
    have h1 : Φ.symm (γ 1) = 1 := by rw [← hΦ, Φ.symm_apply_apply, Circle.coe_one]
    rw [← h1]
    exact hpres.conj_of_leftInverse (by rw [hσ, inv_one])
      (Eventually.of_forall Φ.apply_symm_apply) (Eventually.of_forall Φ.symm_apply_apply)
      (Eventually.of_forall fun _ => Φ.symm.continuous.continuousAt)
      (Eventually.of_forall fun _ => Φ.continuous.continuousAt)
  have hf0 : IsOrientationPreservingAt f (0 : ℂ) :=
    LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) hV' hfc hfi
      (Φ.isPreconnected_preimage.2 hVc) Subset.rfl (hball (by simp)) (hball (by simp)) hf1
  -- followed by the conjugation it extends by the identity
  have hfb : MapsTo f (closedBall 0 1) (closedBall 0 1) := by
    have h1 : f '' sphere 0 1 = sphere 0 1 := by
      rw [image_congr hfs]
      ext z
      refine ⟨fun ⟨w, hw, h⟩ => ?_, fun hz => ⟨conj z, by simpa using hz, by simp⟩⟩
      rw [← h]
      simpa using hw
    have h2 := (Jordan.image_cell_eq hJs (f := f)
      (MarkedSurface.cell_sphere ▸ hfc.mono hball) (MarkedSurface.cell_sphere ▸ hfi.mono hball)).2
    rw [h1, MarkedSurface.cell_sphere] at h2
    exact fun z hz => h2 ▸ mem_image_of_mem f hz
  classical
  let F : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then conj (f z) else z
  have hFin : ∀ z ∈ closedBall (0 : ℂ) 1, F z = conj (f z) := fun z hz =>
    if_pos (mem_closedBall_zero_iff.1 hz)
  have hFout : ∀ z, 1 ≤ ‖z‖ → F z = z := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hFin z (mem_closedBall_zero_iff.2 h.ge), hfs z (mem_sphere_zero_iff_norm.2 h.symm),
        Complex.conj_conj]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun z => (le_total ‖z‖ 1).imp
      mem_closedBall_zero_iff.2 id : closedBall (0 : ℂ) 1 ∪ {z | 1 ≤ ‖z‖} = univ)]
    have hin := (Complex.continuous_conj.comp_continuousOn (hfc.mono hball)).congr hFin
    exact hin.union_of_isClosed (continuousOn_id.congr hFout) isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
  have hnorm : ∀ z w, ‖z‖ ≤ 1 → 1 < ‖w‖ → F z ≠ F w := fun z w hz hw h => by
    rw [hFin z (mem_closedBall_zero_iff.2 hz), hFout w hw.le] at h
    have h1 := mem_closedBall_zero_iff.1 (hfb (mem_closedBall_zero_iff.2 hz))
    rw [← RCLike.norm_conj, h] at h1
    exact h1.not_gt hw
  have hFi : InjOn F univ := fun z _ w _ h => by
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · have hz' := mem_closedBall_zero_iff.2 hz
      have hw' := mem_closedBall_zero_iff.2 hw
      rw [hFin z hz', hFin w hw'] at h
      exact hfi (hball hz') (hball hw') ((starRingEnd ℂ).injective h)
    · exact absurd h (hnorm z w hz hw)
    · exact absurd h.symm (hnorm w z hw hz)
    · rwa [hFout z hz.le, hFout w hw.le] at h
  have hF2 : F =ᶠ[𝓝 2] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (1 : ℝ) < ‖(2 : ℂ)‖ by norm_num)] with z hz
    exact hFout z (le_of_lt hz)
  refine Complex.not_isOrientationPreservingAt_conj hf0
    ((LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ hFc.continuousOn hFi isPreconnected_univ
      Subset.rfl (mem_univ _) (mem_univ _)
      ((isOrientationPreservingAt_id (2 : ℂ)).congr hF2.symm)).congr ?_)
  filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  exact hFin z hz

end Checks.SurfaceInvolution
