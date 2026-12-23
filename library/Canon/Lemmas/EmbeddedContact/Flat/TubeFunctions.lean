/-
Functions on tubes around closed curves.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Functions on tubes

Let `(t, z)` be coordinates near a closed curve in a three-manifold, periodic in `t`.  A smooth
function of them that is periodic in `t` and vanishes far from the curve is a function on the
manifold.

## Main results

* `EmbeddedContact.Flat.isClosed_image_of_eq_iff`: narrower tubes are closed.
* `EmbeddedContact.Flat.exists_contMDiff_of_periodic`: functions on tubes.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact.Flat

/-- The tubes of smaller radius are closed. -/
theorem isClosed_image_of_eq_iff {M : Type*} [TopologicalSpace M] [T2Space M] {T ρ r : ℝ}
    {Ψ : ℝ × ℂ → M} (hT : 0 < T) (hr : r < ρ) (hΨ : ContinuousOn Ψ {p | ‖p.2‖ < ρ})
    (hi : ∀ p q : ℝ × ℂ, ‖p.2‖ < ρ → ‖q.2‖ < ρ →
      (Ψ p = Ψ q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k * T)) :
    IsClosed (Ψ '' {p | ‖p.2‖ ≤ r}) := by
  have h1 : Ψ '' {p | ‖p.2‖ ≤ r} = Ψ '' (Icc 0 T ×ˢ Metric.closedBall 0 r) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)
    rintro _ ⟨p, hp : ‖p.2‖ ≤ r, rfl⟩
    have h2 := toIocMod_mem_Ioc hT 0 p.1
    rw [zero_add] at h2
    refine ⟨(toIocMod hT 0 p.1, p.2), ⟨Ioc_subset_Icc_self h2, mem_closedBall_zero_iff.2 hp⟩,
      (hi (toIocMod hT 0 p.1, p.2) p (hp.trans_lt hr) (hp.trans_lt hr)).2
        ⟨rfl, toIocDiv hT 0 p.1, ?_⟩⟩
    have := toIocMod_add_toIocDiv_zsmul hT 0 p.1
    rwa [zsmul_eq_mul, eq_comm] at this
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 r)).image_of_continuousOn
    (hΨ.mono fun p hp => (mem_closedBall_zero_iff.1 hp.2).trans_lt hr)).isClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Periodic functions of coordinates near a closed curve, with support near the curve, are
functions on the manifold. -/
theorem exists_contMDiff_of_periodic [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T ρ r : ℝ} {Ψ : ℝ × ℂ → M} (hT : 0 < T) (hr : r < ρ)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ})
    (hb : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p))
    (hi : ∀ p q : ℝ × ℂ, ‖p.2‖ < ρ → ‖q.2‖ < ρ →
      (Ψ p = Ψ q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k * T))
    {f : ℝ × ℂ → V} (hf : ContDiffOn ℝ ∞ f {p | ‖p.2‖ < ρ}) (hp : ∀ t z, f (t + T, z) = f (t, z))
    (h0 : ∀ p : ℝ × ℂ, r < ‖p.2‖ → f p = 0) :
    ∃ F : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F ∧ (∀ p : ℝ × ℂ, ‖p.2‖ < ρ → F (Ψ p) = f p) ∧
      ∀ x ∉ Ψ '' {p | ‖p.2‖ ≤ r}, F x = 0 := by
  classical
  let F : M → V := fun x => if hx : ∃ p : ℝ × ℂ, ‖p.2‖ < ρ ∧ Ψ p = x then f hx.choose else 0
  have hF (p : ℝ × ℂ) (hp' : ‖p.2‖ < ρ) : F (Ψ p) = f p := by
    have hx : ∃ q : ℝ × ℂ, ‖q.2‖ < ρ ∧ Ψ q = Ψ p := ⟨p, hp', rfl⟩
    obtain ⟨h1, k, h2⟩ := (hi _ _ hp' hx.choose_spec.1).1 hx.choose_spec.2.symm
    have h3 : Function.Periodic (fun t => f (t, p.2)) T := fun t => hp t p.2
    have h4 := h3.int_mul k p.1
    simp only [F, dif_pos hx]
    rw [← h4, ← h2, h1]
  have hF0 (x : M) (hx : x ∉ Ψ '' {p | ‖p.2‖ ≤ r}) : F x = 0 := by
    by_cases hx' : ∃ p : ℝ × ℂ, ‖p.2‖ < ρ ∧ Ψ p = x
    · obtain ⟨p, hp', rfl⟩ := hx'
      rw [hF p hp']
      exact h0 p (not_le.1 fun hp'' => hx ⟨p, hp'', rfl⟩)
    · exact dif_neg hx'
  refine ⟨F, fun x => ?_, hF, hF0⟩
  by_cases hx : x ∈ Ψ '' {p | ‖p.2‖ ≤ r}
  · obtain ⟨p, hp', rfl⟩ := hx
    have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
    have hpρ : ‖p.2‖ < ρ := lt_of_le_of_lt hp' hr
    obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hopen.mem_nhds hpρ) fun y hy =>
        (hΨ y hy).contMDiffAt (hopen.mem_nhds hy)) (hb p hp')
    have hval : Φ p = Ψ p := (hΦ hpΦ).symm
    have hmem : Ψ p ∈ Φ.target := hval ▸ Φ.map_source hpΦ
    have hinv := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)
    have h1 : Φ.symm (Ψ p) = p := hval ▸ Φ.left_inv hpΦ
    have hf' : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, V) ∞ f (Φ.symm (Ψ p)) :=
      h1.symm ▸ (hf.contDiffAt (hopen.mem_nhds hpρ)).contMDiffAt
    refine (hf'.comp (Ψ p) hinv).congr_of_eventuallyEq ?_
    have hlim : ∀ᶠ y in 𝓝 (Ψ p), Φ.symm y ∈ {q : ℝ × ℂ | ‖q.2‖ < ρ} := by
      refine hinv.continuousAt.eventually_mem (hopen.mem_nhds ?_)
      exact (congrArg (fun q : ℝ × ℂ => ‖q.2‖) h1).trans_lt hpρ
    filter_upwards [Φ.open_target.mem_nhds hmem, hlim] with y hy hy'
    have h1 : Ψ (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    exact (congrArg F h1.symm).trans (hF _ hy')
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_image_of_eq_iff hT hr hΨ.continuousOn hi).isOpen_compl.mem_nhds hx]
      with y hy
    exact hF0 y hy

end EmbeddedContact.Flat
