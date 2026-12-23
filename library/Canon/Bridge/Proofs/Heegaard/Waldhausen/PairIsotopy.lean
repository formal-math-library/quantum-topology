import Canon.Bridge.Proofs.Heegaard.Waldhausen.SmoothPairs
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SphereIsotopy
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Homeomorphic pairs in the three-sphere are isotopic

Let two regular zero levels in the three-sphere be given, the second invariant under the
reflection in `x₂ = 0` and missing the pole. If a homeomorphism carries the sides of the first to
those of the second, then an ambient isotopy does so too.

Route: smoothing of homeomorphisms, then the disc theorem and a conjugation that squeezes the
support into a ball off the surface; Cerf's theorem is not used.

## Main results

* `Manifold3.exists_motion_of_homeomorph_sides`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1


/-- In the three-sphere, if a homeomorphism carries the sides of one regular level to those of
another, which is invariant under the reflection and misses the pole, then the end of a motion
carries the first sides and level to the second. -/
theorem exists_motion_of_homeomorph_sides {h k : S3 → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hhr : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkr : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hρ : ∀ x, k (Braid.reflectDiffeomorph x) = k x)
    (hpole : ∀ x : S3, (x : E4) 3 = 1 → k x ≠ 0)
    (F : S3 ≃ₜ S3) (hFp : ∀ x, 0 < h x ↔ 0 < k (F x)) (hFz : ∀ x, h x = 0 ↔ k (F x) = 0) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3,
      T.toFun 1 '' {x | 0 ≤ h x} = {x | 0 ≤ k x} ∧ T.toFun 1 '' {x | h x ≤ 0} = {x | k x ≤ 0} ∧
      T.toFun 1 '' {x | h x = 0} = {x | k x = 0} := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o : Canon.ManifoldOrientation (𝓡 3) S3 := Canon.ManifoldOrientation.sphere 3
  obtain ⟨Φ, hΦp, hΦz⟩ := exists_diffeomorph_of_homeomorph_sides o o hh hhr hk hkr F hFp hFz
  set q : S3 := (Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ (E := E4))) (Knot.stereoInv 0)
  have hq : (q : E4) 3 = 1 := by simp [q, Knot.stereoInv_zero]
  -- a neighbourhood of the pole inside one of the open sides
  obtain ⟨U, hU, hUk⟩ : ∃ U ∈ 𝓝 q, ((∀ x ∈ U, 0 < k x) ∨ ∀ x ∈ U, k x < 0) := by
    rcases lt_or_gt_of_ne (hpole q hq) with hlt | hgt
    · exact ⟨_, (isOpen_lt hk.continuous continuous_const).mem_nhds hlt, .inr fun x hx => hx⟩
    · exact ⟨_, (isOpen_lt continuous_const hk.continuous).mem_nhds hgt, .inl fun x hx => hx⟩
  obtain ⟨T, hT⟩ := exists_motion_image_eq_or Φ.symm hU
  have key : ∀ A B : Set S3, (U ⊆ A ∨ Disjoint U A) → Braid.reflectDiffeomorph '' A = A →
      Φ '' B = A → T.symm.toFun 1 '' B = A := by
    intro A B hA hρA hB
    have h1 : T.toFun 1 '' A = B := by
      have h2 : Φ.symm '' A = B := by
        rw [← hB, image_image]
        simp
      rcases hT with hT | hT
      · rw [hT A hA, h2]
      · rw [hT A hA, hρA, h2]
    rw [← h1, image_image]
    refine (image_congr fun x _ => ?_).trans (image_id' A)
    exact T.left_inv 1 x
  have himage : ∀ p : ℝ → Prop, (∀ x, p (h x) ↔ p (k (Φ x))) →
      Φ '' {x | p (h x)} = {x | p (k x)} := fun p hp => by
    ext y
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ (hp x).1 hx, fun hy => ⟨Φ.symm y, (hp _).2 ?_, ?_⟩⟩
    · rw [Φ.apply_symm_apply]
      exact hy
    · exact Φ.apply_symm_apply y
  have hsymm : ∀ p : ℝ → Prop, Braid.reflectDiffeomorph '' {x | p (k x)} = {x | p (k x)} :=
    fun p => by
      ext y
      refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ⟨Braid.reflectDiffeomorph.symm y, ?_, ?_⟩⟩
      · rw [← e]
        show p (k (Braid.reflectDiffeomorph x))
        rwa [hρ]
      · show p (k _)
        rw [← hρ, Diffeomorph.apply_symm_apply]
        exact hy
      · exact Diffeomorph.apply_symm_apply _ y
  refine ⟨T.symm, key _ _ ?_ (hsymm fun r => 0 ≤ r) (himage (fun r => 0 ≤ r) fun x => ?_),
    key _ _ ?_ (hsymm fun r => r ≤ 0) (himage (fun r => r ≤ 0) fun x => ?_),
    key _ _ ?_ (hsymm fun r => r = 0) (himage (fun r => r = 0) hΦz)⟩
  · exact hUk.imp (fun h x hx => (h x hx).le)
      fun h => disjoint_left.2 fun x hx hx' => ((h x hx).not_ge hx').elim
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hΦp, eq_comm, hΦz, eq_comm]
  · exact Or.symm (hUk.imp (fun h => disjoint_left.2 fun x hx hx' => ((h x hx).not_ge hx').elim)
      fun h x hx => (h x hx).le)
  · rw [← not_lt, ← not_lt, hΦp]
  · exact .inr (disjoint_left.2 fun x hx hx' => hUk.elim (fun h => (h x hx).ne' hx')
      fun h => (h x hx).ne hx')

end Manifold3
