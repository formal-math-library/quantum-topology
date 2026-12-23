/-
The sign of a parametrisation across a plane.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# The sign of a parametrisation across a plane

In an orientable three-manifold two parametrisations that agree on a plane and lie on either side
of its image have one sign: together they are a parametrisation of the whole region.  This
replaces every computation of a local degree for maps that are straight on a plane only.

## Main results

* `Canon.GluedSign`: a sign with these properties.
* `Canon.nonempty_gluedSign`: an orientable manifold has one.
-/

open Set Filter Topology Metric

noncomputable section

namespace Canon

/-- A sign of parametrisations of a three-manifold by the space that is constant for locally
injective maps of the space and for injective maps of connected open sets, follows the
determinant under affine changes, and is the same for two maps that agree on a coordinate plane
and continue each other across it. -/
structure GluedSign (M : Type*) [TopologicalSpace M] where
  /-- The parametrisation is positive at the point. -/
  pos : (EuclideanSpace ℝ (Fin 3) → M) → EuclideanSpace ℝ (Fin 3) → Prop
  pos_iff_of_locallyInjective : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}, Continuous φ →
    (∀ z, ∃ r > 0, InjOn φ (ball z r)) → ∀ z z', pos φ z ↔ pos φ z'
  pos_iff_of_isPreconnected : ∀ {φ U}, IsOpen U → IsPreconnected U → ContinuousOn φ U →
    InjOn φ U → ∀ z ∈ U, ∀ z' ∈ U, pos φ z ↔ pos φ z'
  pos_comp_affine : ∀ {φ U}, IsOpen U → ContinuousOn φ U → InjOn φ U →
    ∀ (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (c z),
      L z + c ∈ U →
      (pos (fun v ↦ φ (L v + c)) z ↔
        (0 < (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ↔
          pos φ (L z + c)))
  pos_iff_of_glue : ∀ {φ ψ : EuclideanSpace ℝ (Fin 3) → M}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (k : Fin 3), IsOpen B → IsPreconnected B →
    ContinuousOn φ (B ∩ {w | w k ≤ 0}) → InjOn φ (B ∩ {w | w k ≤ 0}) →
    ContinuousOn ψ (B ∩ {w | 0 ≤ w k}) → InjOn ψ (B ∩ {w | 0 ≤ w k}) →
    (∀ a ∈ B, a k = 0 → φ a = ψ a) →
    (∀ a ∈ B, a k < 0 → ∀ b ∈ B, 0 ≤ b k → φ a ≠ ψ b) →
    ∀ a ∈ B, a k < 0 → ∀ b ∈ B, 0 < b k → (pos φ a ↔ pos ψ b)

/-- **The sign glues.**  An orientable three-manifold has a glued sign. -/
theorem nonempty_gluedSign {M : Type*} [TopologicalSpace M] (hM : IsOrientableManifold 3 M) :
    Nonempty (GluedSign M) := by
  obtain ⟨Pos, hgerm, hconst, haff⟩ := exists_parametrisationSign hM
  refine ⟨⟨Pos, fun {φ} hφ hloc z z' => ?_, hconst, haff, ?_⟩⟩
  · refine isPreconnected_univ.induction₂ (fun u v => Pos φ u ↔ Pos φ v) (fun u _ => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_univ z) (mem_univ z')
    obtain ⟨r, hr, hinj⟩ := hloc u
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hr)] with v hv
    exact hconst isOpen_ball (convex_ball u r).isPreconnected hφ.continuousOn hinj u
      (mem_ball_self hr) v hv
  intro φ ψ B k hB hBc hφ hφi hψ hψi heq hsep a ha hak b hb hbk
  classical
  let χ : EuclideanSpace ℝ (Fin 3) → M := fun w => if w k ≤ 0 then φ w else ψ w
  have hk : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w k := by fun_prop
  have hle : IsClosed {w : EuclideanSpace ℝ (Fin 3) | w k ≤ 0} := isClosed_le hk continuous_const
  have hge : IsClosed {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w k} := isClosed_le continuous_const hk
  have hχc : ContinuousOn χ B := by
    refine ContinuousOn.if (fun w hw => ?_) (hφ.mono (inter_subset_inter_right _ ?_))
      (hψ.mono (inter_subset_inter_right _ ?_))
    · exact heq w hw.1 (frontier_le_subset_eq hk continuous_const hw.2)
    · rw [hle.closure_eq]
    · exact closure_minimal (fun w hw => (not_le.1 hw).le) hge
  have hχi : InjOn χ B := by
    intro u hu v hv h
    rcases lt_trichotomy (u k) 0 with hu' | hu' | hu' <;>
      rcases lt_trichotomy (v k) 0 with hv' | hv' | hv'
    all_goals simp only [χ] at h
    · exact hφi ⟨hu, hu'.le⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.le, hv'.le] using h)
    · exact hφi ⟨hu, hu'.le⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.le, hv'.le] using h)
    · exact absurd (by simpa [hu'.le, hv'.not_ge] using h) (hsep u hu hu' v hv hv'.le)
    · exact hφi ⟨hu, hu'.le⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.le, hv'.le] using h)
    · exact hφi ⟨hu, hu'.le⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.le, hv'.le] using h)
    · exact hψi ⟨hu, hu'.ge⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.le, hv'.not_ge, heq u hu hu'] using h)
    · exact absurd (by simpa [hv'.le, hu'.not_ge] using h.symm) (hsep v hv hv' u hu hu'.le)
    · exact hψi ⟨hu, hu'.le⟩ ⟨hv, hv'.ge⟩ (by simpa [hv'.le, hu'.not_ge, heq v hv hv'] using h)
    · exact hψi ⟨hu, hu'.le⟩ ⟨hv, hv'.le⟩ (by simpa [hu'.not_ge, hv'.not_ge] using h)
  rw [hgerm (φ := φ) (ψ := χ) (z := a) ?_, hgerm (φ := ψ) (ψ := χ) (z := b) ?_]
  · exact hconst hB hBc hχc hχi a ha b hb
  · filter_upwards [hk.continuousAt.eventually (lt_mem_nhds hbk)] with w hw
    simp [χ, hw.not_ge]
  · filter_upwards [hk.continuousAt.eventually (gt_mem_nhds hak)] with w hw
    simp [χ, hw.le]

end Canon
