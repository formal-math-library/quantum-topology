import Canon.Lemmas.Topology.DiscHomeomorph

/-!
# Isotopies of a ball with a given trace on the sphere

An isotopy of the sphere from the identity to the trace of a homeomorphism of the ball extends to
an isotopy of the ball from the identity to that homeomorphism: cone the stages and correct the
end by the Alexander trick.

## Main results

* `Homeomorph.exists_isotopy_of_sphere_family`.
-/

open Metric Set

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An isotopy of the sphere extends over the ball with prescribed end.** -/
theorem exists_isotopy_of_sphere_family [CompactSpace (sphere (0 : E) 1)]
    (φ : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    {Φ : unitInterval × sphere (0 : E) 1 → sphere (0 : E) 1} (hΦ : Continuous Φ)
    (h₀ : ∀ u, Φ (0, u) = u) (hbij : ∀ s, Function.Bijective fun u => Φ (s, u))
    (h₁ : ∀ u : sphere (0 : E) 1, (φ ⟨u, sphere_subset_closedBall u.2⟩ : E) = Φ (1, u)) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, closedBall (0 : E) 1),
      (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = φ x) ∧
      (∀ t, Function.Bijective fun x => F (t, x)) ∧
      ∀ t (u : sphere (0 : E) 1), (F (t, ⟨u, sphere_subset_closedBall u.2⟩) : E) = Φ (t, u) := by
  let k : unitInterval → sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 := fun s =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij s))
      (hΦ.comp (continuous_const.prodMk continuous_id))
  have hk : ∀ s x, (SphereCone.coneHomeomorph (k s) x : E) =
      SphereCone.cone (fun u => Φ (s, u)) x := fun s x => SphereCone.coneHomeomorph_apply _ x
  have hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 →
      (φ.trans (SphereCone.coneHomeomorph (k 1)).symm) x = x := by
    intro x hx
    rw [trans_apply, symm_apply_eq]
    apply Subtype.ext
    rw [hk, SphereCone.cone_of_norm_eq_one _ hx]
    exact h₁ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  obtain ⟨A, hA0, hA1, hA, hAs⟩ := exists_isotopy_of_forall_norm_eq_one _ hfix
  let F : C(unitInterval × closedBall (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun p => ⟨SphereCone.cone (fun u => Φ (p.1, u)) (A p : E),
        SphereCone.cone_mem_closedBall _ (A p).2⟩,
      ((SphereCone.continuous_cone_family hΦ).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp A.continuous))).subtype_mk _⟩
  have hF : ∀ t x, F (t, x) = SphereCone.coneHomeomorph (k t) (A (t, x)) := fun t x =>
    Subtype.ext (hk t _).symm
  refine ⟨F, fun x => Subtype.ext ?_, fun x => ?_, fun t => ?_, fun t u => ?_⟩
  · simp only [F, ContinuousMap.coe_mk]
    rw [hA0, show (fun u => Φ (0, u)) = id from funext h₀, SphereCone.cone_id]
  · rw [hF, hA1, trans_apply, apply_symm_apply]
  · simp only [hF]
    exact (SphereCone.coneHomeomorph (k t)).bijective.comp (hA t).bijective
  · simp only [F, ContinuousMap.coe_mk]
    rw [hAs t ⟨u, _⟩ (mem_sphere_zero_iff_norm.1 u.2),
      SphereCone.cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 u.2)]

end Homeomorph
