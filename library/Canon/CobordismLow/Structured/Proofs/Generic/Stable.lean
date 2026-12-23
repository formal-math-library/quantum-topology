import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart

/-!
# Submersivity of fibrewise submanifolds is open

Along a fibrewise submanifold the tangent spaces of the members vary continuously.  Hence linear
maps that carry them onto a space keep doing so nearby, also when the maps depend continuously on
further parameters.

## Main results

* `CobordismLow.eventually_tangent_surjects`.
-/

open Set Filter Canon.Bordism
open scoped Topology

namespace CobordismLow

universe u

variable {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {P X : Type*}
  [TopologicalSpace P] [TopologicalSpace X] {d : ℕ} {S : Set (E × P)}

/-- A family of linear maps that carries the tangent space at a point of a fibrewise submanifold
onto a space carries the tangent spaces at nearby points onto it. -/
theorem eventually_tangent_surjects (hS : IsFibrewiseSubmanifold d S) {q : X → E × P}
    {A : X → E →L[ℝ] G} {x₀ : X} (hq : ContinuousAt q x₀) (hA : ContinuousAt A x₀)
    (h₀ : q x₀ ∈ S) (hsurj : ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, (q x₀).2) ∈ S} (q x₀).1), A x₀ v = w) :
    ∀ᶠ x in 𝓝 x₀, q x ∈ S → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, (q x).2) ∈ S} (q x).1), A x v = w := by
  obtain ⟨Φ, L, hΦ, -, hsnd, hs, hs', hmem⟩ := hS (q x₀) h₀
  set B := fibreDeriv (fun z : E × P => (Φ.symm z).1) with hB
  let f : X → L →L[ℝ] G := fun x => ((A x).comp (B (Φ (q x)))).comp L.subtypeL
  have hBc : ContinuousOn B Φ.target := (hs'.fibreDeriv Φ.open_target).continuousOn
  have hf : ContinuousAt f x₀ :=
    (hA.clm_comp (ContinuousAt.comp (f := fun x => Φ (q x))
      (hBc.continuousAt (Φ.open_target.mem_nhds (Φ.map_source hΦ)))
      ((Φ.continuousAt hΦ).comp hq))).clm_comp continuousAt_const
  have hsurj₀ : Function.Surjective (f x₀) := fun w => by
    obtain ⟨v, hv, hvw⟩ := hsurj w
    rw [(span_tangentConeAt_eq_map h₀ hΦ hsnd hs hs' hmem).1] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    exact ⟨⟨y, hy⟩, hvw⟩
  obtain ⟨g, hg⟩ := ((f x₀ : L →ₗ[ℝ] G)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj₀)
  have hinv : ∀ᶠ x in 𝓝 x₀, (f x).comp g.toContinuousLinearMap ∈
      Set.range ((↑) : (G ≃L[ℝ] G) → G →L[ℝ] G) := by
    refine (hf.clm_comp continuousAt_const).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ G, ?_⟩)
    exact ContinuousLinearMap.ext fun w => (LinearMap.congr_fun hg w).symm
  filter_upwards [hinv, hq.eventually (Φ.open_source.eventually_mem hΦ)] with x ⟨e, he⟩ hx hxS w
  rw [(span_tangentConeAt_eq_map hxS hx hsnd hs hs' hmem).1]
  refine ⟨B (Φ (q x)) (g.toContinuousLinearMap (e.symm w)).1,
    ⟨_, (g.toContinuousLinearMap (e.symm w)).2, rfl⟩, ?_⟩
  exact (ContinuousLinearMap.ext_iff.1 he (e.symm w)).symm.trans (e.apply_symm_apply w)

end CobordismLow
