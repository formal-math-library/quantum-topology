/-
Deformations of a curve through holomorphic curves preserve the orientations of the domains.
-/
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.PatchImage

/-!
# Motions of curves

When a curve is deformed through holomorphic curves, these are parametrised by diffeomorphisms of
their domains.  At nearby times the diffeomorphisms preserve the complex orientations.

## Main results

* `BareCurves.eventually_isOrientedDiffeo`: diffeomorphisms that parametrise curves near a curve.
* `BareCurves.IsMotion.isEdgeMotion`: motions through holomorphic curves.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near a holomorphic immersion, diffeomorphisms that parametrise holomorphic curves preserve the
orientation. -/
theorem eventually_isOrientedDiffeo {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J e₀) {L : Set X} {u : BareMap L}
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hu' : u.IsHolomorphic fun _ => J e₀) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u.toFun, ∀ (v : BareMap L)
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J q.1) →
        v.toFun ∘ e = q.2 → IsOrientedDiffeo e := by
  obtain ⟨O, hO, hO', -⟩ := id hJ
  filter_upwards [tendsto_fst.eventually hO, eventually_hasComplexPlaneAt_comp (L := L) hJ hu'.1 hu
    fun _ => hu'.curveDeriv_turn ((hO' _ (mem_of_mem_nhds hO)).comp_self _)] with q h1 h2 v e hv he
  exact ⟨⟨e, rfl⟩, fun p => preservesAt_of_hasComplexPlaneAt (hv.1.mdifferentiable (by simp) _)
    (hv.curveDeriv_turn ((hO' _ h1).comp_self _)) (e.contMDiff.mdifferentiable (by simp) p)
    (.of_eq he) (h2 v e hv he p)⟩

variable {M : Type} {i : M → X} {J J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

/-- The diffeomorphisms that parametrise the curves of a motion preserve the orientation. -/
theorem IsMotion.eventually_isOrientedDiffeo {w : ℝ → u.carrier → X} (hJ' : IsSmoothFamily J' t₀)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hu' : u.IsHolomorphic fun _ => J' t₀) (h : IsMotion J' t₀ u w) :
    ∀ᶠ t in 𝓝 t₀, ∀ (v : BareMap (range i)) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
      v.IsHolomorphic (fun _ => J' t) → v.toFun ∘ e = w t → IsOrientedDiffeo e := by
  obtain ⟨hw, h0, -⟩ := h
  have h1 := tendsto_nearTangent (e₀ := t₀) univ_mem hw.contMDiffOn
  rw [h0] at h1
  exact (tendsto_id.prodMk h1).eventually (BareCurves.eventually_isOrientedDiffeo hJ' hu hu')

/-- **Motions through holomorphic curves** preserve the orientations of the domains. -/
theorem IsMotion.isEdgeMotion {w : ℝ → u.carrier → X} (hJ' : IsSmoothFamily J' t₀)
    (hJ : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ (𝓡∂ 2).boundary u.carrier, J t (w t p) = J' t (w t p))
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hu' : u.IsHolomorphic fun _ => J' t₀) (h : IsMotion J' t₀ u w) : IsEdgeMotion J t₀ u w := by
  refine ⟨h.1, h.2.1, hu, ?_⟩
  filter_upwards [h.2.2, hJ, h.eventually_isOrientedDiffeo hJ' hu hu'] with t ⟨v, hvh, e, he⟩ hJt h1
  refine ⟨v, e, ⟨hvh.1, fun p hp => ?_⟩, h1 v e hvh he, he⟩
  have h3 := hJt (e.symm p) ((Set.ext_iff.1 (e.symm.isLocalDiffeomorph.preimage_boundary
    (by simp)) p).2 hp)
  rw [← congrFun he (e.symm p), Function.comp_apply, e.apply_symm_apply] at h3
  rw [h3]
  exact hvh.2 p

end BareCurves
