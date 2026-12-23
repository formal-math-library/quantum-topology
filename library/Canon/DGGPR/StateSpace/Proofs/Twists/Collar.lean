/-
Diffeomorphisms of cobordisms which respect the boundary, made to respect the collars.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.DGGPR.StateSpace.Proofs.Twists.CollarAdjust

/-!
# Respecting collars

A diffeomorphism of fillings which restricts to a diffeomorphism of the boundary surfaces can be
changed in a thin collar to one which respects the collars.  Nothing changes on a given closed
set off the boundary, nor on the part of the collar over a set of the surface where the collars
are respected already.

## Main results

* `FieldTheoryResults.DGGPR.exists_diffeomorph_respecting_collars`.
-/

open scoped Manifold ContDiff
open BordismB Set Function Manifold

noncomputable section

namespace FieldTheoryResults.DGGPR

variable {R S T : ClosedOrientedManifold 2} {W : BordismB R S} {W' : BordismB R T}

/-- **Respecting collars**: outside of a given closed set off the boundary and of the collar over
`B`, a diffeomorphism is changed to respect the outgoing collars. -/
theorem exists_diffeomorph_respecting_collars
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
    (hbd : ∀ y, ψ (W.outEnd y) = W'.outEnd (f y))
    {B : Set T.carrier} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × S.carrier, f p.2 ∈ B → halfLineCoord p.1 < ε₀ →
      ψ (W.outCollar p) = W'.outCollar (p.1, f p.2))
    {K : Set W'.carrier} (hK : IsClosed K) (hKout : Disjoint K (range W'.outEnd)) :
    ∃ Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation Φ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        Φ (W.outCollar p) = W'.outCollar (p.1, f p.2)) ∧
      ∀ w, ψ w ∈ K ∪ W'.outCollar '' (univ ×ˢ interior B) →
        (Φ : W.carrier → W'.carrier) =ᶠ[nhds w] ψ := by
  obtain ⟨Φ, hΦ, ⟨ε, hε, hnear⟩, hfix⟩ := exists_diffeomorph_adjusting_collar
    (c := fun p => ψ (W.outCollar (p.1, f.symm p.2))) (c' := W'.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) _
        ((Diffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) f.symm)
          |>.isLocalDiffeomorph p)
        (W.isLocalDiffeomorph_outCollar _)) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp (W.injective_outCollar.comp (injective_id.prodMap f.symm.injective)))
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar
    (fun x => (hbd (f.symm x)).trans (by rw [f.apply_symm_apply]; rfl)) hε₀
    (fun p hp hs => (hB (p.1, f.symm p.2) (by rwa [f.apply_symm_apply]) hs).trans
      (by rw [f.apply_symm_apply]))
    (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar) hK
    fun x hx => Set.disjoint_left.1 hKout hx ⟨x, rfl⟩
  refine ⟨ψ.trans Φ, hψ.diffeomorph_trans hΦ, ⟨ε, hε, fun p hp => ?_⟩, fun w hw =>
    (hfix _ hw).comp_tendsto (ψ.continuous.tendsto _)⟩
  show Φ (ψ (W.outCollar p)) = _
  rw [← hnear (p.1, f p.2) hp]
  simp only [f.symm_apply_apply]

end FieldTheoryResults.DGGPR

end
