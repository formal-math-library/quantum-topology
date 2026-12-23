/-
The amplitude of a bordism between surfaces is the path integral over its principal bundles.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.PathIntegralTheory

/-!
# The amplitude is the path integral

Freed and Quinn define the operator of a bordism `W` between closed oriented surfaces by the sum,
over the isomorphism classes of principal bundles on `W` with given restriction to the outgoing
end, of the exponentiated action divided by the number of automorphisms.  The library's amplitude
`FiniteGauge.IsAmplitude` is written with path transports; it is the same operator.

## Main results

* `FiniteGauge.isAmplitude_iff_pathIntegral`: the comparison.
-/

open BordismB

noncomputable section

namespace FiniteGauge

/-- **The amplitude is the path integral.**  A linear map `Φ` between the state spaces of two closed
oriented surfaces is the amplitude of the bordism `W` exactly when it carries the invariant section
of a state `f` to its path integral: the sum over the principal bundles on `W` with a given
restriction to the outgoing end, of the exponentiated action divided by the number of
automorphisms. -/
theorem isAmplitude_iff_pathIntegral {G : Type} [Group G] [Finite G] {α : (Fin 3 → G) → Circle}
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    IsAmplitude α hα W Φ ↔ ∀ (y : FundamentalCycle S) (y' : FundamentalCycle S')
      (z : W.FundamentalChain y y') (f : StateSpace α hα S) (Q : PrincipalBundleB G S'.carrier),
      (StateSpace₃.toLineSections y'.isFundamentalCycle (StateSpace.equivThree hα S' (Φ f))).1 Q =
        pathIntegral _ hα.isMulCocycle₃B z (StateSpace₃.toLineSections y.isFundamentalCycle
          (StateSpace.equivThree hα S f)) Q := by
  rw [isAmplitude_iff_isAmplitude_three]
  constructor
  · intro h y y' z f Q
    rw [pathIntegral_toLineSections, ← h.eq_amplitude]
    simp
  · intro h
    obtain ⟨y⟩ : Nonempty (FundamentalCycle S) := ⟨⟨_, S.exists_isFundamentalCycle.choose_spec⟩⟩
    obtain ⟨y'⟩ : Nonempty (FundamentalCycle S') := ⟨⟨_, S'.exists_isFundamentalCycle.choose_spec⟩⟩
    obtain ⟨w, hw, hb⟩ :=
      W.exists_isFundamentalCycle_boundary_eq y.isFundamentalCycle y'.isFundamentalCycle
    convert isAmplitude_amplitude W using 1
    refine LinearMap.ext fun f => StateSpace₃.toLineSections_injective y'.isFundamentalCycle <|
      Subtype.ext <| funext fun Q => ?_
    have := h y y' ⟨⟨w, hb⟩, hw⟩ ((StateSpace.equivThree hα S).symm f) Q
    rw [LinearEquiv.apply_symm_apply, pathIntegral_toLineSections] at this
    exact this

end FiniteGauge

end
