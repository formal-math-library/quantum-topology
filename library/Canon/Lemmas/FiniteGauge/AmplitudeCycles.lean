/-
The path integral of a bordism does not depend on the fundamental cycles.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# The path integral does not depend on the fundamental cycles

The amplitude of a bordism `W` at a state `f`, a path transport `τ'` of the outgoing end and a
fundamental cycle `y'` of the outgoing end is an integral over the flat bundles on `W` which is
written with a fundamental cycle `w` of `W` and a fundamental cycle `y` of the incoming end,
`∂w = y' - y`.  Two such pairs give the same integrand: the cycles of the incoming end differ by
a boundary, the cycles of `W` then differ by a boundary and a chain of the incoming end, and
the state and the cocycle of the path transport absorb the two changes.
-/

open AlgebraicTopology BordismB
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- **The path integral does not depend on the fundamental cycles** of the bordism and of its
incoming end, for a given cycle `y'` of the outgoing end. -/
theorem bundleIntegral_amplitude_congr (W : BordismB S S') (f : StateSpace₃ α hα S)
    (τ' : PathTransport S'.carrier G) {w w₁ : singularChain W.carrier 3}
    {y y₁ : singularChain S.carrier 2} {y' : singularChain S'.carrier 2}
    (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hw₁ : Manifold.IsFundamentalCycle W.orientation w₁)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy₁ : Manifold.IsFundamentalCycle S.orientation y₁)
    (hb : singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y)
    (hb₁ : singularChainBoundary W.carrier 3 w₁ =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y₁) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain₃ α) w₁ : ℂ) * f (ρ.comap W.inEnd) y₁) := by
  -- the two cycles of the incoming end differ by the boundary of a chain `a`
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy₁
  -- `w₁` plus the image of `a` is a fundamental cycle of `W` with the boundary of `w`
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (2 + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  have hw₂ : Manifold.IsFundamentalCycle W.orientation (w₁ + singularChainPush 3 W.inEnd a) :=
    hw₁.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall 3 W.inEnd
      (fun x => hbd ▸ Or.inl ⟨x, rfl⟩) a)
  have hbw : singularChainBoundary W.carrier 3 w =
      singularChainBoundary W.carrier 3 (w₁ + singularChainPush 3 W.inEnd a) := by
    have e := singularChainBoundary_singularChainPush 3 W.inEnd a
    rw [map_add, e, hb, hb₁]
    change _ = _ + singularChainPush 2 W.inEnd (singularChainBoundary S.carrier 3 a)
    rw [ha, map_sub]
    abel
  -- so the two cycles of `W` differ by the boundary of a chain `b` and the image of `a`
  obtain ⟨b, hb'⟩ := W.exists_boundary_eq_sub hw hw₂ hbw
  have hw₁eq : w₁ = (w + singularChainBoundary W.carrier 4 b) - singularChainPush 3 W.inEnd a := by
    rw [hb']
    abel
  have hy₁eq : y₁ = y + singularChainBoundary S.carrier 3 a := by
    rw [ha]
    abel
  -- the integrands are equal: the state absorbs `a`, and the cocycle is `1` on boundaries
  refine congrArg _ (funext fun ρ => ?_)
  rw [hw₁eq, hy₁eq, amplitude_integrand_filling W f _ y hy a ρ, chainPhase_add_right,
    chainPhase_cochain₃_boundary hα ρ b, mul_one]

end FiniteGauge
