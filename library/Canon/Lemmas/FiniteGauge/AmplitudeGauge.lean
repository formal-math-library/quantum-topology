/-
The integrand of the amplitude of a bordism under an arbitrary gauge transformation.
-/
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# The integrand of the amplitude under gauge transformations

The amplitude of a bordism `W` on a state `f` of the incoming end is an integral, over the flat
bundles `ρ` on `W`, of the action of `ρ` on a fundamental cycle times the value of `f` on the
restriction of `ρ` to the incoming end.  `FiniteGauge.amplitude_integrand_gauge` says that this
integrand is invariant under the gauge transformations that are trivial on the outgoing end.
This file gives the law for all gauge transformations:

* `FiniteGauge.amplitude_integrand_gauge_out`: under a gauge transformation `k`, the integrand
  is multiplied by the value, on the fundamental cycle of the outgoing end, of the prism cochain
  of the restriction of `k` to the outgoing end.

This is the law by which the amplitude of a state is a state of the outgoing end, and by which
the integrands on two bordisms with a common end combine to a gauge invariant function.
-/

open AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {S S' : ClosedOrientedManifold 2}

/-- The integrand of the amplitude of a bordism under any gauge transformation: the action
changes by the values of the prism cochain on the two ends, the state by its value on the
incoming end; the value of the prism cochain on the outgoing end remains. -/
theorem amplitude_integrand_gauge_out (hα : groupCohomology.IsMulCocycle₃B α) (W : BordismB S S')
    (f : StateSpace₃ α hα S) (w : singularChain W.carrier 3) (y : singularChain S.carrier 2)
    (y' : singularChain S'.carrier 2) (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hw : singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y)
    (ρ : PathTransport W.carrier G) (k : W.carrier → G) :
    (chainPhase ((ρ.gauge k).cochain₃ α) w : ℂ) * f ((ρ.gauge k).comap W.inEnd) y =
      (chainPhase ((ρ.comap W.outEnd).prism₃ α (k ∘ W.outEnd)) y' : ℂ) *
        ((chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  have e1 : (ρ.gauge k).comap W.inEnd = (ρ.comap W.inEnd).gauge (k ∘ W.inEnd) :=
    PathTransport.ext' fun γ => rfl
  have e2 : (ρ.prism₃ α k) ∘ singularSimplexMap 2 W.inEnd =
      (ρ.comap W.inEnd).prism₃ α (k ∘ W.inEnd) := rfl
  have e3 : (ρ.prism₃ α k) ∘ singularSimplexMap 2 W.outEnd =
      (ρ.comap W.outEnd).prism₃ α (k ∘ W.outEnd) := rfl
  rw [e1, f.2.2.1 _ _ y hy, ρ.cochain₃_gauge hα k, chainPhase_add_left,
    chainPhase_singularCoboundary, hw, chainPhase_sub_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush, e2, e3]
  have hne : ((chainPhase ((ρ.comap W.inEnd).prism₃ α (k ∘ W.inEnd)) y : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [Circle.coe_mul, Circle.coe_div]
  field_simp

end FiniteGauge
