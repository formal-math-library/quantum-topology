/-
The section of the product of two states, in the line bundle of the cocycle over the bundles on
a disjoint union, is the product of the sections of the two.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.StateSpaceLine
import Canon.Lemmas.FiniteGauge.StateSpaceTensor

/-!
# The product of two states as a section over the bundles on a disjoint union

A state of the gauge theory with finite gauge group on a closed oriented surface is an
invariant section of the line bundle of the cocycle (`FiniteGauge.StateSpace₃.toLineSections`).
The state space of a disjoint union of two surfaces is the tensor product of the state spaces
of the two, a pure tensor being the state whose value at a path transport and at the sum of two
cycles is the product of the values at the restrictions.  Read on sections: for fundamental
cycles `y`, `y'` of the two surfaces and `y''` of their disjoint union, the sum of `y` and `y'`
is homologous to `y''`, and the section of the product of two states takes at a bundle `Q`, a
choice of points and this sum the product of the values of the sections of the two states at
the restrictions of `Q`, the induced choices of points and the cycles `y` and `y'`.

## Main results

* `FiniteGauge.StateSpace₃.sum_mem_homologousChains`: the sum of fundamental cycles of two
  surfaces is homologous to every fundamental cycle of the disjoint union.
* `FiniteGauge.StateSpace₃.toLineSections_tensorEquiv_apply`: the values of the section of a
  product of two states.
-/

universe v

open CategoryTheory MonoidalCategory AlgebraicTopology BordismB
open scoped TensorProduct

noncomputable section

namespace FiniteGauge

namespace StateSpace₃

variable {Γ : Type v} [Group Γ] {ω : Γ → Γ → Γ → Circle} {hω : groupCohomology.IsMulCocycle₃B ω}
  {Y Y' : ClosedOrientedManifold 2} {y : singularChain Y.carrier 2}
  {y' : singularChain Y'.carrier 2} {y'' : singularChain (Y.sum Y').carrier 2}

/-- The sum of fundamental cycles of two closed oriented surfaces, pushed into the disjoint
union, is homologous to every fundamental cycle of the disjoint union. -/
theorem sum_mem_homologousChains (hy : Manifold.IsFundamentalCycle Y.orientation y)
    (hy' : Manifold.IsFundamentalCycle Y'.orientation y')
    (hy'' : Manifold.IsFundamentalCycle (Y.sum Y').orientation y'') :
    singularChainPush 2 (ContinuousMap.sumInl : C(Y.carrier, (Y.sum Y').carrier)) y +
        singularChainPush 2 (ContinuousMap.sumInr : C(Y'.carrier, (Y.sum Y').carrier)) y' ∈
      homologousChains y'' :=
  mem_of_isFundamentalCycle hy'' (Manifold.IsFundamentalCycle.sum hy hy')

variable [Fact (singularChainBoundary Y.carrier 2 y = 0)]
  [Fact (singularChainBoundary Y'.carrier 2 y' = 0)]
  [Fact (singularChainBoundary (Y.sum Y').carrier 2 y'' = 0)]

/-- **The section of the product of two states is the product of their sections.**  For
fundamental cycles `y`, `y'` of two closed oriented surfaces and `y''` of their disjoint union,
the section of the image of `f ⊗ f'` under the tensor comparison of the state spaces takes, at
a bundle `Q` over the disjoint union, a choice `S` of points and the sum of `y` and `y'`, the
product of the values of the sections of `f` and `f'` at the restrictions of `Q`, the choices
of points that `S` induces and the cycles `y` and `y'`. -/
theorem toLineSections_tensorEquiv_apply [Finite Γ]
    (hy : Manifold.IsFundamentalCycle Y.orientation y)
    (hy' : Manifold.IsFundamentalCycle Y'.orientation y')
    (hy'' : Manifold.IsFundamentalCycle (Y.sum Y').orientation y'')
    (f : StateSpace₃ ω hω Y) (f' : StateSpace₃ ω hω Y')
    (Q : PrincipalBundleB Γ (Y.sum Y').carrier) (S : ∀ x, Q.proj ⁻¹' {x})
    (c : homologousChains y'')
    (hc : (c : singularChain (Y.sum Y').carrier 2) =
      singularChainPush 2 (ContinuousMap.sumInl : C(Y.carrier, (Y.sum Y').carrier)) y +
        singularChainPush 2 (ContinuousMap.sumInr : C(Y'.carrier, (Y.sum Y').carrier)) y') :
    ((toLineSections hy'' (tensorEquiv ω hω Y Y' (f ⊗ₜ[ℂ] f'))).1 Q : Q.line ω y'').1 S c =
      ((toLineSections hy f).1 (Q.pullback ⟨Sum.inl, continuous_inl⟩) :
          (Q.pullback ⟨Sum.inl, continuous_inl⟩).line ω y).1
          (Q.pullbackPoints ⟨Sum.inl, continuous_inl⟩ S) (homologousChains.base y) *
        ((toLineSections hy' f').1 (Q.pullback ⟨Sum.inr, continuous_inr⟩) :
          (Q.pullback ⟨Sum.inr, continuous_inr⟩).line ω y').1
          (Q.pullbackPoints ⟨Sum.inr, continuous_inr⟩ S) (homologousChains.base y') := by
  have h := tensorEquiv_tmul_apply f f' (Q.toPathTransport S) y y'
  rw [← hc] at h
  have e : ((toLineSections hy f).1 (Q.pullback ⟨Sum.inl, continuous_inl⟩) :
      (Q.pullback ⟨Sum.inl, continuous_inl⟩).line ω y).1
      (Q.pullbackPoints ⟨Sum.inl, continuous_inl⟩ S) (homologousChains.base y) =
      f ((Q.pullback ⟨Sum.inl, continuous_inl⟩).toPathTransport
        (Q.pullbackPoints ⟨Sum.inl, continuous_inl⟩ S)) y := rfl
  have e' : ((toLineSections hy' f').1 (Q.pullback ⟨Sum.inr, continuous_inr⟩) :
      (Q.pullback ⟨Sum.inr, continuous_inr⟩).line ω y').1
      (Q.pullbackPoints ⟨Sum.inr, continuous_inr⟩ S) (homologousChains.base y') =
      f' ((Q.pullback ⟨Sum.inr, continuous_inr⟩).toPathTransport
        (Q.pullbackPoints ⟨Sum.inr, continuous_inr⟩ S)) y' := rfl
  rw [PrincipalBundleB.toPathTransport_pullbackPoints] at e e'
  exact h.trans (congrArg₂ (· * ·) e.symm e'.symm)

end StateSpace₃

end FiniteGauge
