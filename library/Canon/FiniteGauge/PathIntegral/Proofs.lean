/-
Chern–Simons theory with a finite gauge group is a three-dimensional topological quantum field
theory on the oriented bordism category: proof.
-/
import Canon.FiniteGauge.PathIntegral.Statements
import Canon.Lemmas.FiniteGauge.BoundaryFiniteness
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.PathIntegralTheory
import Canon.Lemmas.FiniteGauge.RelativeBundle

/-!
# Chern–Simons theory with a finite gauge group: proof

The theory is `FiniteGauge.dwTQFT`, Dijkgraaf–Witten theory: a closed oriented surface goes to
its state space and the class of a bordism to its amplitude.  For every cycle that represents
the fundamental class of a surface the state space is identified with the invariant sections of
the line bundle of the cocycle, and under this identification the amplitude is the path
integral.
-/

universe u

open CategoryTheory MonoidalCategory BordismB AlgebraicTopology
open scoped TensorProduct

namespace FiniteGauge

/-- Chern–Simons theory with a finite gauge group `Γ` at the level of a circle-valued
`3`-cocycle `ω` is a three-dimensional topological quantum field theory on the oriented bordism
category: bundles over closed manifolds form a groupoid with finitely many classes and finite
automorphism groups, the action of a bundle over a closed oriented `3`-manifold depends only on
its class, the cocycle gives a hermitian line bundle over the bundles on a closed oriented
surface, the action of a bundle on a chain between cycles of two surfaces is a unitary map of
lines compatible with gluing, the push-forward is a finite sum, and there is a theory `Z` whose
state spaces are the invariant sections, with tensor products the products of sections, and
whose maps are the path integrals; proved.

Route: Freed's lines cite Freed and Quinn; their proof is that of their Theorem 2.13 (the
quantization of the classical theory of their Theorem 1.7 is a field theory), which is here the
functor `FiniteGauge.dwTQFT`, built in the model where a bundle with a point in every fibre is its
path transport and the path integrals (2.9), (2.12) are `FiniteGauge.bundleIntegral`. Of the parts
of Theorem 2.13, (a) is `FiniteGauge.amplitude_eq_of_equiv` with `FiniteGauge.amplitude_ofDiffeo`,
(c) is `FiniteGauge.amplitude_sum` and (d), the gluing law, is `FiniteGauge.amplitude_comp`, where
Lemma 2.4 on the measure of a gluing is
`BordismB.IsGluing.bundleIntegral_eq_bundleIntegral_bundleIntegral`; (b), on reversed orientations,
is no part of the text. The departure is the dictionary from that model to the bundles and lines of
the text. State spaces (2.10): a state of that model, a function of a path transport and of a
fundamental cycle, is an invariant section of the line bundle of the cocycle, by
`FiniteGauge.StateSpace₃.lineSectionsEquiv` (every path transport is that of a bundle with a choice
of points, `FiniteGauge.PrincipalBundleB.exists_toPathTransport_eq`; the fundamental cycles of a
closed surface are the chains homologous to one of them,
`Manifold.IsFundamentalCycle.exists_boundary_eq_sub` and
`Manifold.IsFundamentalCycle.add_boundary`). The measure of (2.1), inverse orders of automorphism
groups, against the gauge classes of path transports:
`FiniteGauge.finsum_isoClass_costructuredArrow_eq_bundleIntegral` (classes by
`FiniteGauge.PrincipalBundleB.isIsomorphic_of_toPathTransport_eq_gauge` and
`FiniteGauge.PrincipalBundleB.exists_costructuredArrow_toPathTransport_eq`, automorphisms by
`FiniteGauge.PrincipalBundleB.card_aut_costructuredArrow`). The path integral is then the amplitude:
the action with boundary has the values `FiniteGauge.PrincipalBundleB.chainAction_apply`, so the sum
over the bundles with a fixed boundary value is an integral over flat bundles,
`FiniteGauge.finsum_lineBundle_map_apply_eq_bundleIntegral`, and for a fundamental chain of a
bordism it is the amplitude, `FiniteGauge.finsum_lineBundle_map_toLineSections` and
`FiniteGauge.pathIntegral_toLineSections`; the tensor products (the isometry (1.13) of Theorem 1.7
(c), and Theorem 2.13 (c)) on sections: `FiniteGauge.StateSpace₃.toLineSections_tensorEquiv_apply`,
from `FiniteGauge.StateSpace₃.tensorEquiv_tmul_apply` and `Manifold.IsFundamentalCycle.sum`;
together `FiniteGauge.exists_tqft_sections_isTensorSection_pathIntegral`. The classical statements:
finiteness of the groupoid of bundles by
`FiniteGauge.PrincipalBundleB.finite_isoClass_of_compactSpace` and
`FiniteGauge.PrincipalBundleB.finite_aut`, with a fixed restriction by
`FiniteGauge.PrincipalBundleB.finite_isoClass_costructuredArrow` and
`FiniteGauge.PrincipalBundleB.finite_aut_costructuredArrow`; cycles that represent the fundamental
class of a closed manifold and chains that represent a bordism between two of them by
`BordismB.ClosedOrientedManifold.exists_isFundamentalCycle` and
`BordismB.exists_isFundamentalCycle_boundary_eq`; the action of a closed manifold (Theorem 1.7 (a),
(1.10)) by `FiniteGauge.PrincipalBundleB.closedAction_eq_of_iso`: it does not depend on the points
by Stokes' theorem for the prism between two choices
(`FiniteGauge.PrincipalBundleB.linearCombination_prismCochain_boundary`), nor on the cycle, two
cycles differing by a boundary (`BordismB.ClosedOrientedManifold.exists_boundary_eq_sub`,
`FiniteGauge.PrincipalBundleB.chainWeight_singularChainBoundary`), and is carried by isomorphisms
(`FiniteGauge.PrincipalBundleB.chainWeight_mapPoints`); the lines, there the integration lines of
their Appendix B, by `FiniteGauge.PrincipalBundleB.finrank_line`, the singular `3`-cycles of a
closed surface being boundaries (`Manifold.exists_boundary_eq_of_finrank_lt`); the action with
boundary and its gluing (Theorem 1.7 (d), as the composition of the actions of two chains) by
`FiniteGauge.PrincipalBundleB.norm_chainAction_apply` and
`FiniteGauge.PrincipalBundleB.chainAction_eq_comp`, which rest on
`FiniteGauge.PrincipalBundleB.chainAction_apply`: the rule for the values holds for every choice of
points by `FiniteGauge.PrincipalBundleB.chainWeight_mul_prismCochain`, again Stokes' theorem for the
prism. -/
theorem exists_tqft_pathIntegral_proved (Γ : Type) [Group Γ] [Finite Γ] (ω : Γ → Γ → Γ → Circle)
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    (∀ (d : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) X],
        IsGroupoid (PrincipalBundleB Γ X) ∧
          Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) ∧
          ∀ P : PrincipalBundleB Γ X, Finite (Aut P)) ∧
      (∀ X : ClosedOrientedManifold 3,
        Nonempty (FundamentalCycle X) ∧
          ∀ (x x' : FundamentalCycle X) (P P' : PrincipalBundleB Γ X.carrier)
            (S : ∀ p, P.proj ⁻¹' {p}) (S' : ∀ p, P'.proj ⁻¹' {p}),
            Nonempty (P ≅ P') → P.closedAction ω hω S x = P'.closedAction ω hω S' x') ∧
      (∀ Y : ClosedOrientedManifold 2,
        Nonempty (FundamentalCycle Y) ∧
          ∀ (y : FundamentalCycle Y) (Q : PrincipalBundleB Γ Y.carrier),
            Module.finrank ℂ ((lineBundle ω hω y).obj Q) = 1) ∧
      (∀ {X : Type} [TopologicalSpace X] {Y₀ Y₁ Y₂ : ClosedOrientedManifold 2}
        {ι₀ : C(Y₀.carrier, X)} {ι₁ : C(Y₁.carrier, X)} {ι₂ : C(Y₂.carrier, X)}
        {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} {y₂ : FundamentalCycle Y₂}
        (z : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₁.push ι₁))
        (z' : AlgebraicTopology.ChainBetween (y₁.push ι₁) (y₂.push ι₂))
        (z'' : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₂.push ι₂))
        (P : PrincipalBundleB Γ X),
        (∀ l, ‖P.chainAction ω hω z l‖ = ‖l‖) ∧
          (z''.chain = z.chain + z'.chain →
            P.chainAction ω hω z'' = P.chainAction ω hω z' ∘ₗ P.chainAction ω hω z)) ∧
      (∀ {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁),
        (∀ (y₀ : FundamentalCycle Y₀) (y₁ : FundamentalCycle Y₁),
            Nonempty (W.FundamentalChain y₀ y₁)) ∧
          ∀ (f : C(Y₁.carrier, W.carrier)) (Q : PrincipalBundleB Γ Y₁.carrier),
            Finite (Quotient (isIsomorphicSetoid (RelativeBundle f Q))) ∧
              ∀ a : RelativeBundle f Q, Finite (Aut a)) ∧
      ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
        (τ : ∀ (Y : ClosedOrientedManifold 2) (y : FundamentalCycle Y),
            (Z.obj Y ≃ₗ[ℂ] {s : ∀ Q : PrincipalBundleB Γ Y.carrier,
              (lineBundle ω hω y).obj Q // IsInvariantSection (lineBundle ω hω y) s})),
        (∀ (Y Y' : ClosedOrientedManifold 2) (y : FundamentalCycle Y)
          (y' : FundamentalCycle Y') (y'' : FundamentalCycle (Y ⊗ Y')) (x : Z.obj Y)
          (x' : Z.obj Y'),
          IsTensorSection ω hω (τ Y y x) (τ Y' y' x')
            (τ (Y ⊗ Y') y'' ((Functor.LaxMonoidal.μ Z.toFunctor Y Y').hom (x ⊗ₜ[ℂ] x')))) ∧
        ∀ {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁) (y₀ : FundamentalCycle Y₀)
          (y₁ : FundamentalCycle Y₁) (z : W.FundamentalChain y₀ y₁) (x : Z.obj Y₀)
          (Q : PrincipalBundleB Γ Y₁.carrier),
          (τ Y₁ y₁ ((Z.map (Hom.mk W)).hom x)).1 Q = pathIntegral ω hω z (τ Y₀ y₀ x) Q := by
  refine ⟨fun d X _ _ _ _ => ⟨inferInstance,
      PrincipalBundleB.finite_isoClass_of_compactSpace Γ d X, fun P => ?_⟩,
    fun X => ⟨?_, fun x x' P P' S S' ⟨e⟩ =>
      PrincipalBundleB.closedAction_eq_of_iso e hω S S' x x'⟩,
    fun Y => ⟨?_, fun y Q => Q.finrank_line hω y.chain
      (Manifold.IsFundamentalCycle.boundary_eq_zero y.isFundamentalCycle)
      fun c hc => Y.exists_boundary_eq hc⟩,
    fun {X} _ {Y₀ Y₁ Y₂ ι₀ ι₁ ι₂ y₀ y₁ y₂} z z' z'' P =>
      ⟨fun l => P.norm_chainAction_apply (fun c hc => Y₀.exists_boundary_eq hc)
        (fun c hc => Y₁.exists_boundary_eq hc) hω z l,
      fun h => P.chainAction_eq_comp (fun c hc => Y₀.exists_boundary_eq hc)
        (fun c hc => Y₁.exists_boundary_eq hc) (fun c hc => Y₂.exists_boundary_eq hc) hω z z' z''
        h⟩,
    fun {Y₀ Y₁} W => ⟨fun y₀ y₁ => ?_, fun f Q => ⟨?_, fun a => ?_⟩⟩, ?_⟩
  · have : Finite (ConnectedComponents X) :=
      ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin d)) X
    exact P.finite_aut
  · obtain ⟨x, hx⟩ := X.exists_isFundamentalCycle
    exact ⟨⟨x, hx⟩⟩
  · obtain ⟨y, hy⟩ := Y.exists_isFundamentalCycle
    exact ⟨⟨y, hy⟩⟩
  · obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle
      y₁.isFundamentalCycle
    exact ⟨⟨⟨w, hb⟩, hw⟩⟩
  · have : Finite (ConnectedComponents Y₁.carrier) :=
      ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin 2)) Y₁.carrier
    have : Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ W.carrier))) :=
      PrincipalBundleB.finite_isoClass_of_compactSpace_halfSpace Γ (2 + 1) W.carrier
    have := PrincipalBundleB.finite_isoClass_costructuredArrow f Q
    exact CostructuredArrow.finite_isoClass_core (PrincipalBundleB.pullbackFunctor Γ f) Q
  · have : Finite (ConnectedComponents W.carrier) :=
      ChartedSpace.finite_connectedComponents (EuclideanHalfSpace (2 + 1)) W.carrier
    have := PrincipalBundleB.finite_aut_costructuredArrow f
      ((CostructuredArrow.ofCore (PrincipalBundleB.pullbackFunctor Γ f) Q).obj a)
    exact CostructuredArrow.finite_aut_core (PrincipalBundleB.pullbackFunctor Γ f) Q a
  · exact exists_tqft_sections_isTensorSection_pathIntegral ω hω

end FiniteGauge
