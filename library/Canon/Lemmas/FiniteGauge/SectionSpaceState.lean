/-
The state space of a surface is the quantum Hilbert space of the line bundle of the cocycle.
-/
import Canon.FiniteGauge.SectionSpace
import Canon.FiniteGauge.SurfaceLine
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.StateSpaceFinite
import Canon.Lemmas.FiniteGauge.StateSpaceLine
import Canon.Lemmas.FiniteGauge.StateSpaceThree

/-!
# The state space of a surface and the quantum Hilbert space of the line bundle

For a group `3`-cocycle `α` the state space `FiniteGauge.StateSpace α hα S` of a closed oriented
surface `S`, whose vectors are functions of the path transports of the flat bundles and of the
fundamental cycles, is the quantum Hilbert space `FiniteGauge.invariantSectionSpace` of the line bundle
of `α` over the principal bundles on `S`: a state is an invariant section of the line bundle,
and the hermitian form of the state space is the inner product of the sections, the sum over
the classes of bundles against the integral over the flat bundles.

## Main definitions

* `FiniteGauge.StateSpace.sectionSpaceEquiv hα y`: the linear isomorphism from the state space
  to the quantum Hilbert space of the line bundle.

## Main results

* `FiniteGauge.StateSpace.isInner_sectionSpaceEquiv`: the inner product of the sections of two
  states is the hermitian form of the state space.
-/

open CategoryTheory AlgebraicTopology BordismB
open scoped ComplexConjugate

noncomputable section

namespace FiniteGauge

namespace StateSpace

variable {G : Type} [Group G] [Finite G] {α : (Fin 3 → G) → Circle}
  {S : ClosedOrientedManifold 2}

/-- **The state space of a surface is the quantum Hilbert space of the line bundle of the
cocycle.**  The linear isomorphism sends a state `f` to the section whose value at a principal
bundle `P` is the function `(Sec, z) ↦ f (transport of P relative to Sec) z` of the choices
`Sec` of a point in every fibre of `P` and of the cycles `z` homologous to `y`. -/
def sectionSpaceEquiv (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (y : FundamentalCycle S) :
    StateSpace α hα S ≃ₗ[ℂ]
      invariantSectionSpace S (cycleLineBundle (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B y.chain) :=
  (equivThree hα S).trans (StateSpace₃.lineSectionsEquiv y.isFundamentalCycle)

variable {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- The values of the section of a state. -/
theorem sectionSpaceEquiv_apply (y : FundamentalCycle S) (f : StateSpace α hα S)
    (P : PrincipalBundleB G S.carrier) (Sec : ∀ x, P.proj ⁻¹' {x})
    (z : homologousChains y.chain) :
    (sectionSpaceEquiv hα y f P : P.line (fun a b c => α ![a, b, c]) y.chain).1 Sec z =
      f (P.toPathTransport Sec) z :=
  rfl

/-- **The inner product of the sections is the hermitian form of the state space**: the sum
over the isomorphism classes of principal bundles, weighted by the inverse numbers of
automorphisms, of the inner products of the values of the sections of two states is the
integral over the flat bundles of the product of the states, on every fundamental cycle. -/
theorem isInner_sectionSpaceEquiv (y : FundamentalCycle S) :
    IsInner fun f f' : StateSpace α hα S =>
      inner ℂ (sectionSpaceEquiv hα y f) (sectionSpaceEquiv hα y f') := by
  intro z hz f f'
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hzm : z ∈ homologousChains y.chain :=
    Manifold.IsFundamentalCycle.exists_boundary_eq_sub y.isFundamentalCycle hz
  have hF : ∀ (ρ : PathTransport S.carrier G) (k : S.carrier → G),
      conj (f (ρ.gauge k) z) * f' (ρ.gauge k) z = conj (f ρ z) * f' ρ z := by
    intro ρ k
    have h1 := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).2.1 ρ k z hz
    have h2 := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f').2.1 ρ k z hz
    change f (ρ.gauge k) z = _ * f ρ z at h1
    change f' (ρ.gauge k) z = _ * f' ρ z at h2
    rw [h1, h2, map_mul, mul_mul_mul_comm, conj_circle_mul, one_mul]
  have hK : ∀ (P : PrincipalBundleB G S.carrier) (Sec : ∀ x, P.proj ⁻¹' {x}),
      inner ℂ (sectionSpaceEquiv hα y f P) (sectionSpaceEquiv hα y f' P) =
        conj (f (P.toPathTransport Sec) z) * f' (P.toPathTransport Sec) z := fun P Sec =>
    P.inner_lineSpace (fun a b c => α ![a, b, c]) y.chain _ _ Sec ⟨z, hzm⟩
  change ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB G S.carrier)),
    (Nat.card (Aut c.out) : ℂ)⁻¹ *
      inner ℂ (sectionSpaceEquiv hα y f c.out) (sectionSpaceEquiv hα y f' c.out) = _
  rw [← finsum_isoClass_eq_bundleIntegral hS (fun ρ => conj (f ρ z) * f' ρ z) hF
    (fun P => inner ℂ (sectionSpaceEquiv hα y f P) (sectionSpaceEquiv hα y f' P)) hK]
  exact finsum_congr fun c => (div_eq_inv_mul _ _).symm

end StateSpace

end FiniteGauge
