/-
The state space of a closed manifold is the quantum Hilbert space of the line bundle of the
cocycle, in every dimension.
-/
import Canon.FiniteGauge.SectionSpace
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.SectionSpace
import Canon.Lemmas.FiniteGauge.StateSpaceFinite
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# The state space and the quantum Hilbert space of the line bundle of a cocycle

For a `(d + 1)`-cocycle `α` of a finite group the state space `FiniteGauge.StateSpace α hα S` of
a closed oriented manifold `S` of dimension `d`, whose vectors are functions of the path
transports of the flat bundles and of the fundamental cycles, is the quantum Hilbert space
`FiniteGauge.invariantSectionSpace` of the line bundle of `α` over the principal bundles on `S`
(`FiniteGauge.bundleLineFunctor`): a state is an invariant section of the line bundle, and the
hermitian form of the state space is the inner product of the sections, the sum over the
classes of bundles against the integral over the flat bundles.

## Main definitions

* `FiniteGauge.StateSpace.toBundleLine f P`: the element of the line of a bundle that a state
  gives.
* `FiniteGauge.StateSpace.sectionsEquiv`: the linear isomorphism from the state space to the
  quantum Hilbert space of the line bundle.

## Main results

* `FiniteGauge.StateSpace.isInner_sectionsEquiv`: the inner product of the sections of two
  states is the hermitian form of the state space.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

namespace StateSpace

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- The element of the line of a principal bundle `P` that a state `f` gives: the function
`(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
def toBundleLine (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier) :
    nerveBundleLine α hα P :=
  nerveBundleLine.mk (fun Sec y => f (P.toPathTransport Sec) y.chain)
    (fun Sec y y' a h => by
      rw [h]
      exact (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).2.2 _ _ a
        y.isFundamentalCycle)
    (fun Sec Sec' y => by
      rw [P.toPathTransport_eq_gauge Sec Sec']
      exact (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).2.1 _ _ _
        y.isFundamentalCycle)

/-- The values of the element of the line of a bundle that a state gives. -/
@[simp]
theorem toBundleLine_apply (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
    (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S) :
    toBundleLine f P Sec y = f (P.toPathTransport Sec) y.chain :=
  rfl

/-- **A state is an invariant section of the line bundle of the cocycle.**  The linear map from
the state space of the closed oriented manifold `S` to the quantum Hilbert space of the line
bundle sends a state `f` to the section whose value at a principal bundle `P` is the function
`(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
def toSections : StateSpace α hα S →ₗ[ℂ] invariantSectionSpace S (bundleLineFunctor α hα S) where
  toFun f := invariantSectionSpace.mk (fun P => toBundleLine f P)
    ((ModuleCat.mem_sectionsSubmodule_iff
      (bundleLineFunctor α hα S ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) _).mpr fun {P Q} φ => by
        refine nerveBundleLine.ext fun Sec y => ?_
        change f (P.toPathTransport ((inv φ).mapPoints Sec)) y.chain =
          f (Q.toPathTransport Sec) y.chain
        rw [PrincipalBundleB.toPathTransport_mapPoints (inv φ) Sec])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of the section of a state. -/
theorem toSections_apply (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
    (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S) :
    (show nerveBundleLine α hα P from toSections f P) Sec y = f (P.toPathTransport Sec) y.chain :=
  rfl

/-- **A state is determined by its section**: by its values on the transports of the principal
bundles and on the fundamental cycles. -/
theorem toSections_injective : Function.Injective (toSections (α := α) (hα := hα) (S := S)) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) S.carrier
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  change f τ y = 0
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨P, Sec, rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq hS τ
    exact congrArg (fun s : invariantSectionSpace S (bundleLineFunctor α hα S) =>
      (show nerveBundleLine α hα P from s P) Sec ⟨y, hy⟩) hf
  · exact (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).1 τ y hy

/-- **Every invariant section of the line bundle of the cocycle comes from a state.** -/
theorem toSections_surjective :
    Function.Surjective (toSections (α := α) (hα := hα) (S := S)) := by
  classical
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) S.carrier
  intro s
  choose P Sec hP using fun τ : PathTransport S.carrier G =>
    PrincipalBundleB.exists_toPathTransport_eq hS τ
  -- the section as a family of elements of the lines
  let t : ∀ Q : PrincipalBundleB G S.carrier, nerveBundleLine α hα Q := fun Q => s Q
  have ht : ∀ {Q Q' : PrincipalBundleB G S.carrier} (φ : Q ⟶ Q') (SecQ : ∀ x, Q'.proj ⁻¹' {x})
      (y : FundamentalCycle S), t Q' SecQ y = t Q ((inv φ).mapPoints SecQ) y :=
    fun {Q Q'} φ SecQ y => (congrArg (fun l : nerveBundleLine α hα Q' => l SecQ y)
      (invariantSectionSpace.map_apply s φ)).symm
  -- the value of the section at a path transport and a cycle
  let v : PathTransport S.carrier G → FundamentalCycle S → ℂ := fun τ y => t (P τ) (Sec τ) y
  have hv : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x})
      (y : FundamentalCycle S), v (Q.toPathTransport SecQ) y = t Q SecQ y := by
    intro Q SecQ y
    obtain ⟨φ, hφ⟩ := PrincipalBundleB.exists_hom_mapPoints_eq (Sec (Q.toPathTransport SecQ))
      SecQ (hP _)
    have key : (inv φ).mapPoints SecQ = Sec (Q.toPathTransport SecQ) :=
      (congrArg (inv φ).mapPoints hφ.symm).trans (PrincipalBundleB.mapPoints_inv_mapPoints φ _)
    exact ((ht φ SecQ y).trans (by rw [key])).symm
  -- the state
  let f : PathTransport S.carrier G → singularChain S.carrier d → ℂ := fun τ y =>
    if h : Manifold.IsFundamentalCycle S.orientation y then v τ ⟨y, h⟩ else 0
  have hf : f ∈ stateSubmodule α S := by
    refine ⟨fun τ y hy => dif_neg hy, fun τ k y hy => ?_, fun τ y b hy => ?_⟩
    · change (if h : Manifold.IsFundamentalCycle S.orientation y then v (τ.gauge k) ⟨y, h⟩
          else 0) =
        (chainPhase (τ.prism α k) y : ℂ) *
          (if h : Manifold.IsFundamentalCycle S.orientation y then v τ ⟨y, h⟩ else 0)
      rw [dif_pos hy, dif_pos hy]
      have key : ∀ (Q : PrincipalBundleB G S.carrier) (SecQ : ∀ x, Q.proj ⁻¹' {x})
          (y : FundamentalCycle S), v ((Q.toPathTransport SecQ).gauge k) y =
            (chainPhase ((Q.toPathTransport SecQ).prism α k) y.chain : ℂ) *
              v (Q.toPathTransport SecQ) y := by
        intro Q SecQ y
        let Sec' : ∀ x, Q.proj ⁻¹' {x} := fun x =>
          ⟨MulOpposite.op (k x) • (SecQ x : Q.TotalSpace),
            (Q.isQuotientCoveringMap.map_smul _).trans (SecQ x).2⟩
        have hk : Q.gaugeDiff SecQ Sec' = k :=
          funext fun x => (Q.gaugeDiff_eq_iff SecQ Sec' x (k x)).mpr rfl
        have h1 := Q.toPathTransport_eq_gauge SecQ Sec'
        have h2 := nerveBundleLine.apply_points (t Q) SecQ Sec' y
        rw [hk] at h1 h2
        rw [← h1, hv, hv]
        exact h2
      have h3 := key (P τ) (Sec τ) ⟨y, hy⟩
      rwa [hP τ] at h3
    · have hy' : Manifold.IsFundamentalCycle S.orientation
          (HAdd.hAdd (β := singularChain S.carrier d) y
            (singularChainBoundary S.carrier (d + 1) b)) :=
        Manifold.IsFundamentalCycle.add_singularChainBoundary (o := S.orientation) hy b rfl
      change (if h : Manifold.IsFundamentalCycle S.orientation
          (HAdd.hAdd (β := singularChain S.carrier d) y
            (singularChainBoundary S.carrier (d + 1) b)) then
          v τ ⟨HAdd.hAdd (β := singularChain S.carrier d) y
            (singularChainBoundary S.carrier (d + 1) b), h⟩
          else 0) =
        (chainPhase (τ.cochain α) b : ℂ) *
          (if h : Manifold.IsFundamentalCycle S.orientation y then v τ ⟨y, h⟩ else 0)
      rw [dif_pos hy', dif_pos hy]
      have h4 := nerveBundleLine.apply_eq_of_chain_eq (t (P τ)) (Sec τ) (y := ⟨y, hy⟩)
        (y' := ⟨_, hy'⟩) (a := b) rfl
      rw [PrincipalBundleB.transportCochain_eq_cochain, hP τ] at h4
      exact h4
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun Q => ?_)⟩
  refine nerveBundleLine.ext (hα := hα) fun SecQ y => ?_
  change (if h : Manifold.IsFundamentalCycle S.orientation y.chain then
      v (Q.toPathTransport SecQ) ⟨y.chain, h⟩ else 0) = t Q SecQ y
  rw [dif_pos y.isFundamentalCycle, hv]

/-- **The state space is the quantum Hilbert space of the line bundle of the cocycle**, in every
dimension: the linear equivalence that sends a state `f` to the section whose value at a
principal bundle `P` is the function `(Sec, y) ↦ f (transport of P relative to Sec) y`. -/
def sectionsEquiv : StateSpace α hα S ≃ₗ[ℂ] invariantSectionSpace S (bundleLineFunctor α hα S) :=
  LinearEquiv.ofBijective toSections ⟨toSections_injective, toSections_surjective⟩

/-- The values of the section of a state. -/
theorem sectionsEquiv_apply (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier)
    (Sec : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle S) :
    (show nerveBundleLine α hα P from sectionsEquiv f P) Sec y =
      f (P.toPathTransport Sec) y.chain :=
  rfl

/-- **The inner product of the sections is the hermitian form of the state space**: the sum
over the isomorphism classes of principal bundles, weighted by the inverse numbers of
automorphisms, of the inner products of the values of the sections of two states is the
integral over the flat bundles of the product of the states, on every fundamental cycle. -/
theorem isInner_sectionsEquiv :
    IsInner fun f f' : StateSpace α hα S => inner ℂ (sectionsEquiv f) (sectionsEquiv f') := by
  intro z hz f f'
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  have hS : SemilocallySimplyConnected S.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) S.carrier
  have hF : ∀ (ρ : PathTransport S.carrier G) (k : S.carrier → G),
      conj (f (ρ.gauge k) z) * f' (ρ.gauge k) z = conj (f ρ z) * f' ρ z := by
    intro ρ k
    have h1 := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).2.1 ρ k z hz
    have h2 := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f').2.1 ρ k z hz
    change f (ρ.gauge k) z = _ * f ρ z at h1
    change f' (ρ.gauge k) z = _ * f' ρ z at h2
    rw [h1, h2, map_mul, mul_mul_mul_comm, conj_circle_mul, one_mul]
  have hK : ∀ (P : PrincipalBundleB G S.carrier) (Sec : ∀ x, P.proj ⁻¹' {x}),
      inner ℂ (show nerveBundleLine α hα P from sectionsEquiv f P)
          (show nerveBundleLine α hα P from sectionsEquiv f' P) =
        conj (f (P.toPathTransport Sec) z) * f' (P.toPathTransport Sec) z := fun P Sec =>
    nerveBundleLine.inner_eq _ _ Sec ⟨z, hz⟩
  change inner ℂ (sectionsEquiv f) (sectionsEquiv f') = _
  rw [invariantSectionSpace.inner_def,
    ← finsum_isoClass_eq_bundleIntegral hS (fun ρ => conj (f ρ z) * f' ρ z) hF
      (fun P => inner ℂ (show nerveBundleLine α hα P from sectionsEquiv f P)
        (show nerveBundleLine α hα P from sectionsEquiv f' P)) hK]
  exact finsum_congr fun c => (div_eq_inv_mul _ _).symm

end StateSpace

end FiniteGauge
