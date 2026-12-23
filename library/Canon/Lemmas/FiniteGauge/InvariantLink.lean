/-
The twisted partition function of finite gauge theory is the Dijkgraaf–Witten invariant.
-/
import Canon.FiniteGauge.Action
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.Covering.OrbitCount
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.Triangulation.OrientationCycle

/-!
# The twisted partition function is the Dijkgraaf–Witten invariant

The library has two forms of the Dijkgraaf–Witten invariant of a closed oriented `3`-manifold
`M`, for a finite group `Γ` and a `3`-cocycle `α` with values in the circle.

* `FiniteGauge.twistedPartitionFunction α hα o`, for an oriented triangulation `o` of `M`: the
  sum over the isomorphism classes of principal `Γ`-bundles `P` over `M` of the action
  `⟨P^*[α], [M]⟩` divided by the number of automorphisms of `P`.
* `FiniteGauge.IsDijkgraafWittenInvariant₃ α hα o z`, for an orientation `o` of the manifold
  `M`: `z` is the sum over the homomorphisms `γ` from the fundamental group to `Γ` of
  `⟨γ^*α, [M]⟩`, divided by the order of `Γ`, where `[M]` is a singular fundamental cycle.

This file proves that they agree on a connected manifold: when the chain of the oriented
triangulation is a fundamental cycle for the orientation of the manifold, the twisted partition
function is the Dijkgraaf–Witten invariant.

## Main results

* `FiniteGauge.PrincipalBundleB.holonomy_fromPath`: the holonomy of a bundle on the class of a
  loop is the inverse of the transport of the loop.
* `FiniteGauge.PrincipalBundleB.action_eq_chainPhase`: the action of a bundle is the value of
  the cochain of its path transport on the chain of the oriented triangulation.
* `FiniteGauge.PrincipalBundleB.holonomyAction₃_holonomy`: the action of the holonomy of a bundle
  is the action of the bundle.
* `FiniteGauge.twistedPartitionFunction_eq_finsum_action`: the twisted partition function as a
  sum over the homomorphisms from the fundamental group, divided by the order of the group.
* `FiniteGauge.isDijkgraafWittenInvariant_twistedPartitionFunction`, and
  `FiniteGauge.isDijkgraafWittenInvariant_twistedPartitionFunction_of_chartedSpace` for a
  connected manifold without boundary: the twisted partition function is the
  Dijkgraaf–Witten invariant.
-/

open AlgebraicTopology CategoryTheory Simplicial

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ]

/-- The holonomy of a principal bundle at the chosen point over `x` sends the class of a loop at
`x` to the inverse of the transport of the loop. -/
theorem holonomy_fromPath {X : Type u} [TopologicalSpace X] (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) {x : X} (p : Path x x) :
    P.holonomy (S x) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      (P.transport S p)⁻¹ := by
  have h1 := P.op_holonomy_smul (S x) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  have h2 := P.op_transport_smul_monodromy S p
  have h3 : (MulOpposite.op (P.transport S p) * MulOpposite.op (P.holonomy (S x)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) • (S x : P.TotalSpace) =
      (1 : Γᵐᵒᵖ) • (S x : P.TotalSpace) := by
    rw [mul_smul, h1, one_smul]
    exact h2
  have h4 := P.isQuotientCoveringMap.isCancelSMul.right_cancel' _ _ _ h3
  rw [← MulOpposite.op_mul, MulOpposite.op_eq_one_iff] at h4
  exact eq_inv_of_mul_eq_one_left h4

variable {X : Type} [TopologicalSpace X]

/-- The action of a principal bundle on an oriented triangulation, for a group `3`-cocycle, is
the value on the chain `∑ sign Δ • Δ` of the cochain of its path transport, relative to any
choice of a point in every fibre. -/
theorem action_eq_chainPhase (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 3)
    (S : ∀ x, P.proj ⁻¹' {x}) :
    P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o =
      chainPhase ((P.toPathTransport S).cochain₃ ω) o.singularChain := by
  rw [action, charNumber, P.charClass_eq_mk_charCochain hω S,
    TriangulationB.kronecker_mk_fundamentalClass, chainPhase,
    TriangulationB.Orientation.singularChain]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single]
  rfl

/-- The action of the homomorphism that is the holonomy of a principal bundle `P`, on the chain
of an oriented triangulation of a path-connected space, is the action of `P`. -/
theorem holonomyAction₃_holonomy [PathConnectedSpace X] (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 3) {x : X} (e : P.proj ⁻¹' {x}) :
    holonomyAction₃ ω x (P.holonomy e) o.singularChain =
      P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o := by
  classical
  let S : ∀ y, P.proj ⁻¹' {y} :=
    Function.update (fun y => (P.nonempty_fiber y).some) x e
  have hS : S x = e := Function.update_self ..
  have hτ : ∀ p : Path x x,
      P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        ((P.toPathTransport S).toFun p)⁻¹ := fun p => by
    rw [← hS, P.holonomy_fromPath S p]
    rfl
  have hex := exists_pathTransport_holonomy x (P.holonomy e)
  rw [holonomyAction₃, P.action_eq_chainPhase hω o S]
  exact chainPhase_cochain₃_eq_of_forall_loop hω _ _ x
    (fun p => inv_injective ((hex.choose_spec p).symm.trans (hτ p)))
    o.singularChainBoundary_singularChain

end PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type} [TopologicalSpace X]

/-- **The twisted partition function as a sum over homomorphisms.**  On a path-connected,
locally path-connected and semilocally simply connected space with an oriented triangulation,
for a finite group `Γ` and a cocycle `ω` of any degree, the partition function twisted by `ω`
is `|Γ|⁻¹` times the sum, over the homomorphisms `γ` from the fundamental group to `Γ`, of the
action of a principal bundle `P γ` with holonomy `γ`. -/
theorem twistedPartitionFunction_eq_finsum_action [Finite Γ] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) {d : ℕ}
    {ω : (Fin d → Γ) → Circle} (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    {T : TriangulationB X} (o : T.Orientation d) (x : X)
    (P : (FundamentalGroup X x →* Γ) → PrincipalBundleB Γ X)
    (e : ∀ γ, (P γ).proj ⁻¹' {x}) (he : ∀ γ, (P γ).holonomy (e γ) = γ) :
    twistedPartitionFunction ω hω o =
      (Nat.card Γ : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup X x →* Γ, ((P γ).action ω hω o : ℂ) := by
  classical
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  have hfinQ : Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :=
    finite_isoClass_of_triangulation T
  have hfinH : Finite (FundamentalGroup X x →* Γ) :=
    (MulAction.finite_orbitRel_quotient_iff Γ _).mp
      (Finite.of_equiv _ (PrincipalBundleB.isoClassEquivConjClass hX x))
  let f : (FundamentalGroup X x →* Γ) → Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) :=
    fun γ => Quotient.mk _ (P γ)
  have hf : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with
    | h Q =>
      obtain ⟨e'⟩ := Q.nonempty_fiber x
      refine ⟨Q.holonomy e', Quotient.sound ?_⟩
      change IsIsomorphic (P (Q.holonomy e')) Q
      rw [PrincipalBundleB.isIsomorphic_iff_conj _ Q (e _) e']
      exact ⟨1, fun c => by rw [he, one_mul, inv_one, mul_one]⟩
  have hfiber : ∀ γ γ' : FundamentalGroup X x →* Γ, f γ = f γ' ↔ γ ∈ MulAction.orbit Γ γ' := by
    intro γ γ'
    rw [MonoidHom.mem_orbit_conjMulAction_iff γ' γ]
    have hiff := (P γ').isIsomorphic_iff_conj (P γ) (e γ') (e γ)
    rw [he, he] at hiff
    rw [← hiff]
    constructor
    · intro h
      exact (isIsomorphicSetoid _).symm (Quotient.exact h)
    · intro h
      exact Quotient.sound ((isIsomorphicSetoid _).symm h)
  let n : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → ℕ := fun q => Nat.card (Aut q.out)
  have hn : ∀ γ : FundamentalGroup X x →* Γ, n (f γ) = Nat.card (MulAction.stabilizer Γ γ) := by
    intro γ
    obtain ⟨i⟩ : IsIsomorphic (f γ).out (P γ) := Quotient.mk_out (s := isIsomorphicSetoid _) (P γ)
    rw [MonoidHom.stabilizer_conjMulAction]
    change Nat.card (Aut (f γ).out) = _
    rw [Nat.card_congr i.conjAut.toEquiv, (P γ).card_aut (e γ), he]
  let W : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → ℂ :=
    Quotient.lift (fun Q : PrincipalBundleB Γ X => (Q.action ω hω o : ℂ))
      (fun Q Q' (h : IsIsomorphic Q Q') => h.elim fun i => by
        rw [PrincipalBundleB.action, PrincipalBundleB.charNumber,
          PrincipalBundleB.charClass_eq_of_hom i.hom hω]
        rfl)
  have key := MulAction.finsum_div_eq_finsum_comp_div_card Γ (FundamentalGroup X x →* Γ) ℂ f hf
    hfiber n hn W
  rw [inv_mul_eq_div]
  refine Eq.trans ?_ key
  rw [twistedPartitionFunction]
  refine finsum_congr fun c => ?_
  induction c using Quotient.inductionOn with
  | h Q =>
    obtain ⟨i⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid _) Q).out Q :=
      Quotient.mk_out (s := isIsomorphicSetoid _) Q
    change (Q.action ω hω o : ℂ) / (Nat.card (Aut Q) : ℂ) =
      (Q.action ω hω o : ℂ) / (Nat.card (Aut (Quotient.mk (isIsomorphicSetoid _) Q).out) : ℂ)
    rw [Nat.card_congr i.conjAut.toEquiv]

open scoped Manifold in
/-- **The twisted partition function is the Dijkgraaf–Witten invariant.**  Let `M` be a
path-connected manifold, locally path-connected and semilocally simply connected, with an
oriented triangulation whose chain `∑ sign Δ • Δ` is a fundamental cycle for the orientation
`o`.  For a finite group `Γ` and a `3`-cocycle `α`, the partition function of the gauge theory
twisted by `α`, the sum of `⟨P^*α, [M]⟩ / #Aut P` over the classes of principal bundles, is the
Dijkgraaf–Witten invariant of `(M, o)`, the sum of `⟨γ^*α, [M]⟩` over the homomorphisms `γ` of
the fundamental group divided by the order of `Γ`. -/
theorem isDijkgraafWittenInvariant_twistedPartitionFunction [Finite Γ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) {α : Γ → Γ → Γ → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (o : Manifold.Orientation I M)
    {T : TriangulationB M} (oT : T.Orientation 3)
    (h : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsDijkgraafWittenInvariant₃ α hα o
      (twistedPartitionFunction (fun g : Fin 3 → Γ => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf
        oT) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have huniv : ∀ x : M, connectedComponent x = Set.univ := fun x =>
    PreconnectedSpace.connectedComponent_eq_univ x
  have hc : ∀ c : ConnectedComponents M, ConnectedComponents.mk x₀ = c := by
    intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ConnectedComponents.coe_eq_coe'.mpr (by rw [huniv]; exact Set.mem_univ _)
  choose P e he using fun γ : FundamentalGroup M x₀ →* Γ =>
    PrincipalBundleB.exists_holonomy_eq hM γ
  refine ⟨fun _ => x₀, fun _ => oT.singularChain, hc, fun _ => ?_,
    fun _ => oT.singularChainBoundary_singularChain, ?_, ?_⟩
  · rw [huniv]
    exact mem_singularChainsIn_univ _
  · rw [finsum_eq_single _ (ConnectedComponents.mk x₀) fun c hcne => absurd (hc c).symm hcne]
    exact h
  · rw [finprod_eq_single _ (ConnectedComponents.mk x₀) fun c hcne => absurd (hc c).symm hcne,
      twistedPartitionFunction_eq_finsum_action hM hα.isMulCocycleOf oT x₀ P e he]
    congr 1
    refine finsum_congr fun γ => ?_
    conv_rhs => rw [← he γ]
    rw [(P γ).holonomyAction₃_holonomy hα oT (e γ)]

open scoped Manifold in
/-- The twisted partition function of an oriented triangulation of a connected manifold without
boundary, modelled on a normed space, whose chain is a fundamental cycle, is the
Dijkgraaf–Witten invariant of the manifold. -/
theorem isDijkgraafWittenInvariant_twistedPartitionFunction_of_chartedSpace [Finite Γ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [ConnectedSpace M] {α : Γ → Γ → Γ → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (o : Manifold.Orientation 𝓘(ℝ, E) M)
    {T : TriangulationB M} (oT : T.Orientation 3)
    (h : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsDijkgraafWittenInvariant₃ α hα o
      (twistedPartitionFunction (fun g : Fin 3 → Γ => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf
        oT) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact isDijkgraafWittenInvariant_twistedPartitionFunction
    (ChartedSpace.semilocallySimplyConnected E M) hα o oT h

end FiniteGauge
