/-
Maps into a classifying space of a finite group and untwisted Dijkgraaf–Witten theory: proof.
-/
import Canon.FiniteGauge.ClassifyingSpace.Statements
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.HomotopyFinite.ClassifyingSpaceBundles
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension

/-!
# Maps into a classifying space of a finite group: proof

With target a classifying space of a finite group `G`, the homotopy cardinalities and state spaces
of Quinn's theory are those of untwisted Dijkgraaf–Witten theory with gauge group `G`
(`Topology.classifyingSpace_isUntwistedDijkgraafWitten_proved`).
-/

open CategoryTheory Topology FiniteGauge

namespace Topology

universe u v w

/-- The components, weights and cardinality of the space of maps into a classifying space of a
finite group are those of principal bundles and of homomorphisms up to conjugation.

Route: the source integrates over the classes of bundles (2.6) and takes the functions on them as
states (2.7): by its formula (1.1) they are the homomorphisms up to conjugation, the mass of one is
the reciprocal of its centraliser (5.13), and the partition function is the sum over the classes
(5.14). Here the same count is made for the space of maps into the classifying space, whose
components are the bundles, with its homotopy cardinality for (2.6) and the functions on its
components for (2.7). A path-connected space without higher homotopy carries a path transport that
identifies its fundamental groupoid with `G` (`HomotopyFinite.exists_transport_of_mulEquiv`), and
pulling it back gives the bijection of the components of `C(M, X)` with the gauge classes of path
transports on `M` (`HomotopyFinite.exists_zerothHomotopy_equiv_gaugeClass`), which are the
isomorphism classes of bundles, naturally in `M`
(`HomotopyFinite.exists_zerothHomotopy_equiv_isoClass`, `HomotopyFinite.pullback_class_eq`), and for
connected `M` the homomorphisms up to conjugation, which is (1.1)
(`HomotopyFinite.exists_zerothHomotopy_equiv_conjClass`); the fundamental group of a component is
the stabiliser of its path transport, the higher groups vanish
(`HomotopyFinite.subsingleton_homotopyGroup_continuousMap`), so the weight is the reciprocal of the
centraliser, as in (5.13) (`HomotopyFinite.homotopyWeight_eq_one_div`), and the cardinality is the
orbit–stabiliser count of (5.14) (`HomotopyFinite.homotopyCardinality_continuousMap`). Departures:
maps and homotopies are built cell by cell on a complex of cubes of which the compact manifold is a
retract (`HomotopyFinite.exists_retract_gridComplex_euclidean`) in place of a cell structure on the
manifold, so the cell structure of `X` and the positivity of the dimension are not used; the
finiteness of the set of homomorphisms is the finite generation of the fundamental group
(`ChartedSpace.finite_monoidHom_fundamentalGroup`). -/
theorem classifyingSpace_isUntwistedDijkgraafWitten_proved (G : Type w) [Group G] [Finite G]
    (X : Type v) [TopologicalSpace X] [CWSpace X] (hX : IsEilenbergMacLaneOneB G X) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (m : M),
      Finite (ZerothHomotopy C(M, X)) ∧
        (∀ f : C(M, X), Finite (FundamentalGroup C(M, X) f) ∧
          ∀ i ≥ 2, Subsingleton (π_ i C(M, X) f)) ∧
        Finite (FundamentalGroup M m →* G) ∧
        homotopyCardinality C(M, X) =
          (Nat.card (FundamentalGroup M m →* G) : ℚ) / Nat.card G) ∧
    (∃ Φ : ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ZerothHomotopy C(S, X) ≃ Quotient (isIsomorphicSetoid (PrincipalBundleB G S)),
      (∀ (d e : ℕ) (S T : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [TopologicalSpace T] [T2Space T]
          [CompactSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin e)) T] (g : C(S, T))
          (f : C(T, X)) (P : PrincipalBundleB G T),
        Φ e T (ZerothHomotopy.mk f) = Quotient.mk _ P →
          Φ d S (ZerothHomotopy.mk (f.comp g)) = Quotient.mk _ (P.pullback g)) ∧
      ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ∃ L : (ZerothHomotopy C(S, X) → ℂ) ≃ₗ[ℂ]
            (Quotient (isIsomorphicSetoid (PrincipalBundleB G S)) → ℂ),
          ∀ F c, L F (Φ d S c) = F c) ∧
    ∀ (b : X) (θ : FundamentalGroup X b ≃* G) (d : ℕ) (S : Type u) [TopologicalSpace S]
        [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
        [ConnectedSpace S] (s : S),
      ∃ Ψ : ZerothHomotopy C(S, X) ≃ Quot fun γ γ' : FundamentalGroup S s →* G =>
          ∃ h : G, γ' = (MulAut.conj h).toMonoidHom.comp γ,
        ∀ (f : C(S, X)) (p : Path (f s) b) (γ : FundamentalGroup S s →* G),
          γ = θ.toMonoidHom.comp
              ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
                (FundamentalGroup.map f s)) →
            Ψ (ZerothHomotopy.mk f) = Quot.mk _ γ ∧
              homotopyWeight C(S, X) f = 1 / Nat.card (Subgroup.centralizer (Set.range γ)) := by
  obtain ⟨hXc, hXπ⟩ := hX
  have hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x) :=
    fun x k hk => (hXπ x).2 k hk
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨θ₀⟩ := (hXπ x₀).1
  obtain ⟨U, -, hsurj, hinj⟩ := HomotopyFinite.exists_transport_of_mulEquiv x₀ θ₀
  refine ⟨fun n _ M _ _ _ _ _ m => ?_, ?_, fun b θ d S _ _ _ _ _ s => ?_⟩
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hM := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) M
    obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean M n
    have hfin := HomotopyFinite.isFiniteGroupoid_continuousMap hsurj hinj hπ hK e r hre hM
    refine ⟨hfin.finite_zerothHomotopy, fun f => ⟨?_, fun i hi =>
        hfin.subsingleton_homotopyGroup i f hi⟩,
      ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin n)) M m G,
      HomotopyFinite.homotopyCardinality_continuousMap hsurj hinj hπ hK e r hre m⟩
    have := hfin.finite_homotopyGroup 1 f Nat.one_pos
    exact Finite.of_equiv _ HomotopyGroup.pi1EquivFundamentalGroup
  · have key : ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ∃ Φ : ZerothHomotopy C(S, X) ≃ Quotient (isIsomorphicSetoid (PrincipalBundleB G S)),
          ∀ (f : C(S, X)) (P : PrincipalBundleB G S) (σ : ∀ x, P.proj ⁻¹' {x}),
            Φ (ZerothHomotopy.mk f) = Quotient.mk _ P ↔
              (HomotopyFinite.gaugeRel S G).r (HomotopyFinite.pullTransport U f)
                (P.toPathTransport σ) := by
      intro d S _ _ _ _
      have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) S
      obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean S d
      exact HomotopyFinite.exists_zerothHomotopy_equiv_isoClass hsurj hinj hπ hK e r hre
        (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin d)) S)
    choose Φ hΦ using key
    refine ⟨Φ, fun d e S T _ _ _ _ _ _ _ _ g f P h => ?_, fun d S _ _ _ _ =>
      ⟨LinearEquiv.funCongrLeft ℂ ℂ (Φ d S).symm,
        fun F c => congrArg F ((Φ d S).symm_apply_apply c)⟩⟩
    let σ : ∀ x, P.proj ⁻¹' {x} := fun x =>
      ⟨(P.isQuotientCoveringMap.surjective x).choose,
        (P.isQuotientCoveringMap.surjective x).choose_spec⟩
    exact (hΦ d S (f.comp g) (P.pullback g) (P.pullbackPoints g σ)).2
      (HomotopyFinite.pullback_class_eq f g P σ ((hΦ e T f P σ).1 h))
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean S d
    obtain ⟨V, hV, hsurj', hinj'⟩ := HomotopyFinite.exists_transport_of_mulEquiv b θ
    obtain ⟨Φ, hΦ⟩ := HomotopyFinite.exists_zerothHomotopy_equiv_conjClass hsurj' hinj' hπ hK e r
      hre θ hV s
    let _ := MonoidHom.conjMulAction (FundamentalGroup S s) G
    let E : MulAction.orbitRel.Quotient G (FundamentalGroup S s →* G) ≃
        Quot fun γ γ' : FundamentalGroup S s →* G =>
          ∃ h : G, γ' = (MulAut.conj h).toMonoidHom.comp γ :=
      Quot.congrRight fun γ γ' =>
        ⟨fun h => (MulAction.mem_orbit_symm.1 h).imp fun g hg => hg.symm,
          fun ⟨g, h⟩ => MulAction.mem_orbit_symm.1 ⟨g, h.symm⟩⟩
    refine ⟨Φ.trans E, fun f p γ hγ => ?_⟩
    have hp : (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm).symm.toMonoidHom =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom := by
      refine MonoidHom.ext fun c => ?_
      induction c using Quotient.inductionOn with
      | _ ℓ =>
        change Path.Homotopic.Quotient.mk (p.symm.trans (ℓ.trans p.symm.symm)) = _
        rw [Path.symm_symm]
        rfl
    subst hγ
    rw [← hp]
    refine ⟨?_, HomotopyFinite.homotopyWeight_eq_one_div hsurj' hinj' hπ hK e r hre θ hV s f
      p.symm⟩
    exact congrArg E (hΦ f p.symm)

end Topology
