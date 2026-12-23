/-
Dijkgraaf–Witten theory is a topological quantum field theory: proof.
-/
import Canon.FiniteGauge.Amplitude.Statements
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.BundleIntegralSlice
import Canon.Lemmas.FiniteGauge.FieldTheoryAxioms
import Canon.Lemmas.FiniteGauge.StateHolonomy

/-!
# Dijkgraaf–Witten theory is a topological quantum field theory: proof

The statement is for a `3`-cocycle given as a function of triples of group elements and for
the state spaces and amplitudes of dimension two.  The field theory is built for a cocycle
written as a function of three arguments (`FiniteGauge.dijkgraafWitten_isTQFT_three`, with the
functor `FiniteGauge.dwTQFT`), and every cocycle of triples is of the form
`fun g => α (g 0) (g 1) (g 2)`; the two forms of the state spaces, of their hermitian forms, of
the amplitudes and of the invariants of closed manifolds are compared in
`FiniteGauge.StateSpace.equivThree`, `FiniteGauge.StateSpace.isInner_iff_isInner_three`,
`FiniteGauge.isAmplitude_iff_isAmplitude_three` and
`FiniteGauge.isDijkgraafWittenInvariant_iff_three`.
-/

open CategoryTheory MonoidalCategory BordismB
open scoped ComplexConjugate TensorProduct InnerProductSpace Manifold ContDiff

namespace FiniteGauge

/-- On a connected surface with a base point the state space is a space of twisted class
functions, with the averaged inner product, and every amplitude is given by its matrix elements
between based bundles. -/
theorem exists_based_matrix {G : Type} [Group G] [Finite G] (α : (Fin 3 → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (x : S.carrier)
    (y : FundamentalCycle S) :
    ∃ (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
      (c : G → (FundamentalGroup S.carrier x →* G) → Circle),
      (∀ γ (p : Path x x),
        γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹) ∧
      (∀ φ : (FundamentalGroup S.carrier x →* G) → ℂ,
        (∀ g γ, φ ((MulAut.conj g).toMonoidHom.comp γ) = c g γ * φ γ) ↔
          ∃ f : StateSpace α hα S, ∀ γ, StateSpace.value (τ γ) y f = φ γ) ∧
      (∀ f g : StateSpace α hα S, ⟪f, g⟫_ℂ = (Nat.card G : ℂ)⁻¹ *
        ∑ᶠ γ, conj (StateSpace.value (τ γ) y f) * StateSpace.value (τ γ) y g) ∧
      ∀ {S' : ClosedOrientedManifold 2} (W : BordismB S S') (y' : FundamentalCycle S'),
        Nonempty (W.FundamentalChain y y') ∧
          ∀ (w : W.FundamentalChain y y')
            (u : (dwTQFT (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B).obj S) τ',
            StateSpace.value τ' y' ((StateSpace.equivThree hα S').symm
                (((dwTQFT (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B).map (Hom.mk W)).hom u)) =
              (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ, matrixElement α hα w (τ γ) τ' *
                StateSpace.value (τ γ) y ((StateSpace.equivThree hα S).symm u) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Finite (FundamentalGroup S.carrier x →* G) :=
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S.carrier) x
  choose τ hτ using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  obtain ⟨c, hc⟩ := StateSpace₃.exists_twist (α := fun a b c => α ![a, b, c])
    (hα := hα.isMulCocycle₃B) x y.isFundamentalCycle τ hτ
  refine ⟨τ, c, fun γ p => ?_, fun φ => (hc φ).trans ⟨?_, ?_⟩, fun f g => ?_, fun W y' => ?_⟩
  · rw [← PathTransport.holonomyHom_mk, hτ]
  · rintro ⟨f, hf⟩
    exact ⟨(StateSpace.equivThree hα S).symm f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨StateSpace.equivThree hα S f, hf⟩
  · obtain ⟨k, hk⟩ := StateSpace₃.exists_core_isInner (α := fun a b c => α ![a, b, c])
      (hα := hα.isMulCocycle₃B) S
    exact (hk (stateCycle S) (isFundamentalCycle_stateCycle S) (StateSpace.equivThree hα S f)
      (StateSpace.equivThree hα S g)).symm.trans (hk.apply_eq_finsum_holonomy x
        y.isFundamentalCycle τ hτ _ _)
  · obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq y.isFundamentalCycle
      y'.isFundamentalCycle
    refine ⟨⟨{ chain := w, boundary_eq := hb, isFundamentalCycle := hw }⟩, fun w u τ' => ?_⟩
    have h := isAmplitude_amplitude (α := fun a b c => α ![a, b, c]) (hα := hα.isMulCocycle₃B) W
    let Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα _ :=
      (StateSpace.equivThree hα _).symm.toLinearMap ∘ₗ
        amplitude (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B W ∘ₗ
          (StateSpace.equivThree hα S).toLinearMap
    have hΦ : IsAmplitude α hα W Φ := (isAmplitude_iff_isAmplitude_three W Φ).2 h
    let f : StateSpace α hα S := (StateSpace.equivThree hα S).symm u
    have h1 := hΦ f τ' w.chain y.chain y'.chain w.isFundamentalCycle y.isFundamentalCycle
      y'.isFundamentalCycle w.boundary_eq
    have h2 := bundleIntegral_amplitude_eq_finsum_matrix W x τ hτ f τ' w.chain y.chain y'.chain
      y.isFundamentalCycle y'.isFundamentalCycle w.boundary_eq
    exact h1.trans h2

/-- Dijkgraaf–Witten theory is a topological quantum field theory: the state spaces are
finite-dimensional Hilbert spaces, that of the empty surface is a line and that of the surface
with the opposite orientation is the conjugate; the amplitudes form a symmetric monoidal
functor on the bordism category whose tensor comparison is isometric, the amplitude of the
reversed bordism is the adjoint, diffeomorphisms act by isometries, on a connected surface the
states are twisted class functions of the holonomy at a base point and the amplitudes are given
by matrix elements, and a closed manifold acts by its Dijkgraaf–Witten invariant; proved.

Route: Dijkgraaf and Witten state the claim after their (6.19) without proof; the proof in the
literature is that of Freed and Quinn's Theorem 2.13 (the theory twisted by a cocycle; Theorem
4.12 for the general form), from the properties of the classical action in their Theorem 1.7, and
the route here is theirs with the action written on singular fundamental cycles. The path integral
(2.12) is a state of the boundary: `FiniteGauge.exists_isAmplitude` and
`FiniteGauge.IsAmplitude₃.unique`, where their appeal to (2.2) and (1.10) is
`FiniteGauge.bundleIntegral_comap_eq_gauge` with `FiniteGauge.amplitude_integrand_gauge_out`, and
the independence of the cycles is `FiniteGauge.bundleIntegral_amplitude_congr` (fundamental cycles
exist with a prescribed boundary and are unique up to boundaries:
`BordismB.exists_isFundamentalCycle_boundary_eq`, `BordismB.exists_boundary_eq_sub`). (a)
Functoriality, from (1.9) and (1.10): the cochain of a path transport is natural
(`FiniteGauge.chainPhase_singularChainPush`) and diffeomorphisms carry fundamental cycles to
fundamental cycles (`BordismB.isFundamentalCycle_push_of_equiv`), which give
`FiniteGauge.IsAmplitude₃.of_equiv` (with `FiniteGauge.bundleIntegral_comap_homeomorph`),
`FiniteGauge.StateSpace₃.exists_map` and `FiniteGauge.isAmplitude_ofDiffeo`. (b) Orientation, from
Theorem 1.7 (b): the opposite orientation has the negative cycles
(`BordismB.isFundamentalCycle_reverse_neg`, `FiniteGauge.chainPhase_neg_right`), which gives
`FiniteGauge.StateSpace₃.exists_conj_isInner` and, with the integral over all bundles on the
bordism `FiniteGauge.bundleIntegral_univ_eq_bundleIntegral_bundleIntegral`, the adjoint law
`FiniteGauge.IsAmplitude₃.adjoint`. (c) Multiplicativity, from Theorem 1.7 (c) and the product
decomposition of the bundles on a disjoint union: `Manifold.IsFundamentalCycle.exists_sum`,
`PathTransport.eq_sum_comap` and `FiniteGauge.bundleIntegral_sum` give
`FiniteGauge.StateSpace₃.exists_tensorEquiv`, its isometry
`FiniteGauge.StateSpace₃.IsInner.tensorEquiv_tmul`, `FiniteGauge.StateSpace₃.exists_unitEquiv` and
`FiniteGauge.IsAmplitude₃.sum`. (d) Gluing, from (1.15), the gluing map (2.3) and the relation
(2.5) of the measures: `BordismB.IsGluing.isFundamentalCycle`,
`BordismB.IsGluing.existsUnique_pathTransport` and
`BordismB.IsGluing.bundleIntegral_eq_bundleIntegral_bundleIntegral` give
`FiniteGauge.IsAmplitude₃.comp`; the cylinder is `FiniteGauge.isAmplitude_cylinder`.
Finite-dimensional Hilbert spaces: `FiniteGauge.StateSpace₃.finiteDimensional` and
`FiniteGauge.StateSpace₃.exists_core_isInner`, from the finiteness of the classes of bundles and
of their automorphisms (`FiniteGauge.finite_quotient_gaugeSetoid`,
`FiniteGauge.finite_gauge_stabilizer`). Closed manifolds, as in their count (5.14) for the
untwisted theory, with the action inserted: `FiniteGauge.exists_isDijkgraafWittenInvariant` and
`FiniteGauge.IsAmplitude₃.eq_smul_id`, from the count of the bundles by their holonomies
`FiniteGauge.bundleIntegral_chainPhase_finsum_eq_finprod`. The functor is `FiniteGauge.dwTQFT`,
with the coherence laws `FiniteGauge.StateSpace₃.map_sumAssoc_tensorEquiv`,
`FiniteGauge.StateSpace₃.map_sumComm_tensorEquiv`,
`FiniteGauge.StateSpace₃.map_emptySum_tensorEquiv` and
`FiniteGauge.StateSpace₃.map_sumEmpty_tensorEquiv`. The form with a base point
(`FiniteGauge.exists_based_matrix`): the phases and the class functions are
`FiniteGauge.StateSpace₃.exists_twist`, their inner product is
`FiniteGauge.StateSpace₃.IsInner.apply_eq_finsum_holonomy`, and the matrix elements are (2.3) and
(2.5) applied to the incoming end, `FiniteGauge.bundleIntegral_amplitude_eq_finsum_matrix`, from
the count of bundles framed at points `FiniteGauge.bundleIntegral_eq_finsum_pointed`.
Diffeomorphisms act by `FiniteGauge.amplitude_ofDiffeo`. Departures: the statement takes the
cocycle as a function of triples and the state spaces, amplitudes and invariants of every
dimension at dimension two, while the lemmas named here are proved for a cocycle written as a
function of three arguments and for `FiniteGauge.StateSpace₃`, `FiniteGauge.IsAmplitude₃`,
`FiniteGauge.IsDijkgraafWittenInvariant₃`, whose statement is
`FiniteGauge.dijkgraafWitten_isTQFT_three`; every cocycle of triples is `fun g => α (g 0) (g 1) (g
2)` (`groupCohomology.isMulCocycleOf_one_three_iff`), and the two forms are the same by
`FiniteGauge.StateSpace.equivThree`, `FiniteGauge.StateSpace.isInner_iff_isInner_three`,
`FiniteGauge.isAmplitude_iff_isAmplitude_three` and
`FiniteGauge.isDijkgraafWittenInvariant_iff_three`; the sources integrate over the bundles up to
isomorphism with the mass `1 / #Aut`, here bundles are path transports and the integral is
`FiniteGauge.bundleIntegral`, a sum over the classes under gauge transformations, the same number;
the sources use relative fundamental classes and integration of cochains with values in `ℝ/ℤ` on
the quotient, here the action is the value of the cochain on a singular fundamental cycle of the
manifold with boundary (`Manifold.IsFundamentalCycle`); the gluing law is proved for a gluing of
two bordisms along a common end, as the composition of the bordism category needs it, not as a
trace over a cut; the trace form follows from it and the adjoint law. -/
theorem dijkgraafWitten_isTQFT_proved {G : Type} [Group G] [Finite G] (α : (Fin 3 → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    (∀ S : ClosedOrientedManifold 2, Nonempty (FundamentalCycle S) ∧
        FiniteDimensional ℂ (StateSpace α hα S) ∧
        StateSpace.IsInner fun f g : StateSpace α hα S => ⟪f, g⟫_ℂ) ∧
      Module.finrank ℂ (StateSpace α hα (𝟙_ (ClosedOrientedManifold 2))) = 1 ∧
      (∀ S : ClosedOrientedManifold 2,
        ∃ J : StateSpace α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace α hα S.reverse,
          (∀ (f : StateSpace α hα S) (τ : PathTransport S.carrier G) (y : FundamentalCycle S)
              (y' : FundamentalCycle S.reverse), y'.chain = -y.chain →
            StateSpace.value (S := S.reverse) τ y' (J f) = conj (StateSpace.value τ y f)) ∧
          ∀ f g : StateSpace α hα S, ⟪J f, J g⟫_ℂ = conj ⟪f, g⟫_ℂ) ∧
      ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
        (e : ∀ S : ClosedOrientedManifold 2, Z.obj S ≃ₗ[ℂ] StateSpace α hα S),
        (∀ {S S' : ClosedOrientedManifold 2} (W : BordismB S S'),
          IsAmplitude α hα W
              ((e S').toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom ∘ₗ (e S).symm.toLinearMap) ∧
            ∀ (u : Z.obj S) (v : Z.obj S'), ⟪e S' ((Z.map (Hom.mk W)).hom u), e S' v⟫_ℂ =
              ⟪e S u, e S ((Z.map (Hom.mk W.reverse)).hom v)⟫_ℂ) ∧
        (∀ (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (x : S.carrier)
            (y : FundamentalCycle S),
          ∃ (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
            (c : G → (FundamentalGroup S.carrier x →* G) → Circle),
            (∀ γ (p : Path x x),
              γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
                ((τ γ).toFun p)⁻¹) ∧
            (∀ φ : (FundamentalGroup S.carrier x →* G) → ℂ,
              (∀ g γ, φ ((MulAut.conj g).toMonoidHom.comp γ) = c g γ * φ γ) ↔
                ∃ f : StateSpace α hα S, ∀ γ, StateSpace.value (τ γ) y f = φ γ) ∧
            (∀ f g : StateSpace α hα S, ⟪f, g⟫_ℂ = (Nat.card G : ℂ)⁻¹ *
              ∑ᶠ γ, conj (StateSpace.value (τ γ) y f) * StateSpace.value (τ γ) y g) ∧
            ∀ {S' : ClosedOrientedManifold 2} (W : BordismB S S') (y' : FundamentalCycle S'),
              Nonempty (W.FundamentalChain y y') ∧
                ∀ (w : W.FundamentalChain y y') u τ',
                  StateSpace.value τ' y' (e S' ((Z.map (Hom.mk W)).hom u)) =
                    (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ, matrixElement α hα w (τ γ) τ' *
                      StateSpace.value (τ γ) y (e S u)) ∧
        (∀ {S S' : ClosedOrientedManifold 2} (h : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
            (hh : S.orientation.Preserves S'.orientation h) (u v : Z.obj S),
          ⟪e S' (Z.inducedMap h hh u), e S' (Z.inducedMap h hh v)⟫_ℂ = ⟪e S u, e S v⟫_ℂ) ∧
        (∀ (S₁ S₂ : ClosedOrientedManifold 2) (u₁ v₁ : Z.obj S₁) (u₂ v₂ : Z.obj S₂),
          ⟪e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (u₁ ⊗ₜ[ℂ] u₂)),
              e (S₁ ⊗ S₂) ((Functor.LaxMonoidal.μ Z.toFunctor S₁ S₂).hom (v₁ ⊗ₜ[ℂ] v₂))⟫_ℂ =
            ⟪e S₁ u₁, e S₁ v₁⟫_ℂ * ⟪e S₂ u₂, e S₂ v₂⟫_ℂ) ∧
        ∀ M : BordismB (𝟙_ (ClosedOrientedManifold 2)) (𝟙_ (ClosedOrientedManifold 2)),
          (∃ z : ℂ, IsDijkgraafWittenInvariant α hα M.orientation z) ∧
            ∀ z : ℂ, IsDijkgraafWittenInvariant α hα M.orientation z →
              ∀ u : Z.obj (𝟙_ (ClosedOrientedManifold 2)), (Z.map (Hom.mk M)).hom u = z • u := by
  have hα₃ := hα.isMulCocycle₃B
  obtain ⟨-, h2, -⟩ := dijkgraafWitten_isTQFT_three (fun a b c => α ![a, b, c]) hα₃
  have hinner : ∀ S : ClosedOrientedManifold 2,
      StateSpace.IsInner fun f g : StateSpace α hα S => ⟪f, g⟫_ℂ := by
    intro S y hy f f'
    obtain ⟨c, hc⟩ := StateSpace₃.exists_core_isInner (α := fun a b c => α ![a, b, c]) (hα := hα₃) S
    exact ((hc (stateCycle S) (isFundamentalCycle_stateCycle S) (StateSpace.equivThree hα S f)
      (StateSpace.equivThree hα S f')).symm.trans
        (hc y hy (StateSpace.equivThree hα S f) (StateSpace.equivThree hα S f')))
  have hinner₃ := fun S => (StateSpace.isInner_iff_isInner_three _).1 (hinner S)
  refine ⟨fun S => ⟨⟨⟨stateCycle S, isFundamentalCycle_stateCycle S⟩⟩, ?_, hinner S⟩,
    (StateSpace.equivThree hα _).finrank_eq.trans h2, fun S => ?_,
    dwTQFT (fun a b c => α ![a, b, c]) hα₃, fun S => (StateSpace.equivThree hα S).symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · have := StateSpace₃.finiteDimensional (α := fun a b c => α ![a, b, c]) (hα := hα₃) S
    exact LinearEquiv.finiteDimensional (StateSpace.equivThree hα S).symm
  · let J : StateSpace α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace α hα S.reverse :=
      (StateSpace.equivThree hα S).trans ((StateSpace₃.conjReverse _ hα₃ S).trans
        (StateSpace.equivThree hα S.reverse).symm)
    refine ⟨J, fun f τ y y' hy => ?_, fun f g => ?_⟩
    · change conj (f τ (-y'.chain)) = conj (f τ y.chain)
      exact congrArg (fun z => conj (f τ z)) (neg_eq_iff_eq_neg.2 hy)
    · obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
      have hy' : Manifold.IsFundamentalCycle S.reverse.orientation (-y) :=
        (isFundamentalCycle_iff_reverse_neg S y).1 hy
      refine (hinner S.reverse (-y) hy' (J f) (J g)).trans
        (Eq.trans ?_ (congrArg (starRingEnd ℂ) (hinner S y hy f g)).symm)
      rw [conj_bundleIntegral]
      refine congrArg (bundleIntegral ∅ Set.univ) (funext fun τ => ?_)
      have e : ∀ k : StateSpace α hα S, J k τ (-y) = conj (k τ y) := fun k =>
        congrArg (fun z => conj (k τ z)) (neg_neg y)
      exact ((congrArg₂ (fun a b => conj a * b) (e f) (e g)).trans (map_mul _ _ _).symm)
  · intro S S' W
    refine ⟨(isAmplitude_iff_isAmplitude_three W _).2 ?_, fun u v => ?_⟩
    · exact isAmplitude_amplitude W
    · exact (isAmplitude_amplitude W).adjoint (isAmplitude_amplitude W.reverse)
        (hinner₃ S) (hinner₃ S') u v
  · intro S _ x y
    exact exists_based_matrix α hα S x y
  · intro S S' h hh u v
    have e : TQFT.inducedMap (dwTQFT (fun a b c => α ![a, b, c]) hα₃) h hh =
        amplitude (fun a b c => α ![a, b, c]) hα₃ (BordismB.ofDiffeo h hh) := rfl
    rw [e, amplitude_ofDiffeo]
    obtain ⟨m, hm, hiso⟩ := StateSpace₃.exists_linearEquiv_of_diffeomorph_isInner
      (α := fun a b c => α ![a, b, c]) (hα := hα₃) h hh
    have em : StateSpace₃.map (fun a b c => α ![a, b, c]) hα₃ h hh = m :=
      LinearEquiv.ext fun φ => StateSpace₃.ext fun τ' y' =>
        (StateSpace₃.map_apply h hh φ τ' y').trans (hm φ τ' y').symm
    rw [em]
    exact hiso _ _ (hinner₃ S) (hinner₃ S') u v
  · intro S₁ S₂ u₁ v₁ u₂ v₂
    exact (hinner₃ S₁).tensorEquiv_tmul (hinner₃ S₂) (hinner₃ (S₁ ⊗ S₂)) u₁ v₁ u₂ v₂
  · intro M
    obtain ⟨z, hz⟩ := exists_isDijkgraafWittenInvariant (α := fun a b c => α ![a, b, c])
      (hα := hα₃) M
    refine ⟨⟨z, (isDijkgraafWittenInvariant_iff_three _ z).2 hz⟩, fun z hz u => ?_⟩
    exact LinearMap.congr_fun ((isAmplitude_amplitude (α := fun a b c => α ![a, b, c]) (hα := hα₃)
      M).eq_smul_id ((isDijkgraafWittenInvariant_iff_three _ z).1 hz)) u

end FiniteGauge
