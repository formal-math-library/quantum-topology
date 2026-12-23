/-
The amplitude of a closed manifold is the twisted partition function.
-/
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.Action
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.ClosedAmplitude
import Canon.Lemmas.FiniteGauge.InvariantLink
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# The amplitude of a closed manifold and the twisted partition function

The amplitude of a closed oriented `3`-manifold with an oriented triangulation whose chain is a
fundamental cycle is the multiplication by the twisted partition function of the
triangulation, the sum of the actions of the principal bundles divided by their numbers of
automorphisms.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable [Finite Γ] {ω : Γ → Γ → Γ → Circle} {hω : groupCohomology.IsMulCocycle₃B ω}

omit [Finite Γ] in
/-- The twisted partition function is the sum, over the isomorphism classes of principal
bundles, of the action of the chosen representative divided by the number of its
automorphisms. -/
theorem twistedPartitionFunction_eq_finsum_out {n : ℕ} (ω : (Fin n → Γ) → Circle)
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {T : TriangulationB X}
    (o : T.Orientation n) :
    twistedPartitionFunction ω hω o =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
        (c.out.action ω hω o : ℂ) / (Nat.card (Aut c.out) : ℂ) := by
  unfold twistedPartitionFunction
  refine finsum_congr fun c => ?_
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-- **The amplitude of a closed manifold is the multiplication by the twisted partition
function** of an oriented triangulation whose chain is a fundamental cycle. -/
theorem amplitude_eq_twistedPartitionFunction_smul
    (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    {T : TriangulationB W.carrier} (o : T.Orientation 3) (ho : o.IsFundamental W.orientation) :
    amplitude ω hω W =
      twistedPartitionFunction (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o •
        LinearMap.id := by
  have hloc : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners
      (modelWithCornersEuclideanHalfSpace (2 + 1)) W.carrier
  have hX : SemilocallySimplyConnected W.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
      (modelWithCornersEuclideanHalfSpace (2 + 1)) W.carrier
  have hcyc : singularChainBoundary W.carrier 3 o.singularChain = 0 :=
    o.singularChainBoundary_singularChain
  have hbd : singularChainBoundary W.carrier 3 o.singularChain =
      singularChainPush 2 W.outEnd 0 - singularChainPush 2 W.inEnd 0 := by
    rw [map_zero, map_zero, sub_zero]
    exact hcyc
  refine LinearMap.ext fun f => Subtype.ext (funext fun τ' => funext fun y' => ?_)
  rw [singularChain_eq_zero_of_isEmpty y']
  have key := isAmplitude_amplitude (α := ω) (hα := hω) W f τ' o.singularChain 0 0
    (o.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt ho.1 ho.2)
    isFundamentalCycle_zero_empty isFundamentalCycle_zero_empty hbd
  have hrange : Set.range W.outEnd = (∅ : Set W.carrier) := Set.range_eq_empty _
  have hC : {ρ : PathTransport W.carrier Γ | ρ.comap W.outEnd = τ'} = Set.univ :=
    Set.eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _
  have hint : (fun ρ : PathTransport W.carrier Γ =>
      (chainPhase (ρ.cochain₃ ω) o.singularChain : ℂ) * f (ρ.comap W.inEnd) 0) =
      fun ρ => (chainPhase (ρ.cochain₃ ω) o.singularChain : ℂ) * f τ' 0 := by
    funext ρ
    rw [PathTransport.eq_of_isEmpty (ρ.comap W.inEnd) τ']
  have hsum := finsum_isoClass_eq_bundleIntegral hX
    (fun ρ : PathTransport W.carrier Γ => (chainPhase (ρ.cochain₃ ω) o.singularChain : ℂ))
    (fun ρ k => by rw [chainPhase_cochain₃_gauge_of_boundary_eq_zero hω ρ k hcyc])
    (fun P => (P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o : ℂ))
    (fun P S => by rw [P.action_eq_chainPhase hω o S])
  rw [hrange, hC, hint, bundleIntegral_mul_const, ← hsum,
    ← twistedPartitionFunction_eq_finsum_out _ hω.isMulCocycleOf o] at key
  exact key

end FiniteGauge
