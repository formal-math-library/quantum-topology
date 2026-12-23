/-
A taut piece without stages embeds in the three-sphere.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Balls
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Components
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.HandleEdges
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.HandleStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction

/-!
# Pieces without stages

Cut along meridian discs until no loop of the edge is essential there and bounds a disc, each
component of a taut piece with no stage has a sphere in its edge, so is a ball.  So it embeds in
the three-sphere, and backwards along the cuts so does the piece, with connected edge.

## Main results

* `FarFloer.Sutured.TautFlow.embedsInSphereThree_of_noChain`
-/

noncomputable section

open Set Metric Function Topology
open Canon Canon.Chartwise Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Connected edges are kept by a diffeomorphism carrying one side onto another. -/
theorem HasConnectedEdges.of_diffeomorph {h k : N → ℝ} (H : HasConnectedEdges k)
    (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (h0 : ∀ x, 0 ≤ h (Ψ x) ↔ 0 ≤ k x) (he : ∀ x, h (Ψ x) = 0 ↔ k x = 0) :
    HasConnectedEdges h := fun x hx => by
  have hX : Ψ '' {y | 0 ≤ k y} = {y | 0 ≤ h y} := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (h0 z).2 hz, fun hy => ⟨Ψ.symm y,
      (h0 _).1 (by rw [Ψ.apply_symm_apply]; exact hy), Ψ.apply_symm_apply y⟩⟩
  obtain ⟨z, rfl⟩ : ∃ z, Ψ z = x := ⟨Ψ.symm x, Ψ.apply_symm_apply x⟩
  have hz : 0 ≤ k z := (h0 z).1 hx
  have himg : Ψ '' connectedComponentIn {y | 0 ≤ k y} z =
      connectedComponentIn {y | 0 ≤ h y} (Ψ z) := by
    rw [← hX]
    exact Ψ.toHomeomorph.image_connectedComponentIn (show z ∈ {y | 0 ≤ k y} from hz)
  have : connectedComponentIn {y | 0 ≤ h y} (Ψ z) ∩ {y | h y = 0} =
      Ψ '' (connectedComponentIn {y | 0 ≤ k y} z ∩ {y | k y = 0}) := by
    rw [image_inter (f := ⇑Ψ) Ψ.injective, ← himg]
    ext y
    refine and_congr_right fun _ => ⟨fun hy => ⟨Ψ.symm y,
      (he _).1 (by rw [Ψ.apply_symm_apply]; exact hy), Ψ.apply_symm_apply y⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact (he v).2 hv
  rw [this]
  exact (H z hz).image _ Ψ.continuous.continuousOn

/-- A piece in which spheres bound balls, into which discs retreat and which has no stage embeds in
the three-sphere and has connected edge. -/
theorem embedsInSphereThree_of_noChain (o : ManifoldOrientation (𝓡 3) N) {P : Piece N}
    (hP : P.IsTaut) (hne : P.side ≠ univ) (hr : DiscsRetreat univ P.side)
    (hno : ∀ n, ¬ P.HasChain n) : EmbedsInSphereThree o P.side ∧ IsConnected P.edge := by
  let Q : (N → ℝ) → Prop := fun h => {x | 0 ≤ h x} ⊆ P.side → DiscsRetreat univ {x | 0 ≤ h x} →
    {x | 0 ≤ h x} ≠ univ → EmbedsInSphereThree o {x | 0 ≤ h x} ∧ HasConnectedEdges h
  have hQ : Q P.height := by
    refine IsCompactSide.induction_disc (Q := Q)
      (R := fun h ε => IsShrinkHeight h ε ∧ ∃ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        ∀ x, (0 < h (Ψ x) ↔ 0 < h x - ε) ∧ (h (Ψ x) = 0 ↔ h x - ε = 0))
      (fun h hh => ?_) ?_ ?_ P.isCompactSide hP.spheresBoundBalls
    · obtain ⟨δ₁, hδ₁, h₁⟩ := hh.exists_shrink
      obtain ⟨δ₂, hδ₂, h₂⟩ := hh.exists_diffeomorph_sub
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hle =>
        ⟨h₁ ε hε (hle.trans (min_le_left _ _)), h₂ ε hε (hle.trans (min_le_right _ _))⟩⟩
    · intro h hh hb hi hsub hret hproper
      have := hh.locallyPathConnectedSpace
      have key : ∀ x, 0 ≤ h x →
          EmbedsInSphereThree o (connectedComponentIn {y | 0 ≤ h y} x) ∧
            IsPreconnected (connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0}) := by
        intro x hx
        obtain ⟨k, hk, hk0, hkp, hke⟩ := hh.exists_component hx
        have hP' : ∃ y, connectedComponentIn {y | 0 ≤ h y} x =
            connectedComponentIn {y | 0 ≤ h y} y := ⟨x, rfl⟩
        have hkh : {y | 0 ≤ k y} ⊆ {y | 0 ≤ h y} :=
          hk0.le.trans (connectedComponentIn_subset _ _)
        have hkb : SpheresBoundBalls {y | 0 < k y} := hkp ▸ hb.component hP'
        have hkc : IsConnected {y | 0 ≤ k y} := hk0 ▸
          (⟨⟨x, mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hx)⟩,
            isPreconnected_connectedComponentIn⟩ : IsConnected _)
        by_cases hsph : ∃ x₀, k x₀ = 0 ∧ Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        · obtain ⟨x₀, hx₀, hs⟩ := hsph
          obtain ⟨hemb, hcon⟩ := embedsInSphereThree_of_sphere o hk hkb hkc hx₀ hs
          refine ⟨hk0 ▸ hemb, ?_⟩
          obtain ⟨y, hy⟩ := hkc.nonempty
          have hy' := hcon y hy
          rw [Subset.antisymm (connectedComponentIn_subset _ _)
            (hkc.isPreconnected.subset_connectedComponentIn hy subset_rfl),
            inter_eq_right.2 (show {z | k z = 0} ⊆ {z | 0 ≤ k z} from fun z hz => hz.ge),
            hke] at hy'
          exact hy'
        · -- otherwise the component is a stage
          refine absurd ⟨fun _ => k, fun _ _ => 1, ?_, hkh.trans hsub⟩ (hno 0)
          exact
            { isCompactSide := fun j _ => hk
              isConnected := fun j _ => hkc
              zero_subset := subset_univ _
              nested := fun j hj => absurd hj (Nat.not_lt_zero j)
              exists_disc_in_edge := fun j _ f hf hfO hfz =>
                DiscsRetreat.trans (hk0.symm ▸ hret.component hP')
                  (hi.component hP' hk0 hke).discsRetreat (fun y hy => Eq.ge hy) f hf hfO hfz
              not_sphere := fun j _ z hz => ⟨fun q => hsph ⟨z, hz, ⟨q⟩⟩⟩
              continuousOn := fun j hj => absurd hj (Nat.not_lt_zero j)
              exists_lift_rim := fun j hj => absurd hj (Nat.not_lt_zero j)
              exists_lift_succ := fun j hj => absurd hj (Nat.not_lt_zero j)
              not_exists_lift_edge := fun j hj => absurd hj (Nat.not_lt_zero j) }
      exact ⟨embedsInSphereThree_of_components hh hproper fun x hx => (key x hx).1,
        fun x hx => (key x hx).2⟩
    · intro h ε e τ h₁ hh hb hε hs hhε hbε he _ hc hb₁ ih hsub hret hproper
      obtain ⟨hs, Ψ, hΨ⟩ := hs
      have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
      obtain ⟨hsub₁, hret₁⟩ := hc.discsRetreat he hh hh₁ hε hs
      have hsub₁' : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} := hsub₁.trans fun x (hx : 0 < h x) => hx.le
      obtain ⟨hemb, hcon⟩ := ih (hsub₁'.trans hsub) (hret.trans hret₁ hsub₁')
        fun hu => hproper (univ_subset_iff.1 (hu ▸ hsub₁'))
      have h0 : ∀ x, 0 ≤ h (Ψ x) ↔ 0 ≤ h x - ε := fun x => by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hΨ x).1, eq_comm, (hΨ x).2, eq_comm]
      refine ⟨(hemb.of_cut hcon hc he hhε).comap Ψ.symm fun x hx => ?_,
        (hcon.of_cut hc he hhε).of_diffeomorph Ψ h0 fun x => (hΨ x).2⟩
      exact (h0 _).1 (by rw [Ψ.apply_symm_apply]; exact hx)
  obtain ⟨hemb, hcon⟩ := hQ subset_rfl hr hne
  refine ⟨hemb, P.isCompactSide.nonempty_edge P.isConnected.nonempty hne, ?_⟩
  obtain ⟨x, hx⟩ := P.isConnected.nonempty
  have := hcon x hx
  rwa [Subset.antisymm (connectedComponentIn_subset _ _)
    (P.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl),
    inter_eq_right.2 (show {z | P.height z = 0} ⊆ {z | 0 ≤ P.height z} from fun z hz => hz.ge)]
    at this

end FarFloer.Sutured.TautFlow

end
