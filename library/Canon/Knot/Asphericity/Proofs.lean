/-
Asphericity of knot complements: proof.
-/
import Canon.Bridge.Proofs.SmoothKnot
import Canon.Knot.Asphericity.Statements
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical.Proofs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# Knot complements are aspherical: proof

The complement is of type `K(G, 1)` and covered by `ℝ³` by the theorem of the companion library;
any other universal covering has a total space homeomorphic to `ℝ³` by the lifting criterion.
-/

open scoped Manifold
open Metric

/-- Over a path-connected, locally path-connected base, the total spaces of a universal covering
and of a surjective covering with simply connected total space are homeomorphic. -/
theorem IsUniversalCovering.nonempty_homeomorph {E F X : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace X] [LocallyPathConnectedSpace X] {p : E → X} {e₀ : E}
    {x₀ : X} (hp : IsUniversalCovering p e₀ x₀) {q : F → X} (hq : IsCoveringMap q)
    (hs : Function.Surjective q) [SimplyConnectedSpace F] : Nonempty (E ≃ₜ F) := by
  obtain ⟨hc, hsc, hpe⟩ := hp
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph hc.isLocalHomeomorph
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph hq.isLocalHomeomorph
  obtain ⟨f₀, hf₀⟩ := hs x₀
  obtain ⟨a, ⟨ha, hpa⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨p, hc.continuous⟩ e₀ f₀ (hf₀.trans hpe.symm)
  obtain ⟨b, ⟨hb, hpb⟩, -⟩ :=
    hc.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ f₀ e₀ (hpe.trans hf₀.symm)
  have ha' : ∀ e, q (a e) = p e := congrFun hpa
  have hb' : ∀ y, p (b y) = q y := congrFun hpb
  refine ⟨{ toFun := a, invFun := b, left_inv := ?_, right_inv := ?_ }⟩
  · refine congrFun (hc.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id ?_ e₀ ?_)
    · exact funext fun e => (hb' (a e)).trans (ha' e)
    · simp [ha, hb]
  · refine congrFun (hq.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id ?_ f₀ ?_)
    · exact funext fun y => (ha' (b y)).trans (hb' y)
    · simp [ha, hb]

namespace Knot

/-- The complement of a smooth knot in the 3-sphere is a `K(G, 1)` with universal covering space
`ℝ³`.

Route: the source states both parts without proof. The universal covering is that of Waldhausen
(`Canon.knot_complement_aspherical_proved`): the exterior has a finite hierarchy
(`Canon.Chartwise.IsStage.hasSurfaceCut`, `Canon.Chartwise.not_forall_isStageChain`), along which
its covering is exhausted by balls (`Canon.Chartwise.hasBallCovers_of_cut_of_chains`), and a union
of balls is `ℝ³` by Brown's theorem (`Canon.knot_complement_aspherical_of_isBallExhausted`). The
total spaces of universal coverings are homeomorphic by the lifting criterion
(`IsUniversalCovering.nonempty_homeomorph`).

Departure: asphericity is usually deduced from the sphere theorem; here it is read off the universal
covering (`Canon.IsUniversalCover.isEilenbergMacLaneSpaceOne`). -/
theorem isEilenbergMacLaneOne_complement_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ x₀ : ↥(K.carrierᶜ),
        IsEilenbergMacLaneOneB (FundamentalGroup ↥(K.carrierᶜ) x₀) ↥(K.carrierᶜ)) ∧
      (∀ x₀ : ↥(K.carrierᶜ), ∃ (p : EuclideanSpace ℝ (Fin 3) → ↥(K.carrierᶜ))
        (e₀ : EuclideanSpace ℝ (Fin 3)), IsUniversalCovering p e₀ x₀) ∧
      ∀ (E : Type*) [TopologicalSpace E] (p : E → ↥(K.carrierᶜ)) (e₀ : E) (x₀ : ↥(K.carrierᶜ)),
        IsUniversalCovering p e₀ x₀ → Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨hK, q, hq⟩ :=
    Canon.knot_complement_aspherical_proved K.carrier K.isSmoothKnot_carrier
  have := hq.simplyConnectedSpace
  refine ⟨fun x₀ => ⟨(hK x₀).pathConnectedSpace,
      fun x => ⟨(hK x₀).nonempty_mulEquiv x,
        fun n hn => (hK x₀).subsingleton_homotopyGroup n hn x⟩⟩,
    fun x₀ => ?_, fun E _ p e₀ x₀ hp => ?_⟩
  · obtain ⟨e₀, he₀⟩ := hq.surjective x₀
    exact ⟨q, e₀, hq.isCoveringMap, hq.simplyConnectedSpace, he₀⟩
  · have : LocallyPathConnectedSpace ↥(K.carrierᶜ) :=
      hq.isCoveringMap.isLocalHomeomorph.isOpenMap.isQuotientMap hq.isCoveringMap.continuous
        hq.surjective |>.locallyPathConnectedSpace
    exact hp.nonempty_homeomorph hq.isCoveringMap hq.surjective

end Knot
