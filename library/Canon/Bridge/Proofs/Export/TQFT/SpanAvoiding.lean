/-
Links avoiding a given point span the state space, from the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.Export.TQFT.LinkMissingPoint
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values

/-!
# Vectors of links avoiding a point

The spanning theorem for links given by curves, carried along the isomorphism of the state
spaces; a link whose curves miss the point has thin bands which miss it.

## Main results

* `Export.mem_span_mk_notMem`
-/

open scoped Manifold ContDiff
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

/-- Every vector of the state space of a connected surface is a combination of the vectors of a
connected filling with links whose bands avoid a given point. -/
theorem mem_span_mk_notMem {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface}
    [ConnectedSpace S.surface.carrier] {E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier]
    (z₀ : M.toBordismB.carrier) (x : WRT.StateSpace p A S) :
    x ∈ Submodule.span ℂ {v : WRT.StateSpace p A S |
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        z₀ ∉ (L : Set M.toBordismB.carrier) ∧ WRT.StateSpace.mk p A M L = v} := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Canon.LinkedBordism Canon.ExtendedSurface.empty
      Canon.ExtendedSurface.empty → ℂ, ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W) := by
    choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
    exact ⟨θ, hθ⟩
  set e := WRT.stateSpaceEquiv hp hA hθ S
  let H : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther :=
    (M.toLinked ∅).withEmptySource.toWeightedBordism
  have : ConnectedSpace S.toOther.surface.carrier :=
    inferInstanceAs (ConnectedSpace S.surface.carrier)
  have : ConnectedSpace H.bordism.carrier :=
    M.toBordismB.toOtherDiffeomorph.surjective.connectedSpace
      M.toBordismB.toOtherDiffeomorph.continuous
  have hspan := Canon.bhmvSpace.span_vector_avoiding_eq_top hp hA hθ H
    (M.toBordismB.toOtherDiffeomorph z₀)
  suffices h : e x ∈ (Submodule.span ℂ {u | ∃ L : Skein.FramedLink (𝓡∂ (2 + 1))
      M.toBordismB.carrier, z₀ ∉ (L : Set M.toBordismB.carrier) ∧
        WRT.StateSpace.mk p A M L = u}).map e.toLinearMap by
    obtain ⟨y, hy, hyx⟩ := h
    rwa [← e.injective hyx]
  refine (Submodule.span_le.2 ?_) (hspan.ge (Submodule.mem_top (x := e x)))
  rintro _ ⟨L, hL, hmiss, rfl⟩
  have hint : IsInterior L := fun y hy => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
    exact hL i t
  obtain ⟨K, hzK, hKiso⟩ := exists_toOtherLink_isIsotopic_notMem M L hint z₀ hmiss
  refine ⟨WRT.StateSpace.mk p A M K, Submodule.subset_span ⟨K, hzK, rfl⟩, ?_⟩
  refine (WRT.stateSpaceEquiv_mk hp hA hθ M K).trans ?_
  refine WRT.vector_congr hp hA hθ (Canon.LinkedBordism.IsEquivalent.symm ?_)
  refine ⟨rfl, Diffeomorph.refl _ _ _, Canon.isOrientationPreserving_id _, fun _ => .rfl,
    fun _ => .rfl, ?_⟩
  have hid : L.mapAt (f := id) Function.injective_id
      (fun _ _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph _) = L := by
    unfold Canon.FramedLink.mapAt
    congr 1
    exact funext fun i => funext fun t => congrFun tangentMap_id (L.band i t)
  show Canon.FramedLink.IsIsotopic (L.mapAt (f := id) Function.injective_id
      (fun _ _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph _)) (M.toBordismB.toOtherLink K)
  rwa [hid]

end Export

end
