/-
Isolated flows of taut pieces whose side embeds in the three-sphere.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ConnectedEdges
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Induction
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.PieceImage
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautImage

/-!
# Isolated flows of taut pieces in the three-sphere

A taut piece whose side embeds in the three-sphere, with the orientation preserved, and has
connected edge becomes a taut piece of the sphere.  That one has an isolated flow by the
hierarchy, which ends in balls with one suture, and the flow pulls back along the embedding.

## Main results

* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_sphereThree`
* `FarFloer.Sutured.TautFlow.exists_piece_sphereThree`
* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_embedsInSphereThree`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open Canon Canon.Sutured Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

/-- A taut piece of the three-sphere with connected edge, a suture and nothing to fill has an
isolated flow. -/
theorem hasIsolatedFlow_sphereThree (o : Manifold.Orientation (𝓡 3) SphereThree)
    (P : Piece SphereThree) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) : HasIsolatedFlow o P.height P.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine property_of_hierarchy (C := fun R => HasIsolatedFlow o R.height R.sign) hP hE hs hf
    (fun R φ ε hR _ hg hr hε H => hasIsolatedFlow_of_children_width hg.1 hg.2.1 hr
      (hR.filled_eq_empty hf) hε H)
    fun R _ ht he hc => R.hasIsolatedFlow_of_ball ht he hc

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

omit [ConnectedSpace N] in
/-- A taut piece with connected edge and a suture whose side embeds in the three-sphere, with the
orientation preserved, is carried there to a taut piece with connected edge, a suture and nothing
to fill that has the same functions near the side. -/
theorem exists_piece_sphereThree (o : Manifold.Orientation (𝓡 3) N) (P : Piece N)
    (hP : P.IsTaut) (hemb : EmbedsInSphereThree o.toOther P.side) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) :
    ∃ (o' : Manifold.Orientation (𝓡 3) SphereThree) (Q : Piece SphereThree) (F : N → SphereThree)
      (U : Set N), IsOpen U ∧ InjOn F U ∧
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x ∧ o.PreservesAt o' F x) ∧ P.side ⊆ U ∧
      Q.side = F '' P.side ∧
      (∀ᶠ x in 𝓝ˢ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x) ∧
      Q.IsTaut ∧ IsConnected Q.edge ∧ Q.sutures.Nonempty ∧ Q.filled = ∅ := by
  obtain ⟨o', F, U, hU, hPU, hinj, hd⟩ := hemb
  have hPU' : P.side ⊆ (⟨U, hU⟩ : Opens N) := hPU
  set κ : (⟨U, hU⟩ : Opens N) → SphereThree := fun y => F y
  have hκd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ := fun y =>
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) (⟨U, hU⟩ : Opens N) y).comp _ _
      (hd y y.2).1
  have hκe : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκd.contMDiff.continuous
      (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) hκd.isOpenMap
  obtain ⟨Q, hQf, hQside, hQnear⟩ := exists_piece_image (P := P) ⟨U, hU⟩ hPU' hκd hκe
  have hside : Q.side = F '' P.side := by
    rw [hQside]
    exact Subset.antisymm (image_subset_iff.2 fun y hy => mem_image_of_mem F hy)
      (image_subset_iff.2 fun y hy => ⟨⟨y, hPU hy⟩, hy, rfl⟩)
  have hat : ∀ x ∈ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x := fun x hx =>
    (hQnear ⟨x, hPU hx⟩ hx).self_of_nhds
  have hnear : ∀ᶠ x in 𝓝ˢ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x :=
    eventually_nhdsSet_iff_forall.2 fun x hx => by
      rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hPU hx⟩]
      exact eventually_map.2 (hQnear ⟨x, hPU hx⟩ hx)
  have hFc : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x := fun x hx => (hd x hx).1.contMDiffAt
  have hQt : Q.IsTaut := hP.image hU hPU hκe (fun x hx => (hFc x hx).contMDiffWithinAt)
    (fun x hx => ((hd x hx).1.mfderivToContinuousLinearEquiv (by simp)).bijective) hside
    fun x hx => by
      rw [(hat x (show P.height x = 0 from hx).ge).2]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hedge : Q.edge = F '' P.edge := by
    refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun x hx => ?_)
    · obtain ⟨x, hx, rfl⟩ := hside.le (show y ∈ Q.side from (show Q.height y = 0 from hy).ge)
      exact ⟨x, (hat x hx).1.symm.trans hy, rfl⟩
    · exact (hat x (show P.height x = 0 from hx).ge).1.trans hx
  obtain ⟨z, hz0, hz1⟩ := hs
  exact ⟨Manifold.Orientation.ofOther o', Q, F, U, hU, hinj, fun x hx =>
    ⟨(hd x hx).1, (Manifold.Orientation.preservesAt_iff_other _ _ F x).2 (hd x hx).2⟩, hPU, hside,
    hnear, hQt, hedge ▸ hE.image F fun x hx =>
      (hFc x (hPU (show P.height x = 0 from hx).ge)).continuousAt.continuousWithinAt,
    ⟨F z, (hat z (hz0 : P.height z = 0).ge).1.trans hz0,
      (hat z (hz0 : P.height z = 0).ge).2.trans hz1⟩, hQf⟩

/-- **Pieces that embed in the sphere.** A taut piece whose side embeds in the three-sphere and
has connected edge, with sutures on its edge and outside its side a point, has an isolated
flow. -/
theorem hasIsolatedFlow_of_embedsInSphereThree (o : Manifold.Orientation (𝓡 3) N) (P : Piece N)
    (hP : P.IsTaut) (hES : P.HasEdgeSutures) (hne : P.side ≠ univ)
    (hemb : EmbedsInSphereThree o.toOther P.side) (hc : HasConnectedEdges P.height) :
    HasIsolatedFlow o P.height P.sign := by
  obtain ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  have hcomp : connectedComponentIn {y | 0 ≤ P.height y} x₀ = P.side :=
    P.isConnected.isPreconnected.connectedComponentIn hx₀
  obtain ⟨z, hz, hz0⟩ := P.isCompactSide.exists_zero_mem_component hne hx₀
  have hE : IsConnected P.edge := by
    refine ⟨⟨z, hz0⟩, ?_⟩
    have h := hc x₀ hx₀
    rw [hcomp] at h
    rwa [show P.edge = P.side ∩ {y | P.height y = 0} from
      (inter_eq_right.2 fun y (hy : P.height y = 0) => hy.ge).symm]
  obtain ⟨s, -, hs⟩ := hES z hz0
  obtain ⟨o', Q, F, U, hU, hinj, hd, hPU, hside, hnear, hQt, hQE, hQs, hQf⟩ :=
    exists_piece_sphereThree o P hP hemb hE ⟨s, hs⟩
  exact hasIsolatedFlow_of_embedding P.isCompactSide.contMDiff.continuous hU hinj
    (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) hPU hside hnear
    (hasIsolatedFlow_sphereThree o' Q hQt hQE hQs hQf)

end FarFloer.Sutured.TautFlow

end
