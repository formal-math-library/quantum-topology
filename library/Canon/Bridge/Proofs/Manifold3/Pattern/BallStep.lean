/-
A stage on a ball is a pattern on a sphere.
-/
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Contractible

/-!
# Stages on balls

A stage on a ball has trivial group and finitely many faces.  If the patterned part of the boundary
is connected and some of it lies off the traces, the pattern is connected and has an ideal vertex
that shares no side with another.

## Main results

* `Manifold3.Pattern.Stage.ball_pattern`: the pattern of a stage on a ball.
-/

open Set Metric TopManifold

noncomputable section

namespace Manifold3.Pattern

/-- **A stage on a ball.**  Its group is trivial and its faces are finitely many; if the patterned
part is connected and not all traces, the pattern is connected and has an ideal vertex sharing no
side. -/
theorem Stage.ball_pattern {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {m : Marking X}
    {p : W → X} (hp : Canon.IsUniversalCover p)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ X) {G : Type} [Group G] {F : Type}
    [MulAction G F] {D : SimpleGraph F} (st : Stage m p G D) (hconn : IsPreconnected m.patterned)
    (hoff : (m.patterned \ m.traces).Nonempty) :
    Subsingleton G ∧ Finite F ∧ IsSurfacePattern G D ∧ D.Connected ∧
      ∃ a b c d, IsIsolated D a b c d := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace X := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have := hp.simplyConnectedSpace
  have hpinj : Function.Injective p := hp.isCoveringMap.injective_of_simplyConnectedSpace
  let P : W ≃ₜ X := (Equiv.ofBijective p ⟨hpinj, hp.surjective⟩).toHomeomorphOfContinuousOpen
    hp.isCoveringMap.continuous hp.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hG : Subsingleton G := by
    refine ⟨fun g h => st.deck.injective (Subtype.ext (Homeomorph.ext fun w => hpinj ?_))⟩
    rw [(st.deck g).2 w, (st.deck h).2 w]
  have hF : Finite F := by
    obtain ⟨E, hE⟩ := st.isSurfacePattern.finite_faces
    refine Finite.of_injective (β := E) (fun u => ⟨u, ?_⟩) fun u v h => congrArg Subtype.val h
    obtain ⟨g, hg⟩ := hE u
    rwa [Subsingleton.elim g 1, one_smul] at hg
  have hne : Nonempty F := by
    obtain ⟨x, hx⟩ := hoff
    obtain ⟨w, rfl⟩ := hp.surjective x
    obtain ⟨a, _⟩ := st.spare w hx
    exact ⟨a⟩
  have hplace : ∀ u, (st.place u).Nonempty := fun u => by
    rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, hw, hw'⟩
    · exact ⟨w, hw ▸ mem_singleton w⟩
    · exact ⟨w, hw' ▸ mem_connectedComponentIn hw⟩
  have hpre : IsPreconnected (p ⁻¹' m.patterned) := by
    rw [show p ⁻¹' m.patterned = P.symm '' m.patterned from (P.symm.image_eq_preimage_symm _).symm]
    exact hconn.image _ P.symm.continuous.continuousOn
  refine ⟨hG, hF, st.isSurfacePattern, ⟨fun u v => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hplace u
    obtain ⟨b, hb⟩ := hplace v
    exact st.reachable u v a ha b hb (hpre.subset_connectedComponentIn (st.place_subset u ha)
      subset_rfl (st.place_subset v hb))
  · obtain ⟨x, hx⟩ := hoff
    obtain ⟨w, rfl⟩ := hp.surjective x
    obtain ⟨a, b, c, d, h, -⟩ := st.spare w hx
    exact ⟨a, b, c, d, h⟩

end Manifold3.Pattern

end
