/-
Circles apart from the belt of a separating handle which bound in the handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lifting

/-!
# Bounding circles apart from the belt

When the feet of a handle of index one lie in distinct components of the incoming surface a
circle of the outgoing surface which is apart from the belt and null-homotopic in the handle is
null-homotopic in the surface or it is the belt.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.nullhomotopic_or_sameCircle_of_apart`: the claim.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology BordismB
open BordismPresentation.Surgery (SameCircle Apart)

noncomputable section

namespace BordismPresentation

namespace Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- Every point of the handle is joined to the incoming end. -/
theorem exists_joined_inEnd (w : W.carrier) : ∃ x, Joined (W.inEnd x) w := by
  have hcyl : ∀ p : L.carrier × I, Joined (W.inEnd p.1) (e p) := fun p =>
    ⟨{ toFun := fun s => e (p.1, s * p.2)
       continuous_toFun := H.cylinder.continuous.comp (continuous_const.prodMk (by fun_prop))
       source' := by simpa using H.cylinder.apply_zero p.1
       target' := by simp }⟩
  rcases (H.cover.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨p.1, hcyl p⟩
  · refine ⟨d false q.2, (hcyl (d false q.2, 1)).trans ?_⟩
    rw [← H.apply_end, endPoint_false]
    exact ⟨{ toFun := fun s => h (s * q.1, q.2)
             continuous_toFun := H.continuous.comp ((by fun_prop : Continuous fun s : I =>
               s * q.1).prodMk continuous_const)
             source' := by simp
             target' := by simp }⟩

/-- **Circles apart from the belt.** -/
theorem nullhomotopic_or_sameCircle_of_apart
    (hd : d true 0 ∉ connectedComponent (d false 0)) {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    {a : C(Circle, M.carrier)} (hap : Apart (some a) (some b))
    (han : (W.outEnd.comp a).Nullhomotopic) : a.Nullhomotopic ∨ SameCircle a b := by
  obtain ⟨c, hc⟩ := han
  obtain ⟨x, hx⟩ := H.exists_joined_inEnd c
  have hcar : SameCircle (W.inEnd.comp (ContinuousMap.const Circle x)) (W.outEnd.comp a) :=
    .inl ((ContinuousMap.homotopic_const_iff.2 hx).trans hc.symm)
  obtain ⟨a₁, a₂, ha₁, hoff, hsame, hlift, hsame₂⟩ :=
    Surgery.exists_lifted_circle H hb hcar hap
  have ha₁n : a₁.Nullhomotopic := hsame.nullhomotopic ⟨x, .refl _⟩
  by_cases hf : ∃ j, d j 0 ∈ connectedComponent (a₁ 1)
  · obtain ⟨j, hj⟩ := hf
    have hno : d (!j) 0 ∉ connectedComponent (a₁ 1) := fun hm => hd <| by
      rw [connectedComponent_eq hj] at hm
      cases j
      · exact hm
      · exact connectedComponent_eq hm ▸ mem_connectedComponent
    exact (H.nullhomotopic_or_sameCircle ha₁ ha₁n hoff hj hno hb hlift).imp
      hsame₂.symm.nullhomotopic hsame₂.trans
  · -- a component without feet lifts whole
    left
    push Not at hf
    refine hsame₂.symm.nullhomotopic ?_
    obtain ⟨y, ⟨G⟩⟩ := ha₁n
    have hG : ∀ p, G p ∉ feet d := fun p hp => by
      obtain ⟨j, v, -, hv⟩ := mem_iUnion.1 hp
      refine hf j ?_
      have h1 : G p ∈ connectedComponent (a₁ 1) :=
        (isPreconnected_range G.continuous).subset_connectedComponent ⟨(0, 1), G.apply_zero 1⟩
          (mem_range_self p)
      rw [connectedComponent_eq h1, ← hv]
      exact (isPreconnected_range
        (H.disc.isLocalDiffeomorph j).contMDiff.continuous).subset_connectedComponent
          (mem_range_self _) (mem_range_self 0)
    obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
    refine ⟨T ⟨G (1, 1), hG _⟩, ⟨{
      toFun := fun p => T ⟨G p, hG p⟩
      continuous_toFun := hT.continuous.comp (G.continuous.subtype_mk _)
      map_zero_left := fun u => injective_outEnd W ?_
      map_one_left := fun u => ?_ }⟩⟩
    · rw [hTe, hlift]
      exact congrArg (fun z => e (z, 1)) (G.apply_zero u)
    · exact congrArg T (Subtype.ext ((G.apply_one u).trans (G.apply_one 1).symm))

end Handle.IsHandlePieces

end BordismPresentation
