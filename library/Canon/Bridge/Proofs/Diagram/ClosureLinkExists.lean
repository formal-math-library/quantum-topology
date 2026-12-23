import Canon.Bridge.Proofs.Diagram.ClosureComponents
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# Every bottom tangle word has a closure in the 3-sphere

The code of the closed word, directed along the components of the tangle, is planar, hence the
code of a plane diagram of a link; its curves are the components of the tangle, so that they can
be numbered as the components are.

## Main results

* `Diagram.Sliced.IsBottomTangle.exists_isClosureLink`: the closure exists.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon

namespace Diagram

/-- An oriented code is a diagram of a link in space. -/
private theorem PD.exists_isDiagramOf (P : PD) (o : P.Orientation) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) P.numComponentsB,
      P.IsDiagramOf o L := by
  obtain ⟨M, hM⟩ := LinkDiagram.IsPlanar.exists_represents (P.toLinkDiagram_isPlanar o)
  have h : P.IsDiagramOf o (Knot.Link.ofPeriodOne M (Equiv.refl _)) := by
    rw [PD.isDiagramOf_iff_represents, Knot.Link.toPeriodOne_ofPeriodOne]
    exact hM
  rw [h.numComponents_eq]
  exact ⟨_, h⟩

namespace Sliced

namespace IsBottomTangle

variable {T : List (List Elementary)} {n : ℕ}

/-- Every bottom tangle word has a closure in the 3-sphere. -/
theorem exists_isClosureLink (hT : IsBottomTangle T n) :
    ∃ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      IsClosureLink T n K := by
  classical
  obtain ⟨-, hE, -, hopp, hedge, -⟩ := hT.closureDartEnd_spec
  have hW := hT.forward_basePoints.1
  -- the directions of the darts
  have hforward : ∀ d, closureDartEnd T n ((toPD (Sliced.closure T n)).edge d) ∈ forwardEnds T n ↔
      closureDartEnd T n d ∉ forwardEnds T n := by
    intro d
    obtain ⟨k, -, -, hk⟩ := hedge d
    rw [← hk]
    clear hk
    induction k with
    | zero => exact hT.cross_mem_forwardEnds_iff (hE d).1
    | succ k ih =>
      rw [Function.iterate_succ_apply',
        hT.next_mem_forwardEnds_iff (((hE d).1.cross hW).iterate_next hW k)]
      exact ih
  let o : (toPD (Sliced.closure T n)).Orientation :=
    { out := fun d => decide (closureDartEnd T n d ∉ forwardEnds T n)
      out_edge := fun d => by simp [hforward d]
      out_opp := fun d => by simp [hopp d, hT.exit_mem_forwardEnds_iff (hE d).1]
      loopDir := fun _ => false }
  have hout : ∀ d, o.out d = true ↔ ∃ i : Fin n, closureDartEnd T n d ∈ bottomPath T i := by
    intro d
    have hd := isEnd_of_isCrossEnd_closure (hE d).1 (hE d).2
    simp only [o, decide_eq_true_eq, hT.mem_bottomPath_iff hd]
    rw [← hT.exit_mem_forwardEnds_iff (hE d).1]
    exact ⟨exists_mem_componentEnds, fun ⟨_, h⟩ => mem_forwardEnds_of_componentEnds h⟩
  -- a plane diagram with that code
  have hn := hT.numComponentsB_toPD_closure
  obtain ⟨L₀, hL₀⟩ := (toPD (Sliced.closure T n)).exists_isDiagramOf o
  revert L₀ hL₀
  rw [hn]
  intro L₀ hL₀
  obtain ⟨D₀, ⟨comp₀, par, hm⟩, hD₀⟩ := hL₀
  -- its curves are the components of the tangle
  choose comp hcomp using fun d => hT.exists_onComponent (hE d).1
  have hiff : ∀ d d', comp d = comp d' ↔ comp₀ d = comp₀ d' := by
    refine fun d d' => ⟨fun h => hm.comp_eq_of_rel
      (hT.circleSetoid_of_onComponent (hcomp d) (h ▸ hcomp d')), fun h => ?_⟩
    have hle : StateCircles.circleSetoid (toPD (Sliced.closure T n)).edge
        (toPD (Sliced.closure T n)).opp ≤ Setoid.ker comp :=
      StateCircles.circleSetoid_le
        (fun x => hT.onComponent_unique (hE _).1 (hT.onComponent_edge x (hcomp x)) (hcomp _))
        (fun x => hT.onComponent_unique (hE _).1 (hT.onComponent_opp x (hcomp x)) (hcomp _))
    exact hle (hm.rel_of_comp_eq h)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ d, σ (comp d) = comp₀ d := by
    let g : {j : Fin n // ∃ d, comp d = j} → {j : Fin n // ∃ d, comp₀ d = j} :=
      fun j => ⟨comp₀ j.2.choose, _, rfl⟩
    have hg : ∀ d, g ⟨comp d, d, rfl⟩ = ⟨comp₀ d, d, rfl⟩ := fun d => Subtype.ext
      ((hiff _ _).1 (⟨d, rfl⟩ : ∃ d', comp d' = comp d).choose_spec)
    have hbij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
        rw [hg, hg] at h
        exact Subtype.ext ((hiff a b).2 (congrArg Subtype.val h))
      · rintro ⟨_, a, rfl⟩
        exact ⟨_, hg a⟩
    refine ⟨(Equiv.ofBijective g hbij).extendSubtype, fun d => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨d, rfl⟩]
    exact congrArg Subtype.val (hg d)
  refine ⟨⟨(L₀.reindex σ).toSphere, fun i => bottomLinkingMatrix T n i i⟩, hT, fun _ => rfl, o,
    D₀.reindex σ, fun d => σ.symm (comp₀ d), par, L₀.reindex σ, hm.reindex σ, hD₀.reindex σ,
    Knot.Link.IsotopicB.refl _, fun d => ⟨fun i hi => ?_, hout d⟩⟩
  show σ.symm (comp₀ d) = i
  rw [← hσ d, Equiv.symm_apply_apply]
  refine hT.onComponent_unique (hE d).1 (hcomp d) ?_
  rcases hi with hi | hi
  · exact Or.inr ((hT.mem_bottomPath_iff (isEnd_of_isCrossEnd_closure (hE d).1 (hE d).2)).1 hi)
  · obtain ⟨b, hb, hbd⟩ := List.mem_map.1 hi
    obtain ⟨hbE, hb'⟩ := hT.isEnd_and_exit_mem_componentEnds hb
    exact Or.inl (hbd ▸ hb')

end IsBottomTangle

end Sliced

end Diagram

end
