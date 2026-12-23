/-
Any two vertices of a based manifold reach one another along the moves of stages.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStages
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.CircleStep

/-!
# Vertices joined along stages

The stages of two vertices of positive genus are carried, fixing the basepoint, and then moved
by one circle step to strongly admissible stages which are joined by moves keeping the basepoint
through strongly admissible stages.  When moves of stages are followed by edges, the vertices
reach one another.

## Main results

* `FloerAnalysis.HasStageEdges.exists_vertex_of_areJoinedBy`: edges follow moves of strongly
  admissible stages at the basepoint.
* `FloerAnalysis.HasStageEdges.exists_vertex_of_carried_of_circleStep`: the ends.
* `FloerAnalysis.HasStageEdges.isReachable_of_joins`: any two vertices reach one another when
  stages of diagrams at the basepoint are so joined.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HasStageEdges

open MOV

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (H : HasStageEdges X f s)
  {A B : Stage X.toClosed}
include H

/-- A vertex over a carried stage, reached from one over the stage. -/
theorem exists_vertex_of_isCarriedKeeping
    (hAB : Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} A B)
    (n : FloerVertex X f s) (hn : A.IsOver n.diagram) :
    ∃ n' : FloerVertex X f s, B.IsOver n'.diagram ∧ n.IsReachable n' ∧ n'.IsReachable n := by
  obtain ⟨Ψ, φ, hΨ, h0, hL, hφ, hside, hmap⟩ := hAB
  have hw : ∀ t, Ψ t X.basepoint = X.basepoint := fun t =>
    (hL t).le (mem_image_of_mem _ (mem_singleton _))
  obtain ⟨d, hd, -, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hΨ h0 hw
  have hB : B.IsOver (n.push d hs).diagram :=
    hn.push hs hφ (by rw [hd]; exact hside) (by rw [hd]; exact hmap)
  exact ⟨_, hB, H.reachable_of_isotopy hΨ h0 hw hφ hside hmap hn hB⟩

/-- **Carrying and one circle step** to a strongly admissible stage are followed by edges. -/
theorem exists_vertex_of_carried_of_circleStep {A' : Stage X.toClosed}
    (hAA' : Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} A A')
    (hA'B : A'.IsCircleStep B)
    (hB : B.IsStronglyAdmissibleFor X.orientation s) (hw : A.IsAtPoint X.basepoint)
    (n : FloerVertex X f s) (hn : A.IsOver n.diagram) :
    ∃ n' : FloerVertex X f s, B.IsOver n'.diagram ∧ (∀ f', n'.diagram.IsAdmissibleFor f' s) ∧
      n.IsReachable n' ∧ n'.IsReachable n := by
  obtain ⟨m, hm, h₁, h₂⟩ := H.exists_vertex_of_isCarriedKeeping hAA' n hn
  obtain ⟨n', hn', hadm⟩ :=
    B.exists_vertex_over hB (hA'B.isAtPoint_iff.2 (hAA'.isAtPoint hw)) f H.paths
  obtain ⟨h₃, h₄⟩ := H.circle A' B m n' hA'B hm hn'
  exact ⟨n', hn', hadm, h₁.trans h₃, h₄.trans h₂⟩

/-- Strongly admissible stages at the basepoint that differ by a step keeping it have vertices
reached from one another. -/
theorem reachable_of_isStepKeeping (h : Stage.IsStepKeeping (M := X.toClosed) {X.basepoint} A B)
    {n n' : FloerVertex X f s} (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram)
    (hs : n.diagram.IsAdmissibleFor .minus s) (hs' : n'.diagram.IsAdmissibleFor .minus s) :
    n.IsReachable n' ∧ n'.IsReachable n := by
  have key : ∀ {P Q : Stage X.toClosed} {a b : FloerVertex X f s},
      Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} P Q ∨
        P.IsCircleStep Q ∨ P.IsBendStep Q →
      P.IsOver a.diagram → Q.IsOver b.diagram → a.diagram.IsAdmissibleFor .minus s →
      b.diagram.IsAdmissibleFor .minus s → a.IsReachable b ∧ b.IsReachable a := by
    rintro P Q a b (⟨Ψ, φ, hΨ, h0, hL, hφ, hside, hmap⟩ | hc | hb) ha hb' hsa hsb
    · exact H.reachable_of_isotopy hΨ h0
        (fun t => (hL t).le (mem_image_of_mem _ (mem_singleton _))) hφ hside hmap ha hb'
    · exact H.circle P Q a b hc ha hb'
    · exact H.bend P Q a b hb ha hb' hsa hsb
  rcases h with h | h
  · exact key h hn hn' hs hs'
  · exact (key h hn' hn hs' hs).symm

/-- **Moves of strongly admissible stages at the basepoint are followed by edges.** -/
theorem exists_vertex_of_areJoinedBy
    (h : Stage.AreJoinedBy (Stage.IsStepKeeping (M := X.toClosed) {X.basepoint})
      (fun Y => Y.IsStronglyAdmissibleFor X.orientation s ∧ Y.IsAtPoint X.basepoint) A B)
    (n : FloerVertex X f s) (hn : A.IsOver n.diagram) (hs : n.diagram.IsAdmissibleFor .minus s) :
    ∃ n' : FloerVertex X f s, B.IsOver n'.diagram ∧ n.IsReachable n' ∧ n'.IsReachable n := by
  suffices ∃ n' : FloerVertex X f s, B.IsOver n'.diagram ∧ n'.diagram.IsAdmissibleFor .minus s ∧
      n.IsReachable n' ∧ n'.IsReachable n from
    let ⟨n', h₁, _, h₂⟩ := this
    ⟨n', h₁, h₂⟩
  obtain ⟨-, hc⟩ := h
  induction hc with
  | refl => exact ⟨n, hn, hs, .refl n, .refl n⟩
  | @tail P Q _ hPQ ih =>
    obtain ⟨m, hm, hms, h₁, h₂⟩ := ih
    obtain ⟨n', hn', hadm⟩ := Q.exists_vertex_over hPQ.2.1 hPQ.2.2 f H.paths
    obtain ⟨h₃, h₄⟩ := H.reachable_of_isStepKeeping hPQ.1 hm hn' hms (hadm _)
    exact ⟨n', hn', hadm _, h₁.trans h₃, h₄.trans h₂⟩

/-- **Vertices of positive genus reach one another** when their stages are carried, fixing the
basepoint, and moved by one circle step to strongly admissible stages which are joined at the
basepoint. -/
theorem isReachable_of_joined {A' B₁ B' : Stage X.toClosed} {n n' : FloerVertex X f s}
    (hn : A.IsOver n.diagram) (hn' : A'.IsOver n'.diagram) (hw : A.IsAtPoint X.basepoint)
    (hw' : A'.IsAtPoint X.basepoint) {A₁ A₁' : Stage X.toClosed}
    (hc : Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} A A₁)
    (hs : A₁.IsCircleStep B₁) (hB : B₁.IsStronglyAdmissibleFor X.orientation s)
    (hc' : Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} A' A₁')
    (hs' : A₁'.IsCircleStep B') (hB' : B'.IsStronglyAdmissibleFor X.orientation s)
    (hj : Stage.AreJoinedBy (Stage.IsStepKeeping (M := X.toClosed) {X.basepoint})
      (fun Y => Y.IsStronglyAdmissibleFor X.orientation s ∧ Y.IsAtPoint X.basepoint) B₁ B') :
    n.IsReachable n' := by
  obtain ⟨m, hm, hadm, h₁, -⟩ := H.exists_vertex_of_carried_of_circleStep hc hs hB hw n hn
  obtain ⟨m', hm', -, -, h₄⟩ :=
    H.exists_vertex_of_carried_of_circleStep hc' hs' hB' hw' n' hn'
  obtain ⟨p, hp, h₂, -⟩ := H.exists_vertex_of_areJoinedBy hj m hm (hadm _)
  exact h₁.trans (h₂.trans ((H.same B' p m' hp hm').trans h₄))

/-- **Any two vertices reach one another** when the stages of two vertices of positive genus are
carried, fixing the basepoint, and moved by one circle step to strongly admissible stages joined
at the basepoint. -/
theorem isReachable_of_joins
    (hcore : ∀ (n n' : FloerVertex X f s) (hg : 0 < n.diagram.genus) (hg' : 0 < n'.diagram.genus),
      ∃ A B A' B' : Stage X.toClosed,
        Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} (n.stage hg) A ∧
        A.IsCircleStep B ∧ B.IsStronglyAdmissibleFor X.orientation s ∧
        Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} (n'.stage hg') A' ∧
        A'.IsCircleStep B' ∧ B'.IsStronglyAdmissibleFor X.orientation s ∧
        Stage.AreJoinedBy (Stage.IsStepKeeping (M := X.toClosed) {X.basepoint})
          (fun Y => Y.IsStronglyAdmissibleFor X.orientation s ∧ Y.IsAtPoint X.basepoint) B B')
    (n n' : FloerVertex X f s) : n.IsReachable n' := by
  have hpos : ∀ k : FloerVertex X f s,
      ∃ k' : FloerVertex X f s, 0 < k'.diagram.genus ∧ k.IsReachable k' ∧ k'.IsReachable k := by
    intro k
    by_cases h : k.diagram.genus = 0
    · exact H.raise k h
    · exact ⟨k, Nat.pos_of_ne_zero h, .refl k, .refl k⟩
  have hat : ∀ (k : FloerVertex X f s) (hg : 0 < k.diagram.genus),
      (k.stage hg).IsAtPoint X.basepoint := fun k hg => by
    rw [Stage.IsAtPoint, (k.isOver_stage hg).basepoint_eq, k.inclusion_basepoint]
  obtain ⟨k, hg, h₁, -⟩ := hpos n
  obtain ⟨k', hg', -, h₂⟩ := hpos n'
  obtain ⟨A, B, A', B', hc, hs, hB, hc', hs', hB', hj⟩ := hcore k k' hg hg'
  exact h₁.trans ((H.isReachable_of_joined (k.isOver_stage hg) (k'.isOver_stage hg') (hat k hg)
    (hat k' hg') hc hs hB hc' hs' hB' hj).trans h₂)

end FloerAnalysis.HasStageEdges

end
