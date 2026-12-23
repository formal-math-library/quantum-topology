import Canon.Bridge.Proofs.KhovanovRozansky.DressedMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.MatchedStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseSaddle

/-!
# Matchings of saddles

A matching made by a saddle, dressed and translated, is made by every step beneath which it lies.
Marks stay on the kind of their strand except where the band is: the marks of an edge or circle
at an end of the band go to those of the edges and circles at its sides.

## Main results

* `DiagramMatching.IsSaddle.mark_place`;
* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_saddle`.
-/

noncomputable section

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkDiagram.SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- A free circle at an end of the band becomes part of what is at a side. -/
theorem point_eq_newEnds {i : Fin D.numFreeCircles} (h : b.ends.1 = .inr i ∨ b.ends.2 = .inr i) :
    b.point (.inr i) = b.newEnds.1 ∨ b.point (.inr i) = b.newEnds.2 := by
  cases b with
  | betweenEdges x u => exact h.elim (fun e => (Sum.inl_ne_inr e).elim) fun e =>
      (Sum.inl_ne_inr e).elim
  | edgeCircle x j =>
    obtain rfl : j = i := Sum.inr.inj (h.resolve_left Sum.inl_ne_inr)
    exact .inl (dif_pos rfl)
  | onEdge x => exact h.elim (fun e => (Sum.inl_ne_inr e).elim) fun e =>
      (Sum.inl_ne_inr e).elim
  | betweenCircles j k ne =>
    refine .inl (congrArg Sum.inr ?_)
    rcases h with e | e
    · obtain rfl : j = i := Sum.inr.inj e
      exact dif_neg ne
    · obtain rfl : k = i := Sum.inr.inj e
      exact dif_pos rfl
  | onCircle j =>
    obtain rfl : j = i := Sum.inr.inj (h.elim id id)
    exact .inl rfl

/-- A free circle away from the band stays one away from the band. -/
theorem exists_point_eq_inr_ne {i : Fin D.numFreeCircles} (h₁ : b.ends.1 ≠ .inr i)
    (h₂ : b.ends.2 ≠ .inr i) :
    ∃ l, b.point (.inr i) = .inr l ∧ b.newEnds.1 ≠ .inr l ∧ b.newEnds.2 ≠ .inr l := by
  cases b with
  | betweenEdges x u => exact ⟨i, rfl, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  | edgeCircle x j =>
    have hne : i ≠ j := fun e => h₂ (congrArg Sum.inr e.symm)
    exact ⟨_, dif_neg hne, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  | onEdge x =>
    exact ⟨_, rfl, Sum.inl_ne_inr, fun e => (Fin.castSucc_lt_last i).ne' (Sum.inr.inj e)⟩
  | betweenCircles j k ne =>
    have hj : j ≠ i := fun e => h₁ (congrArg Sum.inr e)
    have hk : i ≠ k := fun e => h₂ (congrArg Sum.inr e.symm)
    have key : skipEquiv k ⟨j, ne⟩ ≠ skipEquiv k ⟨i, hk⟩ := fun e =>
      hj (congrArg Subtype.val ((skipEquiv k).injective e))
    exact ⟨_, congrArg Sum.inr (dif_neg hk), fun e => key (Sum.inr.inj e),
      fun e => key (Sum.inr.inj e)⟩
  | onCircle j =>
    exact ⟨_, rfl, fun e => h₁ (congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj e))),
      fun e => (Fin.castSucc_lt_last i).ne' (Sum.inr.inj e)⟩

end LinkDiagram.SaddleBand

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable {D : LinkDiagram} {b : D.SaddleBand} {L : DiagramMatching D (D.saddle b)}

/-- A saddle has no crossing or mark inside, and two arcs before and after it. -/
theorem IsSaddle.card_inside (hL : L.IsSaddle b) :
    Nat.card {c // L.crossings c = none} = 0 ∧ Nat.card {j // L.arcs j = none} = 2 ∧
      Nat.card {v // L.marks v = none} = 0 ∧ Nat.card {c // L.crossings.symm c = none} = 0 ∧
      Nat.card {j // L.arcs.symm j = none} = 2 ∧ Nat.card {v // L.marks.symm v = none} = 0 := by
  obtain ⟨hc, hc', hm⟩ := hL.outside
  have zero : ∀ {A : Type} {p : A → Prop}, (∀ a, ¬p a) → Nat.card {a // p a} = 0 :=
    fun h => Nat.card_eq_zero.2 (.inl ⟨fun a => h _ a.2⟩)
  have hm' : ∀ v, L.marks.symm v ≠ none := fun v hv =>
    (List.not_mem_nil ((hL.1.2.2.2.2.2.1 v).1 hv).choose_spec.1)
  exact ⟨zero hc, hL.1.2.2.2.2.2.2.2.2.1, zero hm, zero hc', hL.1.2.2.2.2.2.2.2.2.2, zero hm'⟩

/-- Where a saddle takes marks: circles away from the band to themselves, and others from an end
of the band to a side of it, if a free circle is concerned. -/
theorem IsSaddle.mark_place (hL : L.IsSaddle b) {v : L.marking.InternalMark}
    {v' : L.marking'.InternalMark} (h : v' ∈ L.marks v) :
    (∃ x x', L.marking.toMark v = .inl x ∧ L.marking'.toMark v' = .inl x') ∨
      (∃ (i : Fin D.numFreeCircles) (l : Fin (D.saddle b).numFreeCircles),
        L.marking.toMark v = .inr i ∧ L.marking'.toMark v' = .inr l ∧
          b.ends.1 ≠ .inr i ∧ b.ends.2 ≠ .inr i ∧ b.point (.inr i) = .inr l) ∨
      ((L.marking.toMark v = pointMark D b.ends.1 ∨ L.marking.toMark v = pointMark D b.ends.2) ∧
        (L.marking'.toMark v' = pointMark (D.saddle b) b.newEnds.1 ∨
          L.marking'.toMark v' = pointMark (D.saddle b) b.newEnds.2)) := by
  obtain ⟨hc, -, -⟩ := hL.outside
  obtain ⟨hP, hin, hin'⟩ := hL
  rcases hv : L.marking.toMark v with x | i
  · rcases hv' : L.marking'.toMark v' with x' | g
    · exact .inl ⟨x, x', rfl, rfl⟩
    · refine .inr (.inr ⟨?_, ?_⟩)
      · by_contra hne
        obtain ⟨x', hx'⟩ := exists_toMark_eq_inl (hc _) (fun j m l hj he hm => hne (by
          rw [← hm]
          exact hin.toMark_head hP.2.2.2.2.2.2.2.2.1 hj he)) hv h
        exact Sum.inl_ne_inr (hx'.symm.trans hv')
      · by_contra hne
        obtain ⟨f, hf⟩ := exists_toMark_eq_inr (fun j m l hj he hm => hne (by
          rw [← hm]
          exact hin'.toMark_head hP.2.2.2.2.2.2.2.2.2 hj he)) h hv'
        exact Sum.inl_ne_inr (hv.symm.trans hf)
  · obtain ⟨z, hz, hlies⟩ := hP.2.1 i v v' ((L.marking.markLiesOn_iff v _).2 hv) h
    have hv' := (L.marking'.markLiesOn_iff v' z).1 hlies
    by_cases hi : b.ends.1 = .inr i ∨ b.ends.2 = .inr i
    · refine .inr (.inr ⟨hi.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl, ?_⟩)
      rcases hz with rfl | ⟨-, rfl⟩
      · exact (b.point_eq_newEnds hi).imp (fun e => hv'.trans (congrArg _ e))
          fun e => hv'.trans (congrArg _ e)
      · exact .inr hv'
    · obtain ⟨h₁, h₂⟩ := not_or.1 hi
      obtain ⟨l, hl, -, -⟩ := b.exists_point_eq_inr_ne h₁ h₂
      obtain rfl : z = b.point (.inr i) := hz.resolve_right fun e => h₁ e.1
      exact .inr (.inl ⟨i, l, rfl, hv'.trans (congrArg _ hl), h₁, h₂, hl⟩)

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace Bridge.KhovanovRozansky

open LinkHomology (DressedStep)
open _root_.KhovanovRozansky (DiscMatching)

/-- A point whose mark is a free circle is that circle. -/
theorem eq_inr_of_pointMark_eq {D : LinkDiagram}
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} {f : Fin D.numFreeCircles}
    (h : Sum.inr f = pointMark D p) : p = .inr f := by
  rcases p with y | g
  · exact absurd h.symm (owner_inl_ne_inr y f)
  · exact congrArg Sum.inr (Sum.inr.inj h).symm

/-- A point whose mark is an edge has the slot at which it leaves on its edge. -/
theorem onEdge_of_pointMark_eq {D : LinkDiagram}
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    {x : {y // D.isOutgoing y = true}} (h : Sum.inl x = pointMark D p) : D.OnEdge p x.1 := by
  rcases p with y | g
  · refine ⟨y, rfl, ?_⟩
    exact (markAt_eq_inl_iff y x).1 h.symm
  · exact absurd h Sum.inl_ne_inr

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- The translated dressed matching of a saddle is made by a saddle step that it underlies. -/
theorem isMadeBy_discMatching_saddle (hμ : μ.Underlies s) (hk : s.kind = .saddle)
    {L₀ : DiagramMatching μ.source μ.target} (hL₀ : L₀.IsMadeBy μ.step)
    {m : _root_.KhovanovRozansky.LinkMarking X}
    {m' : _root_.KhovanovRozansky.LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅}
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  have hkind := hμ.1
  rw [hk] at hkind
  cases step with
  | saddle D b =>
    have hS : DiagramMatching.IsSaddle b L₀ := hL₀
    obtain ⟨c₀, a₀, k₀, c₁, a₁, k₁⟩ := hS.card_inside
    refine isMadeBy_discMatching_dress hμ h hS.1.2.2.1 hS.1.2.2.2.1 hS.outside.1
      (fun c d hd => ((hS.1.1 c d).1 hd).2.symm) (fun v v' hv => ?_) fun M h₀ h₁ => ?_
    · rcases hS.mark_place hv with ⟨x, x', e, e'⟩ | ⟨i, l, e, e', k₁, k₂, hl⟩ | ⟨hend, hside⟩
      · rw [e, e']
        trivial
      · rw [e, e']
        exact .inl (loop_of_circle hμ ⟨k₁, k₂, hl⟩)
      rcases e : L₀.marking.toMark v with x | i <;> rcases e' : L₀.marking'.toMark v' with x' | g <;>
        rw [e] at hend <;> rw [e'] at hside
      · trivial
      · refine .inl ((hμ.2.2.2.2 (pre.crossing.symm x.1.1, x.1.2) (post.circle g)).2
          (.inl ⟨g, .inr ⟨x.1.1, (pre.crossing.apply_symm_apply x.1.1).symm, ?_, ?_⟩, rfl⟩))
        · exact hside.imp eq_inr_of_pointMark_eq eq_inr_of_pointMark_eq
        · exact hend.imp onEdge_of_pointMark_eq onEdge_of_pointMark_eq
      · refine .inl ((hμ.2.2.2.1 (pre.circle.symm i) (post.crossing x'.1.1, x'.1.2)).2
          (.inr ⟨x'.1.1, .inl ⟨i, (pre.circle.apply_symm_apply i).symm, ?_, ?_⟩, rfl⟩))
        · exact hend.imp eq_inr_of_pointMark_eq eq_inr_of_pointMark_eq
        · exact hside.imp onEdge_of_pointMark_eq onEdge_of_pointMark_eq
      · refine .inr ⟨hk, fun k hloop => ?_, fun k hloop => ?_⟩
        · obtain ⟨l, ⟨h₁, h₂, -⟩, -⟩ := circle_of_loop hμ hloop
          have hi : pre.circle (pre.circle.symm i) = i := pre.circle.apply_symm_apply i
          exact (hend.imp eq_inr_of_pointMark_eq eq_inr_of_pointMark_eq).elim
            (fun he => h₁ (he.trans (congrArg Sum.inr hi.symm)))
            fun he => h₂ (he.trans (congrArg Sum.inr hi.symm))
        · obtain ⟨l, ⟨h₁, h₂, hp⟩, hl⟩ := circle_of_loop hμ hloop
          obtain rfl : l = g := post.circle.injective hl
          obtain ⟨l', hl', n₁, n₂⟩ := b.exists_point_eq_inr_ne h₁ h₂
          obtain rfl : l' = l := Sum.inr.inj (hl'.symm.trans hp)
          rcases hside with e | e
          · exact n₁ (eq_inr_of_pointMark_eq (D := S.saddle b) e)
          · exact n₂ (eq_inr_of_pointMark_eq (D := S.saddle b) e)
    · rw [hk]
      exact ⟨⟨h₀.1.trans c₀, h₀.2.1.trans a₀, h₀.2.2.trans k₀⟩,
        ⟨h₁.1.trans c₁, h₁.2.1.trans a₁, h₁.2.2.trans k₁⟩⟩
  | relabel _ => exact Knot.MoveKind.noConfusion hkind
  | move _ => exact Knot.MoveKind.noConfusion hkind
  | unmove _ => exact Knot.MoveKind.noConfusion hkind
  | birth _ => exact Knot.MoveKind.noConfusion hkind
  | death _ => exact Knot.MoveKind.noConfusion hkind

end Bridge.KhovanovRozansky

end Canon

end
