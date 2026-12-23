import Canon.Bridge.Proofs.KhovanovRozansky.DressedMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.MatchedStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseCircle

/-!
# Matchings of births and deaths

A matching made by a birth or a death, dressed and translated, is made by every step beneath
which it lies: the circles that are kept go to those to which they are related, no mark leaves
its edge, and the circle that appears or disappears is inside with one mark.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_birth`,
  `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_death`.
-/

noncomputable section

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable {E : LinkDiagram} {L : DiagramMatching E E.addCircle}

/-- A birth has no crossing inside before or after it, nor mark or arc before it; after it one
mark and one arc. -/
theorem IsBirth.card_inside (hL : IsBirth E L) :
    Nat.card {c // L.crossings c = none} = 0 ∧ Nat.card {j // L.arcs j = none} = 0 ∧
      Nat.card {v // L.marks v = none} = 0 ∧ Nat.card {c // L.crossings.symm c = none} = 0 ∧
      Nat.card {j // L.arcs.symm j = none} = 1 ∧ Nat.card {v // L.marks.symm v = none} = 1 := by
  obtain ⟨hc, hc', hm, ha⟩ := hL.outside
  obtain ⟨m, j, hmj, -, -, -, huniq⟩ := hL.exists_loop
  have zero : ∀ {A : Type} {p : A → Prop}, (∀ a, ¬p a) → Nat.card {a // p a} = 0 :=
    fun h => Nat.card_eq_zero.2 (.inl ⟨fun a => h _ a.2⟩)
  exact ⟨zero hc, zero ha, zero hm, zero hc', hL.2.2.2.2.2.2.2.2.2,
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext ((huniq _ a.2).trans (huniq _ b.2).symm)⟩, ⟨⟨m, hmj⟩⟩⟩⟩

/-- The marks before a birth that lie on free circles are just those that it takes to one, and
each circle goes to itself. -/
theorem IsBirth.mark_place (hL : IsBirth E L) {v : L.marking.InternalMark}
    {v' : L.marking'.InternalMark} (h : v' ∈ L.marks v) :
    (∃ x x', L.marking.toMark v = .inl x ∧ L.marking'.toMark v' = .inl x') ∨
      ∃ i : Fin E.numFreeCircles, L.marking.toMark v = .inr i ∧
        L.marking'.toMark v' = .inr (i.castSucc : Fin (E.numFreeCircles + 1)) := by
  obtain ⟨hc, -, -, ha⟩ := hL.outside
  rcases hv : L.marking.toMark v with x | i
  · obtain ⟨x', hx'⟩ := exists_toMark_eq_inl (hc _) (fun j _ _ hj _ => absurd hj (ha j)) hv h
    exact .inl ⟨x, x', rfl, hx'⟩
  · obtain ⟨z, rfl, hz⟩ := hL.2.1 i v v' ((L.marking.markLiesOn_iff v _).2 hv) h
    exact .inr ⟨i, rfl, (L.marking'.markLiesOn_iff v' _).1 hz⟩

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace Bridge.KhovanovRozansky

open LinkHomology (DressedStep)
open _root_.KhovanovRozansky (DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- The translated dressed matching of a birth is made by a birth step that it underlies. -/
theorem isMadeBy_discMatching_birth (hμ : μ.Underlies s) (hk : s.kind = .birth)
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
  | birth E =>
    have hB : DiagramMatching.IsBirth S L₀ := hL₀
    obtain ⟨c₀, a₀, k₀, c₁, a₁, k₁⟩ := hB.card_inside
    refine isMadeBy_discMatching_dress hμ h hB.2.2.1 hB.2.2.2.1 hB.outside.1
      (fun c d hd => ((hB.1 c d).1 hd).2.symm) (fun v v' hv => ?_) fun M h₀ h₁ => ?_
    · rcases hB.mark_place hv with ⟨x, x', e, e'⟩ | ⟨i, e, e'⟩ <;> rw [e, e']
      · trivial
      · exact .inl (loop_of_circle hμ rfl)
    · rw [hk]
      exact ⟨⟨h₀.1.trans c₀, h₀.2.1.trans a₀, h₀.2.2.trans k₀⟩,
        ⟨h₁.1.trans c₁, h₁.2.1.trans a₁, h₁.2.2.trans k₁⟩⟩
  | relabel _ => exact Knot.MoveKind.noConfusion hkind
  | move _ => exact Knot.MoveKind.noConfusion hkind
  | unmove _ => exact Knot.MoveKind.noConfusion hkind
  | death _ => exact Knot.MoveKind.noConfusion hkind
  | saddle _ _ => exact Knot.MoveKind.noConfusion hkind

/-- The translated dressed matching of a death is made by a death step that it underlies. -/
theorem isMadeBy_discMatching_death (hμ : μ.Underlies s) (hk : s.kind = .death)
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
  | death E =>
    have hB : DiagramMatching.IsBirth T L₀.symm := hL₀
    obtain ⟨c₁, a₁, k₁, c₀, a₀, k₀⟩ := hB.card_inside
    refine isMadeBy_discMatching_dress hμ h hB.2.2.2.1 hB.2.2.1 hB.outside.2.1
      (fun c d hd => ((hB.1 d c).1 ((PEquiv.mem_iff_mem _).2 hd)).2) (fun v v' hv => ?_)
      fun M h₀ h₁ => ?_
    · rcases hB.mark_place ((PEquiv.mem_iff_mem _).2 hv) with ⟨x, x', e, e'⟩ | ⟨i, e, e'⟩ <;>
        dsimp only [DiagramMatching.symm] at e e' <;> rw [e, e']
      · trivial
      · exact .inl (loop_of_circle hμ rfl)
    · rw [hk]
      exact ⟨⟨h₀.1.trans c₀, h₀.2.1.trans a₀, h₀.2.2.trans k₀⟩,
        ⟨h₁.1.trans c₁, h₁.2.1.trans a₁, h₁.2.2.trans k₁⟩⟩
  | relabel _ => exact Knot.MoveKind.noConfusion hkind
  | move _ => exact Knot.MoveKind.noConfusion hkind
  | unmove _ => exact Knot.MoveKind.noConfusion hkind
  | birth _ => exact Knot.MoveKind.noConfusion hkind
  | saddle _ _ => exact Knot.MoveKind.noConfusion hkind

end Bridge.KhovanovRozansky

end Canon

end
