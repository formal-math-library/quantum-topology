import Canon.Bridge.Proofs.KhovanovRozansky.DressedMadeBy

/-!
# Matchings of isotopies of the plane

A matching made by a relabelling, dressed and translated, is made by every isotopy step with the
same relations: it matches everything, and closed components go to those to which they are
related.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_isotopy`.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (DiagramMatching)
open LinkHomology (DressedStep)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}

/-- The translated dressed matching of a relabelling is made by an isotopy step that it
underlies. -/
theorem isMadeBy_discMatching_isotopy
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s)
    (hk : s.kind = .isotopy) {L₀ : DiagramMatching μ.source μ.target}
    (hL₀ : L₀.IsMadeBy μ.step) {m : _root_.KhovanovRozansky.LinkMarking X}
    {m' : _root_.KhovanovRozansky.LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅}
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  have hkind := hμ.1
  rw [hk] at hkind
  cases step with
  | relabel M =>
    have hT := hL₀.isTotal
    have hF := hL₀.follows
    have zero : ∀ {α β : Type} (f : α ≃. β), (∀ a, (f a).isSome) →
        Nat.card {a // f a = none} = 0 := fun f hf =>
      Nat.card_eq_zero.2 (.inl ⟨fun a => Option.isSome_iff_ne_none.1 (hf _) a.2⟩)
    refine isMadeBy_discMatching_dress hμ h hL₀.2.2.1 hL₀.2.2.2.1
      (fun c => Option.isSome_iff_ne_none.1 (hT.crossings c))
      (fun c d hd => ((hT.mem_crossings.1 hd).symm.trans (Equiv.congr_fun hF.crossing c)))
      (fun v v' hv => ?_) fun N h₀ h₁ => ?_
    · obtain rfl := hT.mem_marks.1 hv
      rw [hF.toMark]
      generalize L₀.marking.toMark v = z
      rcases z with ⟨y, hy⟩ | f
      · trivial
      · exact .inl (loop_of_circle hμ rfl)
    · rw [hk]
      exact ⟨⟨h₀.1.trans (zero _ hT.crossings), h₀.2.1.trans (zero _ hT.arcs),
          h₀.2.2.trans (zero _ hT.marks)⟩, ⟨h₁.1.trans (zero _ hT.crossings_symm),
          h₁.2.1.trans (zero _ hT.arcs_symm), h₁.2.2.trans (zero _ hT.marks_symm)⟩⟩
  | move _ => exact Knot.MoveKind.noConfusion hkind
  | unmove _ => exact Knot.MoveKind.noConfusion hkind
  | birth _ => exact Knot.MoveKind.noConfusion hkind
  | death _ => exact Knot.MoveKind.noConfusion hkind
  | saddle _ _ => exact Knot.MoveKind.noConfusion hkind

end Canon.Bridge.KhovanovRozansky

end
