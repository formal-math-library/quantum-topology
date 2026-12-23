import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.KhovanovRozansky.MadeBy

/-!
# A dressed matching with all crossings matched is made by its step

If a matching beneath a dressed step matches every crossing to one related to it, its translation
is made by the step as soon as the places of matched marks follow the step and the numbers of what
is inside have the shape of the step.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_dress`.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching relabelMark Mark)
open LinkHomology (DressedStep)
open _root_.KhovanovRozansky (DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The place in the code of a mark of the translated code. -/
def markPlace (P : Σ P : Diagram.PD, P.Orientation) :
    Mark (P.1.toLinkDiagram P.2) → P.1.Dart ⊕ Fin P.1.loops :=
  Sum.map (fun y => P.1.slotDart P.2 y.1) id

variable {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- A dressed step joins the free circles that its step joins. -/
theorem loop_of_circle (hμ : μ.Underlies s) {f : Fin μ.source.numFreeCircles}
    {g : Fin μ.target.numFreeCircles} (h : μ.step.stepRel.circle f g) :
    s.loop (μ.pre.circle.symm f) (μ.post.circle g) :=
  (hμ.2.2.1 _ _).2 ⟨g, ⟨f, (μ.pre.circle.apply_symm_apply f).symm, h⟩, rfl⟩

/-- A dressed step joins only the free circles that its step joins. -/
theorem circle_of_loop (hμ : μ.Underlies s) {k : Fin X.1.loops} {l : Fin Y.1.loops}
    (h : s.loop k l) : ∃ g, μ.step.stepRel.circle (μ.pre.circle k) g ∧ μ.post.circle g = l := by
  obtain ⟨g, ⟨f, hf, hg⟩, hl⟩ := (hμ.2.2.1 k l).1 h
  obtain rfl : f = μ.pre.circle k := hf
  exact ⟨g, hg, hl.symm⟩

/-- A dressed matching with all crossings matched is made by the step beneath which it lies. -/
theorem isMadeBy_discMatching_dress (hμ : μ.Underlies s)
    {L₀ : DiagramMatching μ.source μ.target} {m : _root_.KhovanovRozansky.LinkMarking X}
    {m' : _root_.KhovanovRozansky.LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅}
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩)
    (hbd₀ : L₀.HasDistinctBoundary) (hbd₀' : L₀.symm.HasDistinctBoundary)
    (hall : ∀ c, L₀.crossings c ≠ none)
    (hrel : ∀ c d, d ∈ L₀.crossings c → μ.step.stepRel.crossing c d)
    (hplace₀ : ∀ v v', v' ∈ L₀.marks v → DiscMatching.LocationFollows s
      (markPlace X (relabelMark μ.pre.inverse (LinkMarking.toMark L₀.marking v)))
      (markPlace Y (relabelMark μ.post (LinkMarking.toMark L₀.marking' v'))))
    (hshape : ∀ M : DiscMatching X Y,
      M.HasInside (Nat.card {c // L₀.crossings c = none}) (Nat.card {j // L₀.arcs j = none})
          (Nat.card {v // L₀.marks v = none}) →
        M.symm.HasInside (Nat.card {c // L₀.crossings.symm c = none})
            (Nat.card {j // L₀.arcs.symm j = none}) (Nat.card {v // L₀.marks.symm v = none}) →
          M.HasShape s.kind) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  obtain ⟨c₀, a₀, k₀⟩ := DiagramMatching.card_dress μ.pre μ.post L₀
  obtain ⟨c₁, a₁, k₁⟩ := DiagramMatching.card_dress_symm μ.pre μ.post L₀
  have hbd := hbd₀.dress μ.pre μ.post L₀
  have hbd' := hbd₀'.dress_symm μ.pre μ.post L₀
  have hdart : ∀ c c', c' ∈ (DiagramMatching.dress μ.pre μ.post L₀).crossings c → ∀ k : Fin 4,
      s.dart (X.1.slotDart X.2 (c, k)) (Y.1.slotDart Y.2 (c', k)) := by
    intro c c' hc k
    obtain ⟨d, hd, he⟩ := (DiagramMatching.mem_crossings_dress μ.pre μ.post L₀ c c').1 hc
    exact (hμ.2.1 (c, k) (c', k)).2 ⟨⟨d, ⟨_, rfl, hrel _ _ hd⟩, he.symm⟩, rfl⟩
  have hplace : ∀ u u', u' ∈ (DiagramMatching.dress μ.pre μ.post L₀).marks u →
      DiscMatching.LocationFollows s
        (Sum.map (fun y => X.1.slotDart X.2 y.1) id
          (LinkMarking.toMark (DiagramMatching.dress μ.pre μ.post L₀).marking u))
        (Sum.map (fun y => Y.1.slotDart Y.2 y.1) id
          (LinkMarking.toMark (DiagramMatching.dress μ.pre μ.post L₀).marking' u')) := by
    intro u u' hu
    obtain ⟨v, rfl⟩ := (DiagramMatching.preRelabelling μ.pre L₀).mark.surjective u
    obtain ⟨v', rfl⟩ := (DiagramMatching.postRelabelling μ.post L₀).mark.surjective u'
    rw [DiagramMatching.toMark_preRelabelling, DiagramMatching.toMark_postRelabelling]
    exact hplace₀ v v' ((DiagramMatching.mem_marks_dress μ.pre μ.post L₀ v v').1 hu)
  have htri : ∀ c, (DiagramMatching.dress μ.pre μ.post L₀).crossings c ≠ none := fun c hc =>
    hall _ ((DiagramMatching.dress_crossings_eq_none μ.pre μ.post L₀ c).1 hc)
  rw [h] at c₀ a₀ k₀ c₁ a₁ k₁ hbd hbd' hdart hplace htri
  refine isMadeBy_discMatching rfl hbd hbd' hdart hplace
    (fun d hd => absurd hd (htri d.1))
    (hshape _ (hasInside_discMatching_iff.2 ⟨c₀, a₀, k₀⟩) ?_)
  exact (congrArg (fun L : DiscMatching Y X => L.HasInside _ _ _)
    (symm_discMatching (σ := σ) (τ := τ) (α := α))).mpr
      (hasInside_discMatching_iff.2 ⟨c₁, a₁, k₁⟩)

end Canon.Bridge.KhovanovRozansky

end
