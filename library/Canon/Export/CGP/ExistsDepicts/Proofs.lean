/-
Planar diagrams of a framed link and a ribbon graph.
-/
import Canon.Export.CGP.ExistsDepicts.Statements
import Canon.Bridge.Proofs.Export.CGP.MarkExpression
import Canon.Bridge.Proofs.Export.CGP.MarkedIsotopy
import Canon.Bridge.Proofs.Export.CGP.RibbonExpression
import Canon.Lemmas.Export.CGP.WithLoops

/-!
# Planar diagrams exist

The union of the graph and the link, coloured by the numbers of its ribbons and coupons, deforms
into the drawing of an expression in these numbers.  Read in the colours, the expression is a
planar diagram, and the numbers of the components mark its surgery components.

## Main results

* `Export.exists_depicts_proved`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

namespace Export

open MarkTable

/-- **Planar diagrams exist.**

Route: the usual proof puts the pair in general position and projects it.  Here the union of the
graph and the link (`Export.exists_isWithLoops`) is recoloured by the numbers of its ribbons and
coupons in the ribbon category of rows of marks (`Export.MarkRow`), where
`Export.exists_expression_isDeformableTo_of_ribbon`, resting on the older theorem
`Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing`, deforms it into the drawing of an
expression.  The deformation carries marks to marks (`Export.MarkTable.eqvGen_isMarkedStep`) and
the expression is read back in the colours (`Export.MarkTable.exists_map`), so `C` needs no
braiding and the colours `c i` may repeat. -/
theorem exists_depicts_proved {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hdisj : IsDisjointFrom G L)
    (c : Fin n → C) :
    ∃ (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
      (κ : Fin n → Fin D.graph.ribbons), Depicts E D κ G L c := by
  obtain ⟨Λ, m, hΛ⟩ := exists_isWithLoops G L hdisj c
  let M := recolourClosed Λ (marks Λ.graph)
  have hM : IsMarked M.colouring := ⟨fun r => ⟨r, rfl⟩, fun k => ⟨k, rfl⟩⟩
  have hfig : (lift Λ.colouring M hM).figure = Λ.figure :=
    Prod.ext rfl (congrArg range (funext fun k =>
      Prod.ext rfl ((arrow_colouring hM k).trans (arrow_eq rfl))))
  have hmM : HasMarks M (pt ∘ m) := fun i => ⟨m i, (hΛ.2.1 i).1, fun ρ =>
    ⟨fun e => congrArg Prod.fst (List.cons.inj (congrArg MarkRow.ends e)).1, fun e => e ▸ rfl⟩⟩
  obtain ⟨EM, DM, hfigM, hdef⟩ := exists_expression_isDeformableTo_of_ribbon M
  have hDM : IsMarked DM.colouring := (isMarked_iff_of_isDeformableTo hdef).2 hM
  have hmD : HasMarks DM (pt ∘ m) := (hasMarks_iff_of_isDeformableTo hdef).2 hmM
  obtain ⟨E, hE⟩ := exists_map (K := Λ.colouring) EM
    (by
      rintro V hV
      rw [← hfigM] at hV
      obtain ⟨z, ⟨r, s, -, a, -, b, -, e, rfl⟩, rfl⟩ := hV
      exact hDM.1 r)
    (by
      rintro w hw
      rw [← hfigM] at hw
      obtain ⟨k, rfl⟩ := hw
      exact hDM.2 k)
  choose κ hann hκ using hmD
  refine ⟨E, lift Λ.colouring DM hDM, κ, ?_, fun i j e => hΛ.1 ?_, hann, Λ, m, hΛ, ?_⟩
  · rw [figure_lift, hfigM]
    exact hE.symm
  · exact congrArg Prod.fst (List.cons.inj (congrArg MarkRow.ends
      (((hκ i _).2 rfl).symm.trans ((congrArg _ e).trans ((hκ j _).2 rfl))))).1
  · exact .trans _ ⟨lift Λ.colouring M hM, m⟩ _ (.rel _ _ (Or.inl ⟨hfig.symm, fun i => rfl⟩))
      (eqvGen_isMarkedStep hdef.symm hM hDM hmM m κ (fun i => rfl)
        fun i => (hκ i _).2 rfl)

end Export
