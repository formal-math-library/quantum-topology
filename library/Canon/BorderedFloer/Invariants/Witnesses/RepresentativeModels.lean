/-
Modules that are the bordered invariants of no diagram.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.FloerTheory.BorderedExamples.RepresentativeModules

/-!
# Simple modules that no diagram has

Every generator of a diagram occupies `k` arcs, so the simple module at a set of pairs whose number
is not `k` is the module of no diagram, up to homotopy equivalence.

## Main results

* `BorderedFloer.RepresentativeModels.simpleModule_not_homotopyEquivalent`,
  `simpleStructure_not_homotopyEquivalent`.
-/

noncomputable section

namespace BorderedFloer.RepresentativeModels

open MatchedAlgebra AnalyticBorderedDiagram FurtherNotions

variable {k : ℕ} {Z : PointedMatchedCircle k} {s : Finset (Fin (2 * k))}

/-- **No diagram has the simple module at pairs that are not `k` in number.** -/
theorem simpleModule_not_homotopyEquivalent (hs : s.card ≠ k) (H : AnalyticBorderedDiagram Z)
    {J : H.StructureFamily} {M' : AInfinityModule (borderedDGA Z)} (hM' : H.IsTypeAModule J M') :
    ¬ (simpleModule Z s).IsHomotopyEquivalent M' := by
  rintro ⟨f, g, hf, -, ⟨h, -, -, hh⟩, -⟩
  obtain ⟨-, e, hidem, -⟩ := hM'
  have hf0 : f [] = 0 := by
    ext x y
    by_contra hne
    refine hs ?_
    rw [show s = H.occupied (e y) from (hf.balanced.nil x y hne).trans (hidem y)]
    exact CurveArcs.card_occupied _
  have hop : (simpleModule Z s).op [] = 0 := by
    ext
    rfl
  have e1 := DFunLike.congr_fun (congrFun (hh []) ()) ()
  rw [AInfinityModule.composite, splitSum_nil, hf0, zero_rowMul, AInfinityModule.boundary,
    splitSum_nil, splitSum_nil, hop, rowMul_zero, zero_rowMul, algebraTerms_nil, add_zero,
    add_zero, zero_sub, AInfinityModule.identity_nil, ZModModule.neg_eq_self] at e1
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans e1)

/-- **No diagram has the simple structure at pairs whose complement is not `k` in number.** -/
theorem simpleStructure_not_homotopyEquivalent (hs : s.card ≠ k) (H : AnalyticBorderedDiagram Z)
    {J : H.StructureFamily} {N' : TypeDStructure (borderedDGA Z.reverse)}
    (hN' : H.IsTypeDStructure J N') : ¬ (simpleStructure Z s).IsHomotopyEquivalent N' := by
  classical
  rintro ⟨f, g, hf, -, ⟨h, -, hh⟩, -⟩
  obtain ⟨-, e, hidem, -⟩ := hN'
  have hne : ∀ y, N'.idem y ≠ s := fun y hy => hs (by
    rw [← hy, hidem y, Finset.card_compl, CurveArcs.card_occupied, Fintype.card_fin]
    omega)
  have e1 : (∑ y, f () y * g y ()) - idempotent Z.reverse s =
      (∑ _y : Unit, (0 : MatchedAlgebra Z.reverse) * h () ()) +
        (∑ _y : Unit, h () () * 0) + differential (h () ()) :=
    congrFun (congrFun hh ()) ()
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at e1
  have e2 := congrArg (coeffHom s ∅) e1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun y _ => ?_] at e2
  · change 0 - (idempotent Z.reverse s).coeffAt s ∅ = (differential (h () ())).coeffAt s ∅ at e2
    rw [← mul_one (idempotent Z.reverse s), coeffAt_idempotent_mul, if_pos rfl, coeffAt_one,
      if_pos rfl, (coeffAt_empty _ s _ 1).2] at e2
    simp at e2
  · change (f () y * g y ()).coeffAt s ∅ = 0
    have h0 : (f () y).coeffAt s ∅ = 0 := by
      rw [← hf.1 () y]
      refine (coeffAt_mul_idempotent _ _ _ _).trans (if_neg ?_)
      rw [Finset.image_empty, Finset.sdiff_empty, Finset.image_empty, Finset.union_empty]
      exact fun e => hne y e.symm
    rw [(coeffAt_empty _ s _ _).1, h0, zero_mul]

end BorderedFloer.RepresentativeModels

end
