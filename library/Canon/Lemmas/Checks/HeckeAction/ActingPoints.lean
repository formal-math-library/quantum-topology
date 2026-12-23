import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart

/-!
# The colours that act on the module

The colours of a tuple of the operad of Hecke actions, beside the marked point that stands for the
module: a colour that acts goes to the marked point.

## Main definitions

* `LanglandsStatement.ConstantAction.actingPoints`
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- The colours of the factorisation part, with the module as the marked point: a colour that acts
goes to the marked point. -/
def actingPoints : HeckeActionOperad.{w} ⥤ MarkedFin.{w} Unit where
  obj X := MarkedFin.of X.points.index.card
  map {X Y} f := fun a : Fin X.points.index.card =>
    if (f.act a).isSome then MarkedPos.marked () else (f.points.index a).map Sum.inr
  map_id X := by
    funext a
    exact if_neg Bool.false_ne_true
  map_comp {X Y Z} f g := by
    funext (a : Fin X.points.index.card)
    change (if (compAct f g a).isSome then MarkedPos.marked () else
      ((f.points.index a).bind g.points.index).map Sum.inr) =
        MarkedPos.bind (if (f.act a).isSome then MarkedPos.marked () else
          (f.points.index a).map Sum.inr) _
    by_cases hf : (f.act a).isSome
    · rw [if_pos hf, if_pos ((isSome_compAct f g a).2 (Or.inl hf))]
      rfl
    · rw [if_neg hf]
      rcases hb : f.points.index a with _ | b
      · rw [if_neg]
        · rfl
        intro hc
        rcases (isSome_compAct f g a).1 hc with h | ⟨b, hb', -⟩
        · exact hf h
        · cases hb.symm.trans hb'
      · change _ = if (g.act b).isSome then MarkedPos.marked () else (g.points.index b).map Sum.inr
        by_cases hg : (g.act b).isSome
        · rw [if_pos hg, if_pos ((isSome_compAct f g a).2 (Or.inr ⟨b, hb, hg⟩))]
        · rw [if_neg hg, if_neg]
          · rfl
          intro hc
          rcases (isSome_compAct f g a).1 hc with h | ⟨b', hb', h⟩
          · exact hf h
          · obtain rfl := Option.some_injective _ (hb'.symm.trans hb)
            exact hg h

/-- Forgetting the module, these are the positions of the factorisation part. -/
theorem actingPoints_collapse : actingPoints.{w} ⋙ MarkedFin.collapse =
    algebraPart ⋙ FactorisationOperad.toFinPtd := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  funext (a : Fin X.points.index.card)
  change MarkedPos.elem? (if (f.act a).isSome then MarkedPos.marked () else
    (f.points.index a).map Sum.inr) = f.points.index a
  split
  · rename_i h
    exact (f.index_of_act a h).symm
  · rcases f.points.index a with _ | b <;> rfl

end LanglandsStatement.ConstantAction

end
