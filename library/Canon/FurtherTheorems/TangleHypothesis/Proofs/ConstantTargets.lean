import Canon.FurtherTheorems.TangleHypothesis.Proofs.InvertibleEdges

/-!
# Exponentials of spaces in which all edges are invertible

When all edges of a complete multi-simplicial space in one direction are invertible, so are those of
its exponentials.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_direction_diagramExp`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {N : ℕ} {i : Fin N}

/-- From a direction at an index which vanishes there to that index. -/
def directionToIndex {l : MultiSimplex N} (hl : l i = ⦋0⦌) :
    directionFunctor i l ⟶ (Functor.const SimplexCategory).obj l where
  app a j := if h : j = i then SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (h ▸ hl.symm)
    else eqToHom (directionFunctor_obj_of_ne h a)
  naturality a b g := funext fun j => by
    change (directionFunctor i l).map g j ≫ dite _ _ _ = dite _ _ _ ≫ 𝟙 (l j)
    by_cases h : j = i
    · have : ∀ {a b : SimplexCategory}, b = ⦋0⦌ → ∀ f g : a ⟶ b, f = g := by
        rintro a _ rfl f g
        exact Subsingleton.elim f g
      exact this (h ▸ hl) _ _
    · rw [dif_neg h, dif_neg h, directionFunctor_map_of_ne h]
      simp

/-- The power by an index which vanishes in a direction is, in that direction, the space at that
index. -/
def evalDirection (E : MultiSimplicialSpace.{0} N) {l : MultiSimplex N} (hl : l i = ⦋0⦌) :
    expAlong (directionFunctor i (HigherCat.zeroIndex N)).op (mapSpace.corep (op l)) E ⟶
      E.direction i l :=
  jointEvalAlong E (s' := (directionFunctor i l).op)
    { app := fun x => ((directionToIndex hl).app x.unop).op
      naturality := fun _ _ g => congrArg Quiver.Hom.op
        ((directionToIndex hl).naturality g.unop).symm }
    (NatTrans.op (directionHom i (HigherCat.toZero l)))

/-- Nothing is lost. -/
theorem isIso_evalDirection (E : MultiSimplicialSpace.{0} N) {l : MultiSimplex N}
    (hl : l i = ⦋0⦌) : IsIso (evalDirection E hl) := by
  have : ∀ x, IsIso ((evalDirection E hl).app x) := fun x =>
    isIso_jointEval E _ _ (bijective_of_vanishing ((directionToIndex hl).app x.unop)
      ((directionHom i (HigherCat.toZero l)).app x.unop) fun j => by
        by_cases h : j = i
        · subst h
          refine Or.inr ⟨?_, hl⟩
          rw [directionHom_app_self]
          infer_instance
        · refine Or.inl ⟨?_, directionFunctor_obj_of_ne h _⟩
          change IsIso (dite _ _ _)
          rw [dif_neg h]
          infer_instance)
  exact NatIso.isIso_of_isIso_app _

/-- When all edges of a simplicial space are invertible, so are those of an isomorphic one. -/
theorem isInvertibleEdge_of_hom_isIso {L L' : SimplicialSpace.{0}} (Φ : L ⟶ L') [IsIso Φ]
    (h : ∀ f, L.IsInvertibleEdge f) (f : (L' _⦋1⦌) _⦋0⦌) : L'.IsInvertibleEdge f := by
  have := isInvertibleEdge_map Φ (h (((inv Φ).app _).app (op ⦋0⦌) f))
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.inv_hom_id] at this

variable {Z : MultiSimplicialSpace.{0} N}

/-- **Edges of exponentials are invertible when all edges of the space are**, in a direction in
which the exponentials are complete. -/
theorem isInvertibleEdge_direction_diagramExp (hZ : IsInjectivelyFibrant Z)
    (hC : ∀ (W : MultiSimplicialSpace.{0} N) l,
      (MultiSimplicialSpace.direction (diagramExp W Z) i l).IsCompleteSegalSpace)
    (h : ∀ l f, (Z.direction i l).IsInvertibleEdge f) (A : MultiSimplicialSpace.{0} N)
    (k : MultiSimplex N) (f) :
    (MultiSimplicialSpace.direction (diagramExp A Z) i k).IsInvertibleEdge f := by
  let s := (directionFunctor i (HigherCat.zeroIndex N)).op
  have h₁ : ∀ (A : MultiSimplicialSpace.{0} N) f, (expAlong s A Z).IsInvertibleEdge f :=
    fun A f => by
      refine isInvertibleEdge_diagramExp s hZ (fun p => hC _ _) f fun p x => ?_
      induction p using Opposite.rec with | _ l
      refine isInvertibleEdge_corep i l hZ _ (hC _ _).toIsSegalSpace _ fun v => ?_
      have := isIso_evalDirection Z (Function.update_self i ⦋0⦌ l)
      exact isInvertibleEdge_of_hom_isIso (inv (evalDirection Z (Function.update_self i ⦋0⦌ l)))
        (h _) _
  revert f
  rw [← direction_update (diagramExp A Z) i k ⦋0⦌]
  let hk := Function.update_self i (⦋0⦌ : SimplexCategory) k
  have := isIso_evalDirection (diagramExp A Z) hk
  refine isInvertibleEdge_of_hom_isIso (evalDirection (diagramExp A Z) hk) ?_
  have : IsIso (Functor.whiskerLeft s
    (ihomCurryIso A (mapSpace.corep (op (Function.update k i ⦋0⦌))) Z).hom) := inferInstance
  exact isInvertibleEdge_of_hom_isIso (L := expAlong s (A ⊗ _) Z) (Functor.whiskerLeft s
    (ihomCurryIso A (mapSpace.corep (op (Function.update k i ⦋0⦌))) Z).hom) (h₁ _)

end FurtherTheorems.TangleHypothesis
