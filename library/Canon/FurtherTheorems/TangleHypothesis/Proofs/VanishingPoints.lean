import Canon.FurtherTheorems.TangleHypothesis.Proofs.SplitIndex

/-!
# Edges of exponentials are detected at the points of vanishing index

Let `A` be a multi-simplicial space which is degenerate in the directions above a vanishing index.
An edge, in the direction `i`, of an exponential by `A` is invertible as soon as its restrictions
are to the points of `A` whose indices vanish from the direction `i` on.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_of_vanishing`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace (directionFunctor zeroAbove toZeroAbove)

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Restriction along a composite. -/
theorem expAlongMap_comp {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}}
    (s : SimplexCategoryᵒᵖ ⥤ J) {A₀ A₁ A₂ : J ⥤ SSet.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) :
    expAlongMap s (a ≫ b) Z = expAlongMap s b Z ≫ expAlongMap s a Z := by
  rw [expAlongMap, MonoidalClosed.pre_map]
  rfl

variable {N : ℕ} {i : Fin N} {k : MultiSimplex N}

/-- An edge of the exponential by a diagram that is degenerate above a vanishing index in a
direction is invertible when its restrictions to the points are whose indices vanish from that
direction on. -/
theorem isInvertibleEdge_of_vanishing {Z : MultiSimplicialSpace.{0} N}
    (hZ : IsInjectivelyFibrant Z)
    (hC : ∀ W, (MultiSimplicialSpace.direction (diagramExp W Z) i k).IsCompleteSegalSpace)
    {A : MultiSimplicialSpace.{0} N}
    (hA : ∀ l : MultiSimplex N, l i = ⦋0⦌ →
      Function.Surjective (SSet.mapπ₀ (A.map (toZeroAbove i l).op)))
    (f : ((expAlong (directionFunctor i k).op A Z) _⦋1⦌) _⦋0⦌)
    (h : ∀ l : MultiSimplex N, (∀ j, i ≤ j → l j = ⦋0⦌) → ∀ x : mapSpace.corep (op l) ⟶ A,
      (expAlong (directionFunctor i k).op (mapSpace.corep (op l)) Z).IsInvertibleEdge
        (((expAlongMap (directionFunctor i k).op x Z).app _).app (op ⦋0⦌) f)) :
    (expAlong (directionFunctor i k).op A Z).IsInvertibleEdge f := by
  let s := (directionFunctor i k).op
  refine isInvertibleEdge_diagramExp s hZ (fun p => hC _) f fun p x => ?_
  induction p using Opposite.rec with | _ l
  refine isInvertibleEdge_corep i l hZ k (hC _).toIsSegalSpace _ fun v => ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (expAlongMap_comp (Z := Z) s (mapSpace.corepMap (vertexIndex i l v).op) x) (op ⦋1⦌)) (op ⦋0⦌)) f
  refine (congrArg (SimplicialSpace.IsInvertibleEdge _) e).mp ?_
  generalize mapSpace.corepMap (vertexIndex i l v).op ≫ x = x'
  have hl : Function.update l i ⦋0⦌ i = ⦋0⦌ := Function.update_self _ _ _
  generalize Function.update l i ⦋0⦌ = l' at x' hl ⊢
  obtain ⟨c, hc⟩ := hA l' hl (SSet.π₀.mk ((x'.app _).app (op ⦋0⦌) (𝟙 _)))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨x₀, hx₀⟩ := ofHom_surjective
    ((mapSpace.evalCorep (op (zeroAbove i l')) A).inv.app (op ⦋0⦌) y)
  have hy : (x₀.app _).app (op ⦋0⦌) (𝟙 (op (zeroAbove i l'))) = y :=
    (congrArg ((mapSpace.evalCorep (op (zeroAbove i l')) A).hom.app (op ⦋0⦌)) hx₀).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (mapSpace.evalCorep (op (zeroAbove i l')) A).inv_hom_id (op ⦋0⦌)) y)
  refine isInvertibleEdge_expAlongMap_congr s f
    (x' := mapSpace.corepMap (toZeroAbove i l').op ≫ x₀) ?_ ?_
  · refine hc.symm.trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
    rw [← hy]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (x₀.naturality (toZeroAbove i l').op)
      (op ⦋0⦌)) (𝟙 (op (zeroAbove i l')))).symm.trans ?_
    exact congrArg ((x₀.app _).app (op ⦋0⦌))
      ((Category.id_comp (toZeroAbove i l').op).trans (Category.comp_id (toZeroAbove i l').op).symm)
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (expAlongMap_comp (Z := Z) s (mapSpace.corepMap (toZeroAbove i l').op) x₀) (op ⦋1⦌))
        (op ⦋0⦌)) f
    refine (congrArg (SimplicialSpace.IsInvertibleEdge _) e).mpr ?_
    refine isInvertibleEdge_map (expAlongMap s (mapSpace.corepMap (toZeroAbove i l').op) Z)
      (h (zeroAbove i l') (fun j hj => ?_) x₀)
    change ite _ _ _ = _
    split_ifs with hij
    · rfl
    · rw [show j = i from le_antisymm (not_lt.1 hij) hj, hl]

end FurtherTheorems.TangleHypothesis
