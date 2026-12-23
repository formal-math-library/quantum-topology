import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Existence

/-!
# Disc data of an object

A point of composite algebras over the one-point shape is an algebra, hence comes from an algebra
over little discs, and so has sections over folded grids, one straight and one negated.

## Main definitions

* `Canon.FoldGrid.pointOver`, `Canon.FoldGrid.pointAlgebra`
* `Canon.FoldGrid.DiscData`

## Main results

* `Canon.FoldGrid.exists_discData`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.FoldGrid

open MultiSimplex

/-- Every pair of simplices lies over the pair of points. -/
def pointOver : (MultiSimplex 2)ᵒᵖ ⥤ (Over (bindingPair 0 0))ᵒᵖ :=
  Functor.op
    { obj := fun k ↦ Over.mk (show k ⟶ bindingPair 0 0 from fun i ↦
        SimplexCategory.const (k i) (bindingPair 0 0 i) 0)
      map := fun g ↦ Over.homMk g (funext fun i ↦ SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j ↦
          (Fin.subsingleton_iff_le_one.2 (Nat.succ_le_succ
            (show (bindingPair 0 0 i).len ≤ 0 by fin_cases i <;> exact le_rfl))).elim _ _))) }

variable {S : SymmetricMonoidalQuasicategory.{u}}

/-- The algebra of a point over the one-point shape. -/
def pointAlgebra (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) :
    EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1)) :=
  ⟨(x.1.atVertex 0 0).pullback (nerveMap pointOver),
    fun e _ he ↦ x.2.1 0 0 (e ⋙ pointOver) (isStronglyCocartesian_forget_op _ _) he⟩

theorem atVertex_app_eq_pointAlgebra
    (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌)
    {m : SimplexCategoryᵒᵖ} (σ : ComposableArrows (Over (bindingPair 0 0))ᵒᵖ m.unop.len) :
    (x.1.atVertex 0 0).app (m := m) σ =
      (pointAlgebra x).1.app (m := m) (σ ⋙ (Over.forget (bindingPair 0 0)).op) := by
  refine eq_of_heq (NerveSection.app_heq (x.1.atVertex 0 0) ?_)
  have e : ∀ c : Over (bindingPair 0 0), Over.mk (show c.left ⟶ bindingPair 0 0 from fun i ↦
      SimplexCategory.const (c.left i) (bindingPair 0 0 i) 0) = c := fun c ↦ by
    refine Eq.trans (congrArg Over.mk ?_) (CostructuredArrow.eq_mk c).symm
    exact funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦
      (Fin.subsingleton_iff_le_one.2 (Nat.succ_le_succ
        (show (bindingPair 0 0 i).len ≤ 0 by fin_cases i <;> exact le_rfl))).elim _ _))
  have he : ∀ {c d c' d' : Over (bindingPair 0 0)} (f : c ⟶ d) (g : c' ⟶ d'), c = c' → d = d' →
      f.left ≍ g.left → f.op ≍ g.op := by
    rintro c d _ _ f g rfl rfl h
    exact heq_of_eq (congrArg Quiver.Hom.op (Over.OverMorphism.ext (eq_of_heq h)))
  exact CategoryTheory.Functor.hext (fun j ↦ congrArg op (e _).symm)
    fun i j h ↦ he (σ.map h).unop _ (e _).symm (e _).symm HEq.rfl

/-- An algebra over little discs restricting to the algebra of a point, with sections of it and
of its negation over folded grids. -/
structure DiscData (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) where
  /-- The algebra over little discs. -/
  disc : DiscAlgebra 2 S
  restrictsTo : disc.RestrictsTo (pointAlgebra x)
  /-- A choice of discs over folded grids. -/
  lift : CategoryTheory.nerve FoldGrid ⟶ (foldRule.part : SSet.{0})
  lift_base : lift ≫ foldRule.partBase = 𝟙 _
  /-- The section read through the discs. -/
  straight : NerveSection (nerveMap count) S.diagram
  straight_app : ∀ {m : SimplexCategoryᵒᵖ} (y : (CategoryTheory.nerve FoldGrid).obj m),
    straight.app y ≍ disc.toSection.app ((lift ≫ foldRule.partDiscs).app m y)
  straight_inert : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (straight.app (m := op ⦋1⦌) e))
  /-- The section read through the negated discs. -/
  negated : NerveSection (nerveMap count) S.diagram
  negated_app : ∀ {m : SimplexCategoryᵒᵖ} (y : (CategoryTheory.nerve FoldGrid).obj m),
    negated.app y ≍ (disc.moved (LinearIsometryEquiv.neg ℝ)).toSection.app
      ((lift ≫ foldRule.partDiscs).app m y)
  negated_inert : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (negated.app (m := op ⦋1⦌) e))

/-- **Every point over the one-point shape has disc data.** -/
theorem exists_discData
    (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) :
    Nonempty (DiscData x) := by
  obtain ⟨D, hD⟩ := EnAlgebra.exists_restrictsTo one_le_two (pointAlgebra x)
  obtain ⟨s, hs⟩ := foldRule.exists_lift (𝟙 (CategoryTheory.nerve FoldGrid))
  obtain ⟨F, hF⟩ := D.exists_ruleSection (R := foldRule) (𝟙 _) s hs
  obtain ⟨G, hG⟩ :=
    (D.moved (LinearIsometryEquiv.neg ℝ)).exists_ruleSection (R := foldRule) (𝟙 _) s hs
  exact ⟨⟨D, hD, s, hs, F, hF, D.isEquivalenceEdge_ruleSection s hs F hF, G, hG,
    (D.moved _).isEquivalenceEdge_ruleSection s hs G hG⟩⟩

end Canon.FoldGrid
