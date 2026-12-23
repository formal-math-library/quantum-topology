import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardCorrespondences
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps
import Canon.Lemmas.InfinityCat.SpanDiagram.EdgeFactorisation
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion

/-!
# The modules of forward correspondences on semi-inert maps

The module of the correspondence of a chain of tuples is, on the nerve of the semi-inert maps out
of the positions along the chain, the forward correspondences of the pushed tuples: one strict
functor to tuples, followed by the forward correspondences.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.largeTupleChains`: the chains of tuples of a functor to tuples.
* `FieldTheoryResults.SurfaceTFT.pushedTuples`: the tuples pushed along the semi-inert maps over a chain.
* `FieldTheoryResults.SurfaceTFT.toNerve_toModules_forward`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.spanDiagramsOver InfinityCat.PointedTuple

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)

/-- The chains of tuples of the chains of a category under a functor to tuples. -/
def largeTupleChains {A : Type (u + 1)} [Category.{0} A] (K : A ⥤ PointedTuple C) :
    nerve A ⟶ nerve (PointedTuple C) where
  app n := ↾fun a => (a : ComposableArrows A n.unop.len) ⋙ K
  naturality _ _ _ := rfl

section Pushed

variable {n : ℕ} (G : ComposableArrows (PointedTuple C) n) (σ : ComposableArrows FinPtd.{u + 1} n)
  (hσ : G ⋙ toFinPtd = σ)

/-- The semi-inert maps over a chain, at their positions in the chain. -/
def chainPosition : SemiInertOver σ ⥤ Fin (n + 1) :=
  ObjectProperty.ι _ ⋙ Comma.fst σ (𝟭 FinPtd.{u + 1})

include hσ in
/-- The semi-inert maps out of the positions along a chain of tuples are natural. -/
theorem positionArrow_naturality {a b : SemiInertOver σ} (φ : a ⟶ b) :
    (eqToHom (Functor.congr_obj hσ a.obj.left) ≫ a.obj.hom) ≫ φ.hom.right =
      (G.map φ.hom.left).index ≫ eqToHom (Functor.congr_obj hσ b.obj.left) ≫ b.obj.hom := by
  subst hσ
  simp only [eqToHom_refl, Category.id_comp]
  exact φ.hom.w.symm

/-- The tuples of a chain pushed along the semi-inert maps out of their positions. -/
def pushedTuples : SemiInertOver σ ⥤ PointedTuple C :=
  insertDiagram hone (chainPosition σ ⋙ G)
    (ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u + 1}))
    (fun a => eqToHom (Functor.congr_obj hσ a.obj.left) ≫ a.obj.hom)
    (fun a => a.property.eqToHom_comp _) (fun φ => positionArrow_naturality G σ hσ φ)

end Pushed

variable {F : PointedTuple C ⥤ SSet.{u}} (hF : ∀ X, Quasicategory (F.obj X))
  {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))
  (hfor : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))
  {n : ℕ} (G : ComposableArrows (PointedTuple C) n) {σ : ComposableArrows FinPtd.{u + 1} n}
  (hσ : G ⋙ toFinPtd = σ)

include hσ in
/-- The chain of the module of a forward correspondence is that of the positions. -/
theorem chain_toModules_forward :
    ((toModules hone hunits hadm Φ hΦ hinert hsec).app _
      (forward hfor (n := ⦋n⦌) G)).1.chain = SSet.yonedaEquiv.symm σ :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hσ)

/-- **The module of a forward correspondence on the semi-inert maps over its chain is given by
the forward correspondences of the pushed tuples.** -/
theorem toNerve_toModules_forward
    (he : ((toModules hone hunits hadm Φ hΦ hinert hsec).app _
      (forward hfor (n := ⦋n⦌) G)).1.chain = SSet.yonedaEquiv.symm σ) :
    CommutativeModuleSimplex.toNerve
        ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ (forward hfor (n := ⦋n⦌) G)).1 he =
      largeTupleChains (pushedTuples hone G σ hσ) ≫ forwardCorrespondences hF ≫ Φ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_
  refine congrArg (Φ.app m) (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
  · rfl
  · rfl

end FieldTheoryResults.SurfaceTFT

end
