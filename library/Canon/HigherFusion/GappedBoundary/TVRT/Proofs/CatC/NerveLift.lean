/-
Maps to the spaces of diagrams of categories of a larger universe.
-/
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cells

/-!
# Nerves of diagrams of categories in two universes

Functors from the categories of a small diagram to those of a diagram of the next universe, strictly
natural in the index, give a map from the lifted space of the one to the space of the other.

## Main definitions

* `FurtherProofs.CatC.coreNerveLift`: the map given by one functor.
* `FurtherProofs.CatC.nerveLift`: the map given by a natural family of functors.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}
  {Q' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}} (J : ∀ p, Q.obj p ⥤ Q'.obj p)

/-- A functor between categories of two universes, on the nerves of the groupoids of chains. -/
def coreNerveLift {A : Cat.{0, 0}} {B : Cat.{1, 1}} (F : A ⥤ B) (a : SimplexCategoryᵒᵖ) :
    SSet.uliftFunctor.{1, 0}.obj (coreNerve.{0}.obj (A, a)) ⟶ coreNerve.{1}.obj (B, a) where
  app l := ↾fun s => (show ComposableArrows (Core (ComposableArrows A a.unop.len)) l.unop.len
    from s.down) ⋙ (F.mapComposableArrows a.unop.len).core
  naturality _ _ _ := rfl

theorem coreNerveLift_naturality {A A' : Cat.{0, 0}} {B B' : Cat.{1, 1}} {F : A ⥤ B}
    {F' : A' ⥤ B'} {f : A ⟶ A'} {g : B ⟶ B'} (h : f.toFunctor ⋙ F' = F ⋙ g.toFunctor)
    {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') :
    SSet.uliftFunctor.{1, 0}.map (coreNerve.{0}.map (X := (A, a)) (Y := (A', a')) (f, θ)) ≫
        coreNerveLift F' a' =
      coreNerveLift F a ≫ coreNerve.{1}.map (X := (B, a)) (Y := (B', a')) (g, θ) := by
  ext l s
  exact congrArg (fun G : A ⥤ B' => (show ComposableArrows (Core (ComposableArrows A a.unop.len))
    l.unop.len from s.down) ⋙ ((Functor.whiskeringLeft _ _ _).obj
      (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ G.mapComposableArrows a'.unop.len).core) h

variable (hJ : ∀ {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p'),
  (Q.map f).toFunctor ⋙ J p' = J p ⋙ (Q'.map f).toFunctor)

/-- The map of spaces given by functors to the categories of a diagram of a larger universe. -/
def nerveLift : CobordismLurie.liftGamma.{1} (Functor.curry.obj Q ⋙ columnNerve) ⟶
    nerveGamma Q' where
  app m :=
    { app := fun K => coreNerveLift (J (m, op (K.unop 0))) (op (K.unop 1))
      naturality := fun {K K'} θ => by
        have h := coreNerveLift_naturality
          (hJ ((𝟙 m, (θ.unop 0).op) : (m, op (K.unop 0)) ⟶ (m, op (K'.unop 0))))
          ((θ.unop 1).op : op (K.unop 1) ⟶ op (K'.unop 1))
        exact h }
  naturality m m' f := NatTrans.ext (funext fun K => by
    have h := coreNerveLift_naturality
      (hJ ((f, 𝟙 _) : (m, op (K.unop 0)) ⟶ (m', op (K.unop 0)))) (𝟙 (op (K.unop 1)))
    exact h)

end FurtherProofs.CatC
