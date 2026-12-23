import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance

/-!
# Reversal commutes with maps of diagrams

A map of diagrams over finite pointed sets, such as restriction along a map of shapes, commutes
with reading families backwards, hence with the isomorphisms of levels and of cells.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.revFamily_push`
* `Canon.SymmetricMonoidalQuasicategory.revMoritaGamma_naturality`
* `HigherCat.Bridge.revMoritaCells_naturality`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplex

namespace SymmetricMonoidalQuasicategory

variable (S S' : SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

/-- The map of grid diagrams of a map of diagrams over finite pointed sets. -/
noncomputable abbrev gridDiagramMap (η : S.diagram ⟶ S'.diagram) (n : ℕ) :
    S.gridDiagram n ⟶ S'.gridDiagram n :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft SegalGamma.smash η))

variable {S S'} (σ : Fin (n + 1) → Bool) (η : S.diagram ⟶ S'.diagram) {p : SegalGamma}
  {v : MultiSimplex (n + 1)} {q : SimplexCategory}

/-- Reading backwards commutes with pushing along a map of diagrams. -/
theorem revFamily_push (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p)) :
    S'.revFamily σ (s.push ((gridDiagramMap S S' η n).app p)) =
      (S.revFamily σ s).push ((gridDiagramMap S S' η n).app p) :=
  NerveSection.ext (funext fun x ↦ funext fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality (SegalGamma.smash.map
      (X := (p, _)) (Y := (p, _)) (𝟙 p, (SegalGamma.revCells (σ ∘ Fin.castSucc)).app
        (NerveSection.chain (moritaProjection v q) y).right))) x).symm
      (s.app ((revDomain σ v q).app x y)))

/-- **Reversal commutes with maps of spaces of composite algebras.** -/
theorem revMoritaGamma_naturality (hσ : σ (Fin.last n) = false)
    (h : ∀ ⦃j : SegalGamma⦄ ⦃v : MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj j)),
        IsMoritaFamily (S.gridDiagram n) s →
          IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app j))) :
    Functor.whiskerLeft ((𝟭 SegalGamma).prod (reverse σ).op)
        (moritaSpaceMap (gridDiagramMap S S' η n) h) ≫ (S'.revMoritaGamma σ hσ).hom =
      (S.revMoritaGamma σ hσ).hom ≫ moritaSpaceMap (gridDiagramMap S S' η n) h :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (revFamily_push σ η s.1))

end SymmetricMonoidalQuasicategory

end Canon

namespace HigherCat.Bridge

variable {j N : ℕ}

/-- The map of cells of a map of `Γ`-spaces. -/
abbrev gammaCellsMap (j : ℕ) {A B : Canon.GammaSpace.{u} N} (g : A ⟶ B) :
    ofGammaSpace A ⋙ cellsFunctor j N ⟶ ofGammaSpace B ⋙ cellsFunctor j N :=
  Functor.whiskerRight (Functor.whiskerLeft toCanonGamma (Functor.curry.map g)) _

/-- The isomorphisms of cells read backwards are natural. -/
theorem revCellsIso_naturality {A B : Canon.GammaSpace.{u} N}
    {R : (𝟭 Canon.SegalGamma).prod (Canon.MultiSimplex.reverse (cellDirection j N)).op ⋙ A ≅ A}
    {R' : (𝟭 Canon.SegalGamma).prod (Canon.MultiSimplex.reverse (cellDirection j N)).op ⋙ B ≅ B}
    (g : A ⟶ B) (h : Functor.whiskerLeft _ g ≫ R'.hom = R.hom ≫ g) :
    Functor.whiskerRight (gammaCellsMap j g) reverseFirst ≫ (revCellsIso B R').hom =
      (revCellsIso A R).hom ≫ gammaCellsMap j g :=
  NatTrans.ext (funext fun m => NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    NatTrans.congr_app h
      (toCanonGamma.obj m, op ((cellIndexFunctor j N).obj (a.unop, b.unop))))))

variable {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ}

open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap revMoritaGamma_naturality)

/-- **Reading cells backwards commutes with maps of diagrams**, such as restriction along a map
of shapes. -/
theorem revMoritaCells_naturality (η : S.diagram ⟶ S'.diagram) (hj : j < n + 1)
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) s →
          Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p))) :
    Functor.whiskerRight (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))
        reverseFirst ≫ (revMoritaCells S' hj).hom =
      (revMoritaCells S hj).hom ≫
        gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h) :=
  revCellsIso_naturality _ (revMoritaGamma_naturality _ η _ h)

end HigherCat.Bridge
