import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingLink
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural

/-!
# The trailing link is natural in the ambient

A map of diagrams over finite pointed sets, such as restriction along a map of shapes, induces one
of the diagrams of algebras of a shape, and joining and spreading over trailing zeros commute with
them.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.ambientShapeMap`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.trailingLink_naturality`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable {S S' : SymmetricMonoidalQuasicategory.{u}} (β : S.diagram ⟶ S'.diagram) {k r : ℕ}
  {j : SegalGamma}

/-- A map of ambient diagrams, on the algebras of a shape. -/
noncomputable def ambientShapeMap {X : SSet.{0}} (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) :
    (S.shapeAlgebras p).diagram ⟶ (S'.shapeAlgebras p).diagram where
  app j := invertingMap (inertEdges p) ((gridDiagramMap S S' β r).app j)
  naturality _ _ f := ((invertingMap_comp _ _ _).symm.trans ((congrArg (invertingMap _)
    ((gridDiagramMap S S' β r).naturality f)).trans (invertingMap_comp _ _ _)))

/-- Joining commutes with maps of ambient diagrams. -/
theorem joinSection_push_ambient {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) :
    S'.joinSection (s.push ((gridDiagramMap (S.shapeAlgebras p) (S'.shapeAlgebras p)
        (ambientShapeMap β p) k).app j)) =
      (S.joinSection s).push ((gridDiagramMap S S' β (k + r)).app j) :=
  NerveSection.ext (funext fun m ↦ funext fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality
      ((SegalGamma.gridSplitIso k r).inv.app (j, (chain (pairMap q p) z).right))) m)
        ((NerveSection.unpack (F := gridsAt k j ⋙ S.gridDiagram r) (E := inertEdges p) s).app
          z)).symm)

variable {w : MultiSimplex (k + r)} {a : MultiSimplex k} {z : MultiSimplex r}
  {ea : (outerProj k r).obj w = a} {ez : (innerProj k r).obj w = z} {P P₀ : SSet.{0}}
  {ε : P ⟶ P₀}

/-- Spreading commutes with maps of ambient diagrams. -/
theorem spreadFamily_push_ambient
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j)) :
    S'.spreadFamily ea ez ε (s.push ((gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
        (ambientShapeMap β (nerveMap (Over.forget z).op)) k).app j)) =
      (S.spreadFamily ea ez ε s).push ((gridDiagramMap S S' β (k + r)).app j) := by
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
  let η := (joinSplitHom k r).app ((Over.forget w).op.obj
    (show ComposableArrows (Over w)ᵒᵖ m.unop.len from x.1).right)
  let F' := (S'.gridDiagram (k + r)).obj j
  let y := (twoBlockMap ea ez ε).app m x
  let s' := s.push ((gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
    (ambientShapeMap β (nerveMap (Over.forget z).op)) k).app j)
  have h₁ : (S'.joinSection s').app y =
      ((S.joinSection s).push ((gridDiagramMap S S' β (k + r)).app j)).app y :=
    congrArg (fun R : NerveSection _ F' ↦ R.app y) (joinSection_push_ambient β s)
  have h₂ : (F'.map η).app m
      (((S.joinSection s).push ((gridDiagramMap S S' β (k + r)).app j)).app y) =
      ((S.spreadFamily ea ez ε s).push ((gridDiagramMap S S' β (k + r)).app j)).app x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((gridDiagramMap S S' β (k + r)).app j).naturality η) m) ((S.joinSection s).app y)).symm
  exact (S'.spreadFamily_app ea ez ε s' x).trans ((congrArg ((F'.map η).app m) h₁).trans h₂)

variable (k r) (hk : 1 ≤ k) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))
  (hgood' : HasGoodEnRelativeTensorProducts (S'.underlyingEn 1))
  (h : ∀ ⦃j : SegalGamma⦄ ⦃v : MultiSimplex (k + r + 1)⦄ ⦃q : SimplexCategory⦄
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram (k + r)).obj j)),
    IsMoritaFamily (S.gridDiagram (k + r)) s →
      IsMoritaFamily (S'.gridDiagram (k + r)) (s.push ((gridDiagramMap S S' β (k + r)).app j)))

include hk hgood hgood' h in
/-- A map of ambients keeping families of composite algebras keeps those of algebras of the
trailing shape. -/
theorem isMoritaFamily_push_ambientShapeMap ⦃j : SegalGamma⦄ ⦃v : MultiSimplex (k + 1)⦄
    ⦃q : SimplexCategory⦄ (s : NerveSection (moritaProjection v q)
      (((S.shapeAlgebras (trailingShape r)).gridDiagram k).obj j))
    (hs : IsMoritaFamily ((S.shapeAlgebras (trailingShape r)).gridDiagram k) s) :
    IsMoritaFamily ((S'.shapeAlgebras (trailingShape r)).gridDiagram k) (s.push
      ((gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
        (ambientShapeMap β (trailingShape r)) k).app j)) :=
  (S'.isMoritaFamily_trailingFamily_iff k r hk hgood' _).1
    (Eq.mpr (congrArg (IsMoritaFamily _) (spreadFamily_push_ambient β s))
      (h _ ((S.isMoritaFamily_trailingFamily_iff k r hk hgood s).2 hs)))

/-- **The trailing link is natural in maps of ambient diagrams.** -/
theorem trailingLink_naturality :
    moritaSpaceMap (gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
        (ambientShapeMap β (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap β k r hk hgood hgood' h) ≫ (S'.trailingLink k r hk hgood').hom =
      (S.trailingLink k r hk hgood).hom ≫ Functor.whiskerLeft _
        (moritaSpaceMap (gridDiagramMap S S' β (k + r)) h) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (spreadFamily_push_ambient β s.1))

end SymmetricMonoidalQuasicategory

end Canon
