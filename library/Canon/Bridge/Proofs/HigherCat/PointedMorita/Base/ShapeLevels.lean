import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeGlue
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryLevels

/-!
# Composite algebras of a shape as levels

The space of composite algebras at `⟨1⟩` of algebras of a shape is the uple space of levels of its
diagram of grids, and restriction along maps of shapes is the map of levels it induces.

## Main definitions

* `HigherCat.Bridge.levelsPush`, `HigherCat.Bridge.shapeLevels`
* `HigherCat.Bridge.shapeSpaceLevelsIso`

## Main results

* `HigherCat.Bridge.shapeSpaceMap_comp_shapeSpaceLevelsIso`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel moritaFamilyIso)

namespace HigherCat.Bridge

section

variable {n : ℕ} {F G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The map of levels of a map of diagrams keeping stably composite levels. -/
noncomputable def levelsPush (β : F ⟶ G)
    (hP : ∀ ⦃v : MultiSimplex (n + 1)⦄ (t : NerveSection (baseProjection v) F),
      IsStablyCompositeLevel t → IsStablyCompositeLevel (t.push β)) :
    levelsSpace F ⟶ levelsSpace G where
  app v := NerveSection.pushFamily β (hP (v := v.unop))
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (n : ℕ) {ρ : ℕ} {X : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)

/-- The diagram of grids at `⟨1⟩` of algebras of a shape. -/
noncomputable abbrev shapeDiagram : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  ((S.shapeAlgebras p).gridDiagram n).obj (Canon.SegalGamma.mk 1)

/-- The levels of algebras of a shape at `⟨1⟩`. -/
noncomputable abbrev shapeLevels : NUpleSimplicialSpace.{u} (n + 1) :=
  levelsSpace (shapeDiagram S n p)

/-- The composite algebras of a shape at `⟨1⟩` are its levels. -/
noncomputable def shapeSpaceLevelsIso : shapeSpace S n p ≅ shapeLevels S n p :=
  NatIso.ofComponents
    (fun v => moritaFamilyIso (S.hasStableFamilies_shapeAlgebras hgood hn _) v.unop)
    fun {v v'} g => by
      refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
      refine NerveSection.ext (funext fun m => funext fun x => ?_)
      show ((((S.shapeAlgebras p).gridDiagram n).map (𝟙 _)).app _).app m (s.1.app _) = _
      rw [CategoryTheory.Functor.map_id]
      refine eq_of_heq (NerveSection.app_heq s.1 (Prod.ext rfl (Prod.ext rfl ?_)))
      exact SSet.stdSimplex.objEquiv.injective
        (Category.comp_id (SSet.stdSimplex.objEquiv x.2))

include hgood hn in
/-- Restriction along a map of shapes keeps stably composite levels. -/
theorem isStablyCompositeLevel_push_shapeRestrict {X' : SSet.{0}} (φ : X' ⟶ X)
    ⦃v : MultiSimplex (n + 1)⦄ (t : NerveSection (baseProjection v) (shapeDiagram S n p))
    (ht : IsStablyCompositeLevel t) :
    IsStablyCompositeLevel (t.push ((Canon.SymmetricMonoidalQuasicategory.gridDiagramMap
      (S.shapeAlgebras p) (S.shapeAlgebras (φ ≫ p)) (S.shapeRestrict p φ) n).app
        (Canon.SegalGamma.mk 1))) :=
  fun i => S.isStablyComposite_push_shapeRestrict hgood hn φ (ht i)

/-- Restriction along a map of shapes on the levels. -/
noncomputable abbrev shapeLevelsMap {X' : SSet.{0}} (φ : X' ⟶ X) :
    shapeLevels S n p ⟶ shapeLevels S n (φ ≫ p) :=
  levelsPush _ (isStablyCompositeLevel_push_shapeRestrict S n p hgood hn φ)

/-- Restriction along a map of shapes is the map of levels. -/
theorem shapeSpaceMap_comp_shapeSpaceLevelsIso {X' : SSet.{0}} (φ : X' ⟶ X) :
    shapeSpaceMap S n p hgood hn φ ≫ (shapeSpaceLevelsIso S n (φ ≫ p) hgood hn).hom =
      (shapeSpaceLevelsIso S n p hgood hn).hom ≫ shapeLevelsMap S n p hgood hn φ :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end HigherCat.Bridge
