import Canon.Lemmas.DerivedGeometry.EtaleLift.MapModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SemifreeArrowClasses
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Models of maps and strict derivations

The animated map of a map `φ` of semifree algebras is joined to the map of a strict derivation by
an invertible edge as soon as their maps of functors of points are isomorphic.

## Main results

* `DerivedGeometry.exists_invertible_edge_mapVertex`: the edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry

/-- An arrow of functors to Kan complexes, as the map of functors to spaces of its edge. -/
theorem arrowPresheaves_mk₀ (C : Type) [Category.{u} C]
    (a : Arrow (Cᵒᵖ ⥤ InfinityCat.Kan.{u})) :
    (arrowPresheaves C).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      SSet.diagramVertex (SSet.yonedaEquiv.symm
        ((kanPresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ a.hom))) := by
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex ?_)
  rw [arrowPresheaves]
  refine (homOfVertex_curry _ _).trans (SSet.yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  refine congrArg ((kanPresheaves C).app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

variable {k : Type u} [CommRing k]

/-- An arrow of product-preserving functors is an arrow of animated algebras. -/
theorem exists_arrowPresheaves_lift (a : Arrow ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}))
    (h₀ : IsProductPreservingAlgebra k (spacesOfFunctor a.left))
    (h₁ : IsProductPreservingAlgebra k (spacesOfFunctor a.right)) :
    ∃ s, ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ s =
      (arrowPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ a) := by
  rw [arrowPresheaves_mk₀]
  let e : (Δ[1] : SSet.{u + 1}) ⟶ algebraPresheaves k := SSet.yonedaEquiv.symm
    ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌) (ComposableArrows.mk₁ a.hom))
  refine ⟨SSet.diagramVertex (SSet.Subcomplex.lift e ?_), ?_⟩
  · refine InfinityCat.range_le_fullSubcomplex _ fun t => ?_
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    have hv : e.app _ (SSet.stdSimplex.obj₀Equiv.symm i) =
        (kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ ((ComposableArrows.mk₁ a.hom).obj i)) := by
      refine (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_
      refine (NatTrans.naturality_apply (kanPresheaves (PolynomialAlgebraCat k)) _ _).symm.trans ?_
      exact congrArg _ (ComposableArrows.ext₀ rfl)
    rw [hv, kanPresheaves_vertex]
    show IsProductPreservingAlgebra k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    fin_cases i
    exacts [h₀, h₁]
  · refine (map_diagramVertex_ι (animatedAlgebras.ι k) _).trans (congrArg SSet.diagramVertex ?_)
    exact SSet.Subcomplex.lift_ι _ _

/-- The image of the animated map of a map of semifree algebras is its map of points. -/
theorem ι_mapModel {X Y : SemifreeObj k} (φ : X.1 ⟶ Y.1) :
    ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ (mapModel φ) =
      (arrowPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (Arrow.mk (cyclePointsMap φ))) := by
  have hι : toAnimated k ≫ animatedAlgebras.ι k = toPresheaves k := SSet.Subcomplex.lift_ι _ _
  rw [arrowPresheaves_mk₀, mapModel]
  refine (map_diagramVertex_ι (animatedAlgebras.ι k) _).trans (congrArg SSet.diagramVertex ?_)
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  refine (congrArg (fun F : DGAlgebra k ⟶ algebraPresheaves k => F.app _ (algebraEdge φ).edge)
    hι).trans ?_
  refine (congrArg (fun F => F.app (op ⦋1⦌) (ComposableArrows.mk₁ (algebraMapHom φ)))
    (ofNerve_toPresheaves k)).trans ?_
  refine congrArg ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)) ?_
  exact nerveMap_app_mk₁ (semifreePoints k) (homOfMap φ)

/-- The image of the map of a strict derivation is its structure map. -/
theorem StrictDerivation.ι_mapVertex (D : StrictDerivation k) :
    ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ D.mapVertex =
      (arrowPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (Arrow.mk D.structureMap)) := by
  rw [arrowPresheaves_mk₀, StrictDerivation.mapVertex]
  refine (map_diagramVertex_ι (animatedAlgebras.ι k) _).trans (congrArg SSet.diagramVertex ?_)
  refine (SSet.Subcomplex.lift_ι _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm ?_))
  refine congrArg ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The model of a map with isomorphic points.** -/
theorem exists_invertible_edge_mapVertex (D : StrictDerivation k) {X Y : SemifreeObj k}
    (φ : X.1 ⟶ Y.1) (e : Arrow.mk (cyclePointsMap φ) ≅ Arrow.mk D.structureMap) :
    ∃ t : SSet.Edge (mapModel φ) D.mapVertex,
      (animatedAlgebraMaps k).IsInvertibleEdge t.edge := by
  let P : ObjectProperty (Arrow ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})) := fun a =>
    IsProductPreservingAlgebra k (spacesOfFunctor a.left) ∧
      IsProductPreservingAlgebra k (spacesOfFunctor a.right)
  have hi : SSet.IsFullInclusion ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)) :=
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _).ihom _
  obtain ⟨g, hg⟩ := hi.exists_lift (nerveMap P.ι ≫ arrowPresheaves (PolynomialAlgebraCat k))
    fun t => by
      obtain ⟨a, rfl⟩ : ∃ a : P.FullSubcategory, ComposableArrows.mk₀ a = t :=
        ⟨(t : ComposableArrows _ 0).obj 0, ComposableArrows.ext₀ rfl⟩
      obtain ⟨s, hs⟩ := exists_arrowPresheaves_lift a.1 a.2.1 a.2.2
      exact ⟨s, hs.trans (congrArg ((arrowPresheaves _).app _) (ComposableArrows.ext₀ rfl))⟩
  let a₀ : P.FullSubcategory := ⟨Arrow.mk (cyclePointsMap φ),
    ⟨takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩,
    ⟨takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩⟩
  let a₁ : P.FullSubcategory := ⟨Arrow.mk D.structureMap, D.source_preserves, by
    have h := ((animatedModules.toAlgebra k).app (op ⦋0⦌) D.pairVertex).2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    change IsProductPreservingAlgebra k (SSet.homOfVertex _) at h
    rw [← StrictDerivation.shapeDiagram_target, StrictDerivation.shapeDiagram_vertex,
      SSet.homOfVertex_diagramVertex_eq] at h
    exact h⟩
  have hv : ∀ (a : P.FullSubcategory) (s : (animatedAlgebraMaps k) _⦋0⦌),
      ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ s =
        (arrowPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ a.1) →
      g.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = s := fun a s hs => hi.app_injective
    (((congrArg (fun F => F.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) hg).trans
      (congrArg ((arrowPresheaves _).app _) (ComposableArrows.ext₀ rfl))).trans hs.symm)
  let i : a₀ ≅ a₁ := P.isoMk e
  let t := (nerve.edgeMk i.hom).map g
  refine ⟨SSet.Edge.mk t.edge (t.src_eq.trans (hv a₀ _ (ι_mapModel φ)))
    (t.tgt_eq.trans (hv a₁ _ D.ι_mapVertex)), ?_⟩
  exact InfinityCat.LocalizationExistence.isInvertibleEdge_app g
    (SSet.isInvertibleEdge_nerve_mk₁ i.hom)

end DerivedGeometry

end
