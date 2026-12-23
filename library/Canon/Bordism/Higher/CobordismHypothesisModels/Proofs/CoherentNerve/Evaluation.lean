import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.Restriction
import Canon.CobordismLurie.FunctorCategory.Proofs.GlobularSource
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Evaluation of maps of diagrams at a vertex

A vertex of a value of a diagram gives a map from the mapping spaces out of the diagram to the
values of their targets. It commutes with composition on both sides and with restriction, and it
is the evaluation of coherent transformations on those that are maps.

## Main definitions and results

* `CobordismGeneral.Models.evalMaps`
* `CobordismGeneral.Models.mapsToCoherent_comp_evalAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismGeneral.Models

variable {E : Type} [SmallCategory E] {F F' G G' : E ⥤ SSet.{u}}

/-- Evaluation of maps of diagrams at a vertex. -/
def evalMaps (F G : E ⥤ SSet.{u}) (d : E) (x : (F.obj d) _⦋0⦌) :
    Canon.mapSpace F G ⟶ G.obj d where
  app l := ↾fun φ => SSet.yonedaEquiv
    (lift (SSet.const x) (𝟙 (SSet.stdSimplex.obj l.unop)) ≫ φ.app d)
  naturality l l' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_naturality f.unop
      (lift (SSet.const x) (𝟙 (SSet.stdSimplex.obj l.unop)) ≫ φ.app d)).symm
    change lift (SSet.const x) (𝟙 _) ≫ (F.obj d ◁ SSet.stdSimplex.map f.unop) ≫ φ.app d = _
    rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]

/-- Evaluation after composition in the source is evaluation at the image. -/
theorem precomp_comp_evalMaps (α : F' ⟶ F) (G : E ⥤ SSet.{u}) (d : E) (x : (F'.obj d) _⦋0⦌) :
    Canon.mapSpace.precomp α G ≫ evalMaps F' G d x =
      evalMaps F G d ((α.app d).app (op ⦋0⦌) x) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => congrArg SSet.yonedaEquiv ?_
  change lift (SSet.const x) (𝟙 _) ≫ (α.app d ▷ _) ≫ φ.app d = _
  rw [lift_whiskerRight_assoc, SSet.const_comp]

/-- Evaluation is natural in the target. -/
theorem postcomp_comp_evalMaps (F : E ⥤ SSet.{u}) (β : G ⟶ G') (d : E) (x : (F.obj d) _⦋0⦌) :
    Canon.mapSpace.postcomp F β ≫ evalMaps F G' d x = evalMaps F G d x ≫ β.app d :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)

/-- A map, as a vertex of the mapping space, is evaluated by applying it. -/
theorem evalMaps_ofHom (f : F ⟶ G) (d : E) (x : (F.obj d) _⦋0⦌) :
    (evalMaps F G d x).app (op ⦋0⦌) (Canon.mapSpace.ofHom f) = (f.app d).app (op ⦋0⦌) x := by
  refine SSet.yonedaEquiv.eq_symm_apply.1 ?_
  change lift (SSet.const x) (𝟙 _) ≫ fst _ _ ≫ f.app d = _
  rw [lift_fst_assoc, SSet.const_comp, Equiv.eq_symm_apply]
  exact SSet.yonedaEquiv_const _

/-- The coherent transformation of a map is evaluated like the map. -/
theorem mapsToCoherent_comp_evalAt (F G : E ⥤ SSet.{u}) (d : E) (x : (F.obj d) _⦋0⦌) :
    CobordismLurie.FunctorCategory.mapsToCoherent F G ≫ coherentNat.evalAt d x =
      evalMaps F G d x := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ =>
    congrArg SSet.yonedaEquiv (SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _ fun s => ?_)
  have key : ∀ (z : (G.obj d).obj r) (h : d ⟶ d), h = 𝟙 d →
      (G.map h).app r ((SSet.yonedaEquiv.symm z).app r (Canon.mapSpace.idSimplex r)) = z := by
    rintro z h rfl
    rw [G.map_id]
    exact SSet.yonedaEquiv.apply_symm_apply z
  exact key _ _ (Category.id_comp _)

end CobordismGeneral.Models
