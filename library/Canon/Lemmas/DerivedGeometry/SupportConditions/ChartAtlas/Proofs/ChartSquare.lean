import Canon.Bridge.Proofs.DerivedGeometry.CellExtensionPushout
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPoints
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The square of a chart

The cells killing cycles of a semifree algebra and the cells killing their images under a map form
a pushout square of commutative dg algebras, so their models form a pushout square of animated
algebras, whose two triangles are those of the strict square.

## Main results

* `DerivedGeometry.SupportConditions.isPushout_chartCellsMap`: the strict pushout.
* `DerivedGeometry.SupportConditions.exists_pushoutSquare_modelPoints`: the pushout square.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen CommDGAlgCat MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace DerivedGeometry.SupportConditions

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U U' : CommDGAlgCat.{u} k} {n : ℕ}

/-- **The cells over a map are the cobase change of the cells.** -/
theorem isPushout_chartCellsMap (φ : U ⟶ U') (s : Fin n → U.zeroCycles) :
    IsPushout (chartCells s).incl φ (chartCellsMap φ s)
      (chartCells fun j => zeroCyclesMap φ (s j)).incl := by
  have hd : ∀ c : Limits.PushoutCocone (chartCells s).incl φ, ∀ j,
      c.pt.obj.d (c.inl.hom.toAlgHom ((chartCells s).gen j)) =
        c.inr.hom.toAlgHom (zeroCyclesMap φ (s j.down)).1 := fun c j => by
    rw [← c.inl.hom.map_d, CellExtension.ofCycles_d_gen]
    exact congrArg (fun m : U ⟶ c.pt => m.hom.toAlgHom (s j.down).1) c.condition
  refine ⟨⟨incl_chartCellsMap φ s⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun c => CellExtension.liftCycles _ _ _ _ c.inr
      (fun j => c.inl.hom.map_mem ((chartCells s).gen_mem j)) (hd c))
    (fun c => CellExtension.hom_ext ?_ fun j => ?_)
    (fun c => CellExtension.incl_liftCycles _ _ _ _ _ _ _) fun c m h₁ h₂ => ?_⟩⟩
  · rw [← Category.assoc, incl_chartCellsMap, Category.assoc, CellExtension.incl_liftCycles]
    exact c.condition.symm
  · refine (congrArg (CellExtension.liftCycles _ _ _ _ c.inr
      (fun j => c.inl.hom.map_mem ((chartCells s).gen_mem j)) (hd c)).hom.toAlgHom
      (chartCellsMap_gen φ s j)).trans ?_
    exact CellExtension.liftCycles_gen _ _ _ _ _ _ _ _
  · refine CellExtension.hom_ext (h₂.trans (CellExtension.incl_liftCycles _ _ _ _ _ _ _).symm)
      fun j => ?_
    rw [CellExtension.liftCycles_gen, ← chartCellsMap_gen φ s j]
    exact congrArg (fun F : _ ⟶ c.pt => F.hom.toAlgHom ((chartCells s).gen j)) h₁

end DerivedGeometry.SupportConditions

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Strict pushouts along fibrations give pushout squares of the models**, with strict
triangles. -/
theorem exists_pushoutSquare_modelPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    {P S C R : SemifreeAlgebraMaps k} {ι : P ⟶ S} {γ : P ⟶ C} {σ : S ⟶ R} {j : C ⟶ R}
    (h : IsPushout ι.hom γ.hom σ.hom j.hom)
    (hfib : ∀ T : (semifreeAlgebras k).Obj, Fibration (mapsPrecomp T.1 ι.hom)) :
    ∃ u : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k,
      u.app _ (unitSquareTriangle 1 0).simplex = (semifreeDiagram k ≫ toAnimated k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ (ULiftHom.up.{u, u + 1, u + 1}.map ι) (ULiftHom.up.map σ)) ∧
      u.app _ (unitSquareTriangle 0 1).simplex = (semifreeDiagram k ≫ toAnimated k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ (ULiftHom.up.{u, u + 1, u + 1}.map γ) (ULiftHom.up.map j)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map u) ((unitSquareTriangle 1 0).map u) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have w : ι ≫ σ = γ ≫ j := InducedCategory.hom_ext h.w
  let F := squareOf w ⋙ algebraConstantForms k
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) := fun R S =>
    kanComplex_mapsUnderForms S.1 R.2
  have hsq : IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare F))
      ((unitSquareTriangle 1 0).map (strictSquare F)) := by
    refine isPushoutSquare_strictSquare F (fun T => ?_) fun T => ?_
    · simp only [F, Functor.comp_map]
      rw [squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
      erw [eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap,
        eHomWhiskerRight_homOfMap]
      exact isPullback_mapsPrecomp_of_isPushout h T.1
    · simp only [F, Functor.comp_map]
      rw [squareOf_first]
      erw [eHomWhiskerRight_homOfMap]
      exact hfib T
  refine ⟨strictSquare F ≫ toAnimated k, congrArg ((toAnimated k).app _) ?_,
    congrArg ((toAnimated k).app _) ?_, ?_⟩
  · refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) ?_
    exact ComposableArrows.ext₂ rfl rfl rfl
      ((congrArg (algebraConstantForms k).map (squareOf_first w _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      ((congrArg (algebraConstantForms k).map (squareOf_third w _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) ?_
    exact ComposableArrows.ext₂ rfl rfl rfl
      ((congrArg (algebraConstantForms k).map (squareOf_second w _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      ((congrArg (algebraConstantForms k).map (squareOf_fourth w _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [isPushoutSquare_iff_isColimitCocone] at hsq ⊢
    exact (hT.isColimitCocone_comp_iff (h := spanCollapse ≫ strictSquare F) hsq.1).2 hsq

end DerivedGeometry
