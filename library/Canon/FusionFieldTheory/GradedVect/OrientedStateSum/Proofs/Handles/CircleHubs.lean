/-
The hubs of the circles in a model of the resolution.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubMaps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels

/-!
# The hubs of the circles in a model of the resolution

Let the resolution of a target go by weak equivalences to a model with Kan levels, to which the
levels of coloured surfaces are also mapped. Then the arrows at the units of the target and the
closed cells of the levels meet in the arrows of the model at its units: complete spaces, in which
changes of label commute with both.

* `FusionFieldTheory.Handles.exists_circleHubs`: **the hubs, naturally in the label.**
* `FusionFieldTheory.Handles.stepSpaceMap_closedLabel_hub`: **the closed cells in the hubs.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.CosliceTwo (stepSpaceMap closedLabel hubLabel)

noncomputable section

namespace FusionFieldTheory.Handles

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A change of label commutes with the units. -/
theorem map_unitHom_comp (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) {m m' : SegalGamma}
    (f : m ⟶ m') :
    F.map (SegalGamma.unitHom m) ≫ F.map f = 𝟙 _ ≫ F.map (SegalGamma.unitHom m') := by
  rw [Category.id_comp, ← Functor.map_comp,
    SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f) (SegalGamma.unitHom m')]

/-- **The hubs of a model of the resolution.** The arrows at the units of a target go to those of
a model of its resolution with Kan levels by weak equivalences, naturally in the label, and the
latter are complete. -/
theorem exists_circleHubs {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidal A) (hC : ∀ m, IsCompleteNFoldSegal (A.obj m))
    (e : (A.obj (0 : ℕ)).Obj) (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
    (α : symmMonoidalFun.resolution A ⟶ F)
    (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K)) :
    (∀ m, IsCompleteNFoldSegal (relHom (F.map (SegalGamma.unitHom m)))) ∧
    ∃ Θ : ∀ m : SegalGamma, (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
        relHom (F.map (SegalGamma.unitHom m)),
      (∀ m, Θ m = homSpaceToRelHom (A.map (SegalGamma.unitHom m)) e e ≫
        relHomMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ) ≫ α.app (0 : ℕ))
          ((symmMonoidalFun.resolutionUnit A).app m ≫ α.app m)
          ((symmMonoidalFun.resolutionUnit A ≫ α).naturality _)) ∧
      (∀ m K, IsWeakEquivalence ((Θ m).app K)) ∧
      ∀ {m m' : SegalGamma} (f : m ⟶ m'),
        labelHubMap e f ≫ Θ m' = Θ m ≫ relHomMap (𝟙 _) (F.map f) (map_unitHom_comp F f) := by
  obtain ⟨Θ₀, hΘ₀, hw, hn⟩ := exists_hubMaps hA e
  let Θ := fun m => Θ₀ m ≫ relHomMap (α.app (0 : ℕ)) (α.app m) (α.naturality _)
  have hΘ : ∀ m K, IsWeakEquivalence ((Θ m).app K) := fun m K => (hw m K).comp
    (isWeakEquivalence_relHomMap_app _ _ _ (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => kF _ _) (fun _ => kF _ _) (fun _ => hα _ _) (fun _ => hα _ _) K)
  refine ⟨fun m => (isCompleteNFoldSegal_iff_of_levelwise (Θ m)
      (fun K => (isCompleteNFoldSegal_homSpace (hC m) _ _).2.1 K.unop)
      (kanComplex_relHom_obj _ (fun _ => kF _ _) fun _ => kF _ _) (hΘ m)).1
    (isCompleteNFoldSegal_homSpace (hC m) _ _), Θ, fun m => ?_, hΘ, fun {m m'} f => ?_⟩
  · exact (congrArg (· ≫ _) (hΘ₀ m)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (relHomMap_comp _ _ _ _ _ _).symm))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hn f)).trans ?_)
    rw [Category.assoc, Category.assoc, ← relHomMap_comp, ← relHomMap_comp]
    refine congrArg (Θ₀ m ≫ ·) (relHomMap_congr _ ?_ (α.naturality f))
    rw [Category.id_comp, Category.comp_id]

variable {Z : Canon.GammaSpace.{0} 3} (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (y : ((CosliceTwo.stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- **The closed cells in the hubs.** Read in the hub of the label, the closed cells follow a
change of label. -/
theorem stepSpaceMap_closedLabel_hub {m m' : ℕ}
    (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) :
    stepSpaceMap (closedLabel f y) ≫ hubLabel m' y ≫
        HigherCat.Bridge.cellsMap 1 (relHomMap (ω.app (0 : ℕ)) (ω.app (m' : ℕ)) (ω.naturality _)) =
      (hubLabel m y ≫
          HigherCat.Bridge.cellsMap 1
            (relHomMap (ω.app (0 : ℕ)) (ω.app (m : ℕ)) (ω.naturality _))) ≫
        HigherCat.Bridge.cellsMap 1 (relHomMap (𝟙 _) (F.map f) (map_unitHom_comp F f)) := by
  have hcomp : ∀ {X X' X'' : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ X') (ψ : X' ⟶ X''),
      HigherCat.Bridge.cellsMap 1 φ ≫ HigherCat.Bridge.cellsMap 1 ψ =
        HigherCat.Bridge.cellsMap 1 (φ ≫ ψ) := fun _ _ ↦ rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CosliceTwo.closedLabel_hubLabel f y)).trans ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (hubLabel m y ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  rw [hcomp, hcomp, ← relHomMap_comp, ← relHomMap_comp]
  refine congrArg (HigherCat.Bridge.cellsMap 1) (relHomMap_congr _ ?_ (ω.naturality f))
  rw [Category.id_comp, Category.comp_id]

end FusionFieldTheory.Handles
