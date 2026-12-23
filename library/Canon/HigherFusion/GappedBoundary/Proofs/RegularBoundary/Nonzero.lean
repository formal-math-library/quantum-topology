import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.BoundaryOfArrow
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.BordValue
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.EmbeddingBoundary
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.NonzeroTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.LabelTarget
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.BoundaryPush
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ZeroPropagation
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleRelations
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# The regular boundary theory is nonzero

In a symmetric monoidal 3-category with an embedding of `Fus` every framed theory with value a
fusion category `Φ` at the point has a nonzero boundary theory whose value at the point is the
regular module: were its value at the circle times a half-interval zero, the snake of the
boundary would make the regular module, and with it the unit of `Φ`, zero.

## Main results

* `HigherFusion.FusEmbedding.exists_isFramedBoundaryTheory_nonzero_regular`
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory.ZeroUniverse (isCompleteNFoldSegal_curry_obj)

noncomputable section

namespace HigherFusion

/-- A component inclusion is one on spaces of arrows. -/
theorem isComponentInclusion_homSpaceMap {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    (ι : X ⟶ Y) (hι : ∀ K, CobordismLow.DualLink.IsComponentInclusion (ι.app K)) (x y : X.Obj)
    (K) : CobordismLow.DualLink.IsComponentInclusion ((homSpaceMap ι x y).app K) :=
  isComponentInclusion_homSpaceMapOfEq hι (rfl : objMap ι x = objMap ι x)
    (rfl : objMap ι y = objMap ι y) K

/-- A component inclusion is injective on the classes of endomorphisms. -/
theorem injective_endo_of_componentInclusion {X Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) (ι : X ⟶ Y)
    (hι : ∀ K, CobordismLow.DualLink.IsComponentInclusion (ι.app K)) (f g : X.Obj)
    (θ : (X.homSpace f g).Obj) :
    Function.Injective (SSet.mapπ₀ ((homSpaceMap (homSpaceMap ι f g) θ θ).app
      (op (zeroIndex 0)))) := by
  intro u v huv
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  have := (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hY (objMap ι f)
    (objMap ι g)) (objMap (homSpaceMap ι f g) θ) (objMap (homSpaceMap ι f g) θ)).2.1 (zeroIndex 0)
  exact π₀_mk_eq_of_componentInclusion
    (isComponentInclusion_homSpaceMap _ (isComponentInclusion_homSpaceMap ι hι f g) θ θ _) huv

/-- A Dwyer–Kan equivalence is injective on the classes of endomorphisms. -/
theorem injective_endo_of_isDwyerKanEquivalence {X Y : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ Y)
    (h : IsDwyerKanEquivalence φ) (f g : X.Obj) (θ : (X.homSpace f g).Obj) :
    Function.Injective (SSet.mapπ₀ ((homSpaceMap (homSpaceMap φ f g) θ θ).app
      (op (zeroIndex 0)))) :=
  by
  have h₁ : IsDwyerKanEquivalence (homSpaceMap φ f g) := h.2 f g
  have h₂ : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap φ f g) θ θ) := h₁.2 θ θ
  exact (show IsWeakEquivalence _ from h₂).bijective_mapπ₀.1

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (Z : (symmMonoidalFun B E.model).Obj)

/-- The value of a functor to the model, read among finite tensor categories. -/
def tcValue {m : SegalGamma} {K : (Fin 3 → SimplexCategory)ᵒᵖ} (p : ((B.obj m).obj K) _⦋0⦌) :
    ((E.tc.obj m).obj K) _⦋0⦌ :=
  (((E.toFus ≫ fusGamma.ι E.pres).app m).app K).app (op ⦋0⦌) (bordValue Z p)

/-- Vertices in one component have readings in one component. -/
theorem π₀_mk_tcValue_congr {m : SegalGamma} {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {p q : ((B.obj m).obj K) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    SSet.π₀.mk (E.tcValue Z p) = SSet.π₀.mk (E.tcValue Z q) :=
  π₀_mk_app_eq _ (π₀_mk_bordValue_congr Z h)

/-- The readings commute with the maps between levels, up to paths. -/
theorem π₀_mk_tcValue_map {m : SegalGamma} {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K')
    (p : ((B.obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk (E.tcValue Z (((B.obj m).map φ).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (((E.tc.obj m).map φ).app (op ⦋0⦌) (E.tcValue Z p)) :=
  (π₀_mk_app_eq (((E.toFus ≫ fusGamma.ι E.pres).app m).app K') (π₀_mk_bordValue_map Z φ p)).trans
    (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) (bordValue Z p))
      (((E.toFus ≫ fusGamma.ι E.pres).app m).naturality φ)))

/-- The readings commute with the maps of `Γ`, up to paths. -/
theorem π₀_mk_tcValue_push {m m' : SegalGamma} (g : m ⟶ m')
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (p : ((B.obj m).obj K) _⦋0⦌) :
    SSet.π₀.mk (E.tcValue Z (((B.map g).app K).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (((E.tc.map g).app K).app (op ⦋0⦌) (E.tcValue Z p)) :=
  (π₀_mk_app_eq (((E.toFus ≫ fusGamma.ι E.pres).app m').app K) (π₀_mk_bordValue_push Z g p)).trans
    (congrArg SSet.π₀.mk (congrArg (fun t => (t.app K).app (op ⦋0⦌) (bordValue Z p))
      ((E.toFus ≫ fusGamma.ι E.pres).naturality g)))

/-- The images of the level over `⟨0⟩` are the degenerate unit. -/
theorem π₀_mk_unit {K : Fin 3 → SimplexCategory} (y : ((E.tc.obj (0 : ℕ)).obj (op K)) _⦋0⦌) :
    SSet.π₀.mk (((E.tc.map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
        (E.pres.obj (FinTensorCat.vect ℂ))) := by
  obtain ⟨-, e, he⟩ := E.pres.obj_vect
  have := subsingleton_π₀_gammaZero E.pres.monoidal (op K)
  refine (congrArg (SSet.mapπ₀ ((E.tc.map (SegalGamma.unitHom (1 : ℕ))).app (op K)))
    (Subsingleton.elim (SSet.π₀.mk y)
      (SSet.π₀.mk (((E.tc.obj (0 : ℕ)).map (toZero K).op).app (op ⦋0⦌) e)))).trans ?_
  refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) e)
    ((E.tc.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero K).op))).trans ?_
  exact π₀_mk_app_eq ((E.tc.obj (1 : ℕ)).map (toZero K).op)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1 he)

variable (W : (symmMonoidalFun (freeBoundaryBord 2) E.model).Obj)

/-- A 3-morphism of finite tensor categories between 2-morphisms of `Fus` is one of `Fus`. -/
theorem mem_range_fusGamma_three (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (z : ((((E.tc.obj (1 : ℕ)).curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌)).obj K) _⦋0⦌)
    (h : ∀ r : Fin 2, ((((E.tc.obj (1 : ℕ)).curry.obj (op ⦋1⦌)).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app K).app (op ⦋0⦌) z ∈
      Set.range ((((curryMap ((curryMap ((fusGamma.ι E.pres).app (1 : ℕ))).app
        (op ⦋1⦌))).app (op ⦋0⦌)).app K).app (op ⦋0⦌))) :
    z ∈ Set.range ((((curryMap ((curryMap ((fusGamma.ι E.pres).app (1 : ℕ))).app
      (op ⦋1⦌))).app (op ⦋1⦌)).app K).app (op ⦋0⦌)) := by
  refine (mem_range_fusGamma_iff E.pres (1 : ℕ)
    (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K.unop)))) z).2 fun g v => ?_
  let r : Fin 2 := (v 1).toOrderHom (0 : Fin 1)
  let s : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop)) ⟶
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K.unop)) :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ r, 𝟙 _) :
      ((⦋0⦌, K.unop) : SimplexCategory × _) ⟶ (⦋1⦌, K.unop))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K.unop)))
  let v' : edgeIndex ⟶ (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop)) :=
    fun i => match i with
      | ⟨0, _⟩ => v 0
      | ⟨1, _⟩ => SimplexCategory.const _ _ 0
      | ⟨2, _⟩ => v 2
  have hv : v' ≫ s = v := by
    refine hom_three_ext ?_ ?_ ?_
    · exact Category.comp_id (v 0)
    · exact (SimplexCategory.eq_const_of_zero (v 1)).symm
    · exact Category.comp_id (v 2)
  have e : ∀ z' : (((E.tc.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌,
      (consFunctor 1).obj (⦋1⦌, K.unop))))) _⦋0⦌),
      edgeClass g v' (((E.tc.obj (1 : ℕ)).map s.op).app (op ⦋0⦌) z') = edgeClass g v z' :=
    fun z' => (Dualizable.edgeClass_map g v' s z').trans (congrArg (edgeClass g · z') hv)
  exact e z ▸ (mem_range_fusGamma_iff E.pres (1 : ℕ) _ _).1 (h r) g v'

/-- **A boundary theory in the model of `Fus` whose arrow is the regular module of `Φ` is nonzero
at the circle.** -/
theorem isNonzeroTwoMorphism_collarCell {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hW : SSet.π₀.mk (E.tcValue W (halfInterval 2)) =
      SSet.π₀.mk (labelPoint E.pres (regularFromVect Φ))) :
    IsNonzeroTwoMorphism (E.model.obj (1 : ℕ)) (bordValue W Circle.collarCell) := by
  by_contra hzero
  let P := E.pres
  let x : (((((E.tc.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌)).Obj :=
    E.tcValue W Circle.sheetCell
  let c : (((E.tc.obj (1 : ℕ)).curry _⦋2⦌).curry _⦋1⦌).Obj := E.tcValue W Circle.foldCell
  let d : (((E.tc.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj := E.tcValue W Circle.bendCell
  have hR : ∀ {K : Fin 3 → SimplexCategory} (g : K ⟶ arrowIndex 2),
      SSet.π₀.mk (E.tcValue W ((((freeBoundaryBord 2).obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (halfInterval 2))) =
        SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (labelPoint P (regularFromVect Φ))) := fun g =>
    (E.π₀_mk_tcValue_map W g.op _).trans (π₀_mk_app_eq ((E.tc.obj (1 : ℕ)).map g.op) hW)
  let gc : ∀ j : Fin 3, (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶
      (consFunctor 2).obj (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) := fun j =>
    (consFunctor 2).map ((SimplexCategory.δ j, 𝟙 _) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  let gd : ∀ j : Fin 3, (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)) := fun j =>
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.δ j, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))
  let gs : Snake.longLevel ⟶ Snake.squareLevel :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, (consFunctor 0).map
        ((SimplexCategory.δ 1, 𝟙 _) :
          ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
        ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
          (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :
        SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))
  let gz : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌,
      (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) ⟶
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, toZero _) :
        ((⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
          (⦋1⦌, zeroIndex 1))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
        SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  refine hΦ.2 (isZero_of_trivial_circle P (regularFromVect Φ) x
    (((E.tc.obj (1 : ℕ)).map (gc 1).op).app (op ⦋0⦌) c) c d ?_ ?_ rfl ?_ ?_ ?_
    (MonoidalCategoryStruct.tensorUnit Φ.carrier))
  · exact (E.π₀_mk_tcValue_map W gs.op Circle.sheetCell).symm.trans
      ((E.π₀_mk_tcValue_congr W Circle.π₀_mk_sheetCell_long).trans (hR Circle.thickenHom))
  · exact (E.π₀_mk_tcValue_map W Circle.middleHom.op Circle.sheetCell).symm.trans
      ((E.π₀_mk_tcValue_congr W Circle.π₀_mk_sheetCell_middle).trans
        ((E.π₀_mk_tcValue_map W gz.op _).trans
          (π₀_mk_app_eq ((E.tc.obj (1 : ℕ)).map gz.op)
            (E.π₀_mk_tcValue_map W (gc 1).op Circle.foldCell))))
  · exact (E.π₀_mk_tcValue_map W (gc 2).op Circle.foldCell).symm.trans
      ((E.π₀_mk_tcValue_congr W Circle.π₀_mk_foldCell_first).trans
        (E.π₀_mk_tcValue_map W (gd 1).op Circle.bendCell))
  · intro i
    have hempty : ∀ j : Fin 2,
        SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map (Circle.vertexHom j.castSucc).op).app (op ⦋0⦌) c) =
        SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map (toZero Circle.vertexLevel).op).app (op ⦋0⦌)
          (P.obj (FinTensorCat.vect ℂ))) := fun j => by
      obtain ⟨e, he⟩ := Circle.foldCell_empty j
      exact (E.π₀_mk_tcValue_map W (Circle.vertexHom j.castSucc).op Circle.foldCell).symm.trans
        ((E.π₀_mk_tcValue_congr W (congrArg SSet.π₀.mk he)).trans
          ((E.π₀_mk_tcValue_push W (SegalGamma.unitHom (1 : ℕ)) e).trans (E.π₀_mk_unit _)))
    match i with
    | 0 => exact hempty 0
    | 1 => exact hempty 1
    | 2 =>
      refine π₀_mk_eq_toZero (X := E.tc.obj (1 : ℕ)) P.complete rfl Circle.cornerHom _ ?_
      refine (π₀_mk_app_eq ((E.tc.obj (1 : ℕ)).map Circle.cornerHom.op)
        (E.π₀_mk_tcValue_map W (Circle.vertexHom 2).op Circle.foldCell)).symm.trans ?_
      refine ((E.π₀_mk_tcValue_map W Circle.cornerHom.op _).symm.trans
        ((E.π₀_mk_tcValue_congr W Circle.π₀_mk_foldCell_target).trans
          (hR (Circle.targetSelect ≫ Circle.thickenHom)))).trans ?_
      rw [show Circle.targetSelect ≫ Circle.thickenHom = HalfInterval.targetHom 2 from
        hom_three_ext rfl (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
          (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)]
      exact π₀_mk_targetMap_labelPoint P (regularFromVect Φ)
  · intro a b f g θ hθ η
    by_contra hη
    have hc := isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_curry_obj P.complete ⦋1⦌) ⦋1⦌
    have e : SSet.π₀.mk (E.tcValue W Circle.collarCell) =
        SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map (gd 2).op).app (op ⦋0⦌) d) :=
      (E.π₀_mk_tcValue_congr W (congrArg SSet.π₀.mk Circle.bendCell_first.symm)).trans
        (E.π₀_mk_tcValue_map W (gd 2).op Circle.bendCell)
    have hnz : IsNonzeroTwoMorphism (E.tc.obj (1 : ℕ)) (E.tcValue W Circle.collarCell) :=
      ⟨a, b, f, g, θ, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
        (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hθ).trans e.symm), η, hη⟩
    obtain ⟨hF, -⟩ := isFullyDualizableCategory_fusGamma P
    exact hzero (isNonzeroTwoMorphism_of_map_weakEquivalence (E.model_complete.2 (1 : ℕ))
      (hF.2 (1 : ℕ)) (E.toFus.app (1 : ℕ)) (E.toFus_weakEquivalence (1 : ℕ))
      (isNonzeroTwoMorphism_of_map_componentInclusion P.complete (hF.2 (1 : ℕ))
        ((fusGamma.ι P).app (1 : ℕ)) (isComponentInclusion_fusGamma P (1 : ℕ))
        E.mem_range_fusGamma_three hnz))

/-- The inclusion of the model in `C` keeps nonzero 2-morphisms. -/
theorem isNonzeroTwoMorphism_incl_partι
    {p : (((E.model.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (h : IsNonzeroTwoMorphism (E.model.obj (1 : ℕ)) p) :
    IsNonzeroTwoMorphism (C.obj (1 : ℕ))
      (objMap ((curryMap ((curryMap ((E.incl ≫ E.partι).app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        p) := by
  obtain ⟨hC, ⟨-, hD⟩, -⟩ := E.isPart
  have hP := hD.1.2 (1 : ℕ)
  have hM := E.model_complete.2 (1 : ℕ)
  have hincl := isNonzeroTwoMorphism_map hP (E.incl.app (1 : ℕ))
    (fun a b => injective_endo_of_isDwyerKanEquivalence _ (E.fullyFaithful a b)) hM h
  exact isNonzeroTwoMorphism_map (hC.2 (1 : ℕ)) (E.partι.app (1 : ℕ))
    (fun a b => injective_endo_of_componentInclusion (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ))
      (objMap (E.partι.app (1 : ℕ)) a) (objMap (E.partι.app (1 : ℕ)) b)) _
      (isComponentInclusion_homSpaceMap _
        (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)) a b)) hP hincl

/-- **Every framed theory with value a fusion category at the point has a nonzero boundary theory
whose value at the point is the regular module.** -/
theorem exists_isFramedBoundaryTheory_nonzero_regular {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
      IsFramedBoundaryTheory Zb T ∧ IsNonzeroBoundaryTheory Zb ∧
        E.IsRegularBoundaryValue Zb Φ := by
  obtain ⟨hC, -, -⟩ := E.isPart
  obtain ⟨e, a₀, hs, ha, huniq⟩ := exists_regularArrow_model E hΦ
  obtain ⟨a, rfl⟩ := exists_vertex_unitSourceArrows E.model_complete e a₀ hs
  obtain ⟨c, hc⟩ := (cobordism_hypothesis_free_boundary_proved 2 E.model E.model_complete
    E.hasDuals_model).2.1.bijective_mapπ₀.2 (SSet.π₀.mk a)
  induction c with | _ W
  have hev₀ : bordValue W (halfInterval 2) = (unitSourceArrows.arrow (n := 2) E.model).app (op ⦋0⦌)
      ((evalHalfInterval 2 E.model).app (op ⦋0⦌) W) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst
      E.model (halfInterval 2) (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2))
        (op ⦋0⦌)) W).symm
  have hev : SSet.π₀.mk (bordValue W (halfInterval 2)) =
      SSet.π₀.mk ((unitSourceArrows.arrow (n := 2) E.model).app (op ⦋0⦌) a) :=
    (congrArg SSet.π₀.mk hev₀).trans
      (π₀_mk_app_eq (unitSourceArrows.arrow (n := 2) E.model)
        ((SSet.mapπ₀_mk (evalHalfInterval 2 E.model) W).symm.trans hc))
  let σ := E.incl ≫ E.partι
  let Zb := symmMonoidalFun.postcompObj σ W
  have hσ : SSet.π₀.mk ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app
        (op ⦋0⦌) Zb) =
      SSet.π₀.mk (((σ.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
        ((unitSourceArrows.arrow (n := 2) E.model).app (op ⦋0⦌) a)) :=
    (congrArg SSet.π₀.mk (evalAt_postcompObj σ _ _ W)).trans
      (π₀_mk_app_eq ((σ.app (1 : ℕ)).app (op (arrowIndex 2))) hev)
  refine ⟨Zb, ?_, Or.inl ⟨Circle.circleCell, Circle.collarCell, Circle.isClosedCell_circleCell,
    Circle.isTimesHalfInterval_collarCell, ?_⟩, ?_⟩
  · obtain ⟨y, hy, hyT⟩ := hT
    have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma 3 3) hC
    refine isEquivalentObj_of_nonempty_edge _ (nonempty_edge_of_π₀_mk_eq
      (K := (symmMonoidalFun (PBordFrGamma 3 3) C).core)
      (FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hC _ _
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).2 ?_)))
    refine (π₀_evalPoint_precomp_inclusion Zb).trans (Eq.trans ?_
      ((π₀_mk_app_eq ((σ.app (1 : ℕ)).app (op (zeroIndex 3))) (huniq y hy)).symm.trans
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).1 hyT)))
    refine (π₀_mk_app_eq ((C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op) ?_).trans
      (congrArg SSet.π₀.mk (hom_app_map_apply (HalfInterval.targetHom 2).op _)).symm
    clear_value Zb σ
    exact (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst
      C (halfInterval 2) (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2)) (op ⦋0⦌)) Zb)).trans
      hσ
  · refine Eq.mpr (congrArg (IsNonzeroTwoMorphism (C.obj (1 : ℕ)))
      (evalAt_postcompObj σ (op (loopIndex 2 (zeroIndex 1))) Circle.collarCell W)) ?_
    refine E.isNonzeroTwoMorphism_incl_partι (p := bordValue W Circle.collarCell) ?_
    exact E.isNonzeroTwoMorphism_collarCell W hΦ
      ((π₀_mk_app_eq (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (arrowIndex 2)))
        hev).trans ha)
  · obtain ⟨x, y, f, hf⟩ := exists_homSpaceArrow_eq (C.obj (1 : ℕ))
      (((σ.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
        ((unitSourceArrows.arrow (n := 2) E.model).app (op ⦋0⦌) a))
    refine ⟨x, y, f, regularFromVect Φ, ?_, isRegularModule_regularFromVect Φ,
      (unitSourceArrows.arrow (n := 2) E.model).app (op ⦋0⦌) a,
      isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal ha, ?_⟩
    · exact isEquivalentObj_arrows_of_π₀_mk_eq hC (hσ.trans (congrArg SSet.π₀.mk hf.symm))
    · exact isEquivalentObj_arrows_of_π₀_mk_eq hC (congrArg SSet.π₀.mk hf.symm)

end FusEmbedding

end HigherFusion
