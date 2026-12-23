/-
The pairs read at the cut circle as named composable lax triangles.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleIntervals
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairTransfer
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairVertex
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedBraided
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BoxPoints

/-!
# The pairs of the cut circle

Strict values of a lifted theory of curves read the cut circle of the selected boundary as a
composable pair of lax triangles with squares. In the cells of the model this pair lies in the
component of any two composable boxes which name, by isomorphisms of the three objects, the
coevaluation and the braided evaluation of an exact pairing under the unit whose first object is
realised at the value of the point.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_read_topCurve`: **the pair of the cut circle.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra
open HigherCat hiding cellIndex pinned decalage mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint pinnedMark levelMap)
open FusionFieldTheory.Extension (triangleValue)
open CobordismGeneral.Assembly (framesPoint)
open CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast directionSimplices capColour circleVertex)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

namespace LaxSpan

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- A point of pairs is given by the triangles and squares of its halves. -/
theorem point_ext {a b : (pairs Y) _⦋0⦌}
    (ht : ∀ j, (half Y j ≫ triangle Y).app (op ⦋0⦌) a = (half Y j ≫ triangle Y).app (op ⦋0⦌) b)
    (hs : ∀ j, (half Y j ≫ square Y).app (op ⦋0⦌) a = (half Y j ≫ square Y).app (op ⦋0⦌) b) :
    a = b := by
  refine HigherCat.eq_of_const_eq ?_
  apply pullback.hom_ext <;> apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (ht 0)).trans ((SSet.const_comp _ _).symm.trans
        (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (hs 0)).trans ((SSet.const_comp _ _).symm.trans
        (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (ht 1)).trans ((SSet.const_comp _ _).symm.trans
        (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (hs 1)).trans ((SSet.const_comp _ _).symm.trans
        (Category.assoc _ _ _).symm)))

end LaxSpan

namespace CircleValue

open Codiagonal (decalage joinIndex joinRestrict lineIndex onLevels shiftLevels realiseUnder
  unitPoint)
open BicatCoslice (homMk)
open TwoDim (topCurve topArcs circleTop π₀_mk_topArcs)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- The replaced undercategory of the functor of the model. -/
abbrev modelUnder : DimensionOne.Diagram :=
  Canon.InjectiveReplacement.obj
    (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C))))

/-- The cut circle of the selected boundary is the circle, up to a path. -/
theorem π₀_mk_curves_topArcs (s : directionSimplices _⦋0⦌) :
    SSet.π₀.mk ((curves.map (rowBack 1 2)).app (op ⦋0⦌) (topArcs s)) =
      SSet.π₀.mk (((Extension.forgetColour _).app (DimensionOne.Index.mk 1 2)).app (op ⦋0⦌)
        (circleVertex capColour)) := by
  refine (EdgePairs.π₀_mk_app_eq (curves.map (rowBack 1 2)) (π₀_mk_topArcs s)).trans
    (congrArg SSet.π₀.mk ?_)
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (curves.map_comp circleTop (rowBack 1 2)) (op ⦋0⦌)) _).symm.trans ?_
  have e : circleTop ≫ rowBack 1 2 = 𝟙 (DimensionOne.Index.mk 1 2) := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
    fin_cases j <;> rfl
  refine (congrArg (fun t ↦ (curves.map t).app (op ⦋0⦌) _) e).trans ?_
  exact ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌)) (curves.map_id _)) _

/-- Squares on the images of squares. -/
theorem map_halves {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (R : 𝒜 ⥤ ℬ) {u v u' v' : 𝒜}
    {x y x' y' : ℬ} {φ : u ⟶ v} {f : x ⟶ y} (j : x ≅ R.obj u) (m : y ≅ R.obj v)
    (hf : f ≫ m.hom = j.hom ≫ R.map φ) (a : u ≅ u') (n : v ≅ v') {ψ : u' ⟶ v'}
    (hφ : φ ≫ n.hom = a.hom ≫ ψ) (ra : R.obj u' ≅ x') (rm : R.obj v' ≅ y') {χ : x' ⟶ y'}
    (hψ : R.map ψ ≫ rm.hom = ra.hom ≫ χ) :
    f ≫ (m ≪≫ R.mapIso n ≪≫ rm).hom = (j ≪≫ R.mapIso a ≪≫ ra).hom ≫ χ := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hf, ← R.map_comp_assoc, hφ, R.map_comp, Category.assoc, hψ]

variable (hC : IsSymmetricMonoidalComplete C)
  (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)

/-- The boxes are points over the cells out of the unit, with a common middle. -/
theorem exists_modelPairPoints
    (pp : (((modelCells C).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {a₀ a₁ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)}
    {G₀ : (⟨unitPoint (modelCells C) pp (1 : ℕ)⟩ :
      LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) ⟶ a₀}
    {G₁ : (⟨unitPoint (modelCells C) pp (1 : ℕ)⟩ :
      LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) ⟶ a₁}
    {θ : Fin 2 → levelPoint (pinned (labelCells (model C) 1)) 2}
    {k : Fin 2 → ((pinned (labelCells (model C) 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge)
    (hs₀ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge)
    (hs₁ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2) :
    ∃ (t : Fin 2 → levelPoint (Codiagonal.unitSpace 1 pp) 1)
      (x : Fin 2 → ((Codiagonal.unitSpace 1 pp _⦋0⦌) _⦋1⦌) _⦋0⦌),
      (∀ j, imageAt (MarkedDecalage.forget (pinnedMark (labelCells (model C) 1))
        (unitPoint (modelCells C) pp (1 : ℕ))) (t j) = θ j) ∧
      (∀ j, imageAt (MarkedDecalage.forget (pinnedMark (labelCells (model C) 1))
        (unitPoint (modelCells C) pp (1 : ℕ))) (x j) = k j) ∧
      (∀ j, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (t j) =
        edgeSource (Codiagonal.unitSpace 1 pp _⦋0⦌) (x j)) ∧
      edgeTarget (Codiagonal.unitSpace 1 pp _⦋0⦌) (x 0) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (t 1) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let eM := pp
  have hfib : EdgePairs.HasSectionFibrations (model C) :=
    EdgePairs.hasSectionFibrations_of_isInjectivelyFibrant hF
  have : Fibration (Bridge.vertexApp (labelCells (model C) 1) (op ⦋1⦌) (op ⦋0⦌) 0) :=
    hfib (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))
      (cellMap 1 (SimplexCategory.σ 0) (𝟙 ⦋0⦌)) (EdgePairs.cellMap_comp_eq_id _ _ _ _
        (SimplexCategory.isTerminalZero.hom_ext _ _) (Category.comp_id _))
  have hY := rlp_map_column hF hM (m := (1 : ℕ))
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Function.injective_of_subsingleton (α := Fin 1) _)
  have hfirst : ∀ j, markAt (pinnedMark (labelCells (model C) 1)) (θ j) 0 =
      unitPoint (modelCells C) eM (1 : ℕ) := Fin.forall_fin_two.2
    ⟨(markAt_eq_of_cell (h := isMarked_label hM (1 : ℕ)) (by decide : (0 : Fin 3) ≤ 1)
        (eqToHom (congrArg HoPoint.mk e₀₀))).1.trans rfl,
      (markAt_eq_of_cell (h := isMarked_label hM (1 : ℕ)) (by decide : (0 : Fin 3) ≤ 1)
        (eqToHom (congrArg HoPoint.mk e₁₀))).1.trans rfl⟩
  obtain ⟨t', x', ht', hx', hh', hm'⟩ := MarkedDecalage.exists_pairPoints
    (Y := labelCells (model C) 1) (s := unitPoint (modelCells C) eM (1 : ℕ))
    (isSegalSpace_cells_row hM (1 : ℕ)) hY
    (fun j ↦ SSet.const (θ j)) (fun j ↦ SSet.const (k j))
    (fun j ↦ (SSet.const_comp _ _).trans (congrArg SSet.const (hfirst j)))
    (Fin.forall_fin_two.2 ⟨by
        rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const (hs₀.trans (congrArg (levelMap · (θ 0)) (by decide))), by
        rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const (hs₁.trans (congrArg (levelMap · (θ 1)) (by decide)))⟩)
    (by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const
        (ht₀.trans (e₁₀.symm.trans (congrArg (levelMap · (θ 1)) (by decide)))))
  let t := fun j ↦ SSet.yonedaEquiv (t' j)
  let x := fun j ↦ SSet.yonedaEquiv (x' j)
  have ev : ∀ {K L : SSet.{0}} {u : Δ[0] ⟶ K} {w : K ⟶ L} {z : L _⦋0⦌},
      u ≫ w = SSet.const z → w.app (op ⦋0⦌) (SSet.yonedaEquiv u) = z := fun {K L u w z} hz ↦
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hz).trans (SSet.yonedaEquiv_const _))
  have hθ := fun j ↦ ev (ht' j)
  have hk := fun j ↦ ev (hx' j)
  have hh := fun j ↦ (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hh' j)).trans (SSet.yonedaEquiv_comp _ _))
  have hm := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hm').trans (SSet.yonedaEquiv_comp _ _))
  exact ⟨t, x, hθ, hk, hh, hm⟩

include hC p in
/-- The pair at the cut circle is read in the cells of the functor of the model, at the value of
the circle. -/
theorem exists_read_circle
    {v : (coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) _⦋0⦌}
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsShiftedUpToPath g)
    {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ model C}
    {K₁ K₂ : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C}
    (hK₁₀ : cylinderStart joinCurves ≫ K₁ =
      Functor.whiskerLeft joinIndex (strictHom v) ≫ e ≫ g)
    (hK₁₁ : cylinderStop joinCurves ≫ K₁ = cylinderStart joinCurves ≫ K₂)
    (hK₂₁ : cylinderStop joinCurves ≫ K₂ = Functor.whiskerLeft joinIndex collapse ≫ W₀)
    (s : directionSimplices _⦋0⦌) :
    ∃ (e' : joinIndex ⋙ modelUnder C ⟶ model (decalage (modelCells C)))
      (g' : model (decalage (modelCells C)) ⟶ onLevels shiftLevels ⋙ model C),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
          Functor.whiskerLeft joinIndex (fromTotal (decalage (modelCells C))) ≫
            joinRestrict (decalage (modelCells C)) ∧
        SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g') ≫
            Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C))) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (modelShift C ≫
            Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C))) ∧
        SSet.π₀.mk ((EdgePairs.read W₀ 1).app (op ⦋0⦌) (topCurve collapse s)) =
          SSet.π₀.mk ((EdgePairs.read (e' ≫ g') 1).app (op ⦋0⦌)
            (((strictHom v ≫ underModel C).app (lineIndex 1 ⦋2⦌)).app (op ⦋0⦌)
              (((Extension.forgetColour _).app (DimensionOne.Index.mk 1 2)).app (op ⦋0⦌)
                (circleVertex capColour)))) := by
  obtain ⟨e', g', he', hg', hread⟩ := exists_modelReading hC p he hg
  let σ : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
    ((Extension.forgetColour _).app (DimensionOne.Index.mk 1 2)).app (op ⦋0⦌)
      (circleVertex capColour)
  have hcyl : SSet.π₀.mk
        ((EdgePairs.read (Functor.whiskerLeft joinIndex collapse ≫ W₀) 1).app (op ⦋0⦌) σ) =
      SSet.π₀.mk ((EdgePairs.read
        (Functor.whiskerLeft joinIndex (strictHom v) ≫ e ≫ g) 1).app (op ⦋0⦌) σ) := by
    rw [← hK₂₁, ← hK₁₀]
    refine (EdgePairs.π₀_mk_read_cylinder 1 K₂ σ).symm.trans ?_
    rw [← hK₁₁]
    exact (EdgePairs.π₀_mk_read_cylinder 1 K₁ σ).symm
  refine ⟨e', g', he', hg', ?_⟩
  refine (EdgePairs.π₀_mk_app_eq (collapse.app _ ≫ EdgePairs.read W₀ 1)
    (π₀_mk_curves_topArcs s)).trans ?_
  rw [← EdgePairs.read_whiskerLeft 1 collapse W₀]
  exact hcyl.trans (hread (strictHom v) 1 σ)

include hC p in
/-- **The pair of the cut circle.** Let cells on collapsed curves be joined by homotopies to the
strict values of a lifted theory. If two composable boxes name the coevaluation and the braided
evaluation of an exact pairing under the unit whose first object is realised at the value of the
point, the pair read at the cut circle lies in the component of the pair of these boxes. -/
theorem π₀_mk_read_topCurve
    {v : (coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) _⦋0⦌}
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsShiftedUpToPath g)
    {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ model C}
    {K₁ K₂ : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C}
    (hK₁₀ : cylinderStart joinCurves ≫ K₁ =
      Functor.whiskerLeft joinIndex (strictHom v) ≫ e ≫ g)
    (hK₁₁ : cylinderStop joinCurves ≫ K₁ = cylinderStart joinCurves ≫ K₂)
    (hK₂₁ : cylinderStop joinCurves ≫ K₂ = Functor.whiskerLeft joinIndex collapse ≫ W₀)
    (s : directionSimplices _⦋0⦌)
    (pp : (((modelCells C).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    letI hM : IsSymmetricMonoidalComplete (modelCells C) :=
      Local.isSymmetricMonoidalComplete_curry_model hC
    ∀ {X Y : gammaLevel (UnderUnits.diagram
        (U := fun r ↦ (⟨unitPoint (modelCells C) pp r⟩ : LabelBicat hM r))
        (Codiagonal.labelMap_unitPoint pp hM)) 1}
      (P : ExactPairing X Y),
    letI := (UnderUnits.segalDiagram (Codiagonal.labelMap_unitPoint pp hM)).monoidalCategory
    letI := (UnderUnits.segalDiagram (Codiagonal.labelMap_unitPoint pp hM)).symmetricCategory
    ∀ (_ : valueClass (strictHom v ≫ underModel C) (framesPoint 1) ≅
        (hoCat.map ((CobordismLow.DimensionOne.modelUnit
          (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))).obj
          ((realiseUnder pp hM (1 : ℕ)).obj X))
      {a b c : LabelBicat hM (1 : ℕ)}
      {G₀ : (⟨unitPoint (modelCells C) pp (1 : ℕ)⟩ : LabelBicat hM (1 : ℕ)) ⟶ a} {g₁ : a ⟶ b}
      {G₁ : (⟨unitPoint (modelCells C) pp (1 : ℕ)⟩ : LabelBicat hM (1 : ℕ)) ⟶ b} {g₂ : b ⟶ c}
      {G₂ : (⟨unitPoint (modelCells C) pp (1 : ℕ)⟩ : LabelBicat hM (1 : ℕ)) ⟶ c}
      (a₀ : @Iso (gammaLevel (UnderUnits.diagram (Codiagonal.labelMap_unitPoint pp hM)) 1) _
        ⟨a, G₀⟩ (𝟙_ _))
      (n : @Iso (gammaLevel (UnderUnits.diagram (Codiagonal.labelMap_unitPoint pp hM)) 1) _
        ⟨b, G₁⟩ (X ⊗ Y))
      (a₁ : @Iso (gammaLevel (UnderUnits.diagram (Codiagonal.labelMap_unitPoint pp hM)) 1) _
        ⟨c, G₂⟩ (𝟙_ _))
      {θ : Fin 2 → levelPoint (pinned (labelCells (model C) 1)) 2}
      {k : Fin 2 → ((pinned (labelCells (model C) 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
      (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
      (hs₀ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
      (ht₀ : edgeTarget (pinned (labelCells (model C) 1) _⦋1⦌) (k 0) = G₁.edge)
      (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
      (hs₁ : edgeSource (pinned (labelCells (model C) 1) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
      (ht₁ : edgeTarget (pinned (labelCells (model C) 1) _⦋1⦌) (k 1) = G₂.edge),
      homMk (X := ⟨a, G₀⟩) (Y := ⟨b, G₁⟩) g₁
          (triangleValue (h := isMarked_label hM (1 : ℕ)) (ω := θ 0) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
            (eqToHom (congrArg HoPoint.mk e₀₁))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀)) ≫ n.hom =
        a₀.hom ≫ P.coevaluation' →
      homMk (X := ⟨b, G₁⟩) (Y := ⟨c, G₂⟩) g₂
          (triangleValue (h := isMarked_label hM (1 : ℕ)) (ω := θ 1) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
            (eqToHom (congrArg HoPoint.mk e₁₁))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁)) ≫ a₁.hom =
        n.hom ≫ (β_ X Y).hom ≫ P.evaluation' →
      ∀ (y : (LaxSpan.pairs (labelCells (model C) 1)) _⦋0⦌),
        (∀ j, (LaxSpan.half _ j ≫ LaxSpan.triangle _).app (op ⦋0⦌) y =
          mapPoint (pinnedι _) (θ j)) →
        (∀ j, (LaxSpan.half _ j ≫ LaxSpan.square _).app (op ⦋0⦌) y =
          imageAt (pinnedι _) (k j)) →
        SSet.π₀.mk ((EdgePairs.read W₀ 1).app (op ⦋0⦌) (topCurve collapse s)) =
          SSet.π₀.mk y := by
  intro X Y P hv a b c G₀ g₁ G₁ g₂ G₂ a₀ n a₁ θ k e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁ hl hr y hyt hys
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hM : IsSymmetricMonoidalComplete (modelCells C) :=
    Local.isSymmetricMonoidalComplete_curry_model hC
  have hU := Codiagonal.isSymmetricMonoidalComplete_under hM
  -- the boxes, their simplex, and the pair read at it
  obtain ⟨t, x, hθ, hk, hh, hm⟩ := exists_modelPairPoints hC pp e₀₀ hs₀ ht₀ e₁₀ hs₁
  obtain ⟨e', g', he', hg', hread⟩ := exists_read_circle hC p he hg hK₁₀ hK₁₁ hK₂₁ s
  obtain ⟨S, E, hS, ⟨p₀, p₁, p₂, f, f', j₀, m, j₁, hf, hf', hfn, hfn'⟩, y', hy', hyt', hys'⟩ :=
    Codiagonal.exists_pairVertex pp hM 1 (modelCellsEval C) hF he' hg' t x
      (fun j ↦ (hh j).symm) hm hθ hk e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁
  -- its intervals are the halves of the circle of the pairing of the images
  obtain ⟨P', ra, rm, hra, hrb⟩ := Codiagonal.exists_realisedPairing pp hM P
  let R := realiseUnder pp hM (1 : ℕ)
  let M₁ : MonoidalCategory (hoCat ((Codiagonal.obj (decalage (modelCells C))).obj (1 : ℕ))) :=
    (CobordismLow.DualLink.segalDiagram_hoDiagram hU.1).monoidalCategory
  let : @SymmetricCategory (hoCat ((Codiagonal.obj (decalage (modelCells C))).obj (1 : ℕ))) _ M₁ :=
    (CobordismLow.DualLink.segalDiagram_hoDiagram hU.1).symmetricCategory
  have hcircle := π₀_mk_eq_circle_of_intervals hU
    (CobordismLow.DualLink.nonempty_inducedComparisons_hoDiagram hU.1)
    (strictHom v ≫ underModel C) capColour rfl S E hS f f' P' hv
    (j₀ ≪≫ R.mapIso a₀ ≪≫ ra) (m ≪≫ R.mapIso n ≪≫ rm) (j₁ ≪≫ R.mapIso a₁ ≪≫ ra) hf hf'
    (map_halves R j₀ m hfn a₀ n hl ra rm hra) (map_halves R m j₁ hfn' n a₁ hr rm ra hrb)
  refine hread.trans ((EdgePairs.π₀_mk_app_eq (EdgePairs.read (e' ≫ g') 1) hcircle.symm).trans
    (hy'.trans (congrArg SSet.π₀.mk (LaxSpan.point_ext (fun j ↦ ?_) fun j ↦ ?_))))
  · exact (hyt' j).trans (hyt j).symm
  · exact (hys' j).trans (hys j).symm

end CircleValue

end FusionFieldTheory
