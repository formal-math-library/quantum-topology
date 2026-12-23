/-
The marked plane and a plane beside it turned together.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GluePaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerSplit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading
import Canon.Lemmas.FactorizationHomology.PuncturePush

/-!
# Turns of the marked plane

A plane glued beside the mark, with the marked plane turned afterwards, is the marked plane and the
plane both turned, glued at the carried place. The three full turns are loops at identities.

* `FactorizationHomology.Bridge.turnBeside_glueDiscIn`: the relation between the turns.
* `markLoop`, `discLoop`, `besideLoop`: the full turns.
-/

universe u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface FactorizationHomology.Surface

theorem planeRot_planeRadial (c : ℝ) {a : IncreasingMap} (ha : ExtendsToOrigin a) :
    planeRot.{u} c ≫ planeRadial a ha = planeRadial a ha ≫ planeRot c :=
  planeComplexMap_injective (by
    rw [planeComplexMap_comp, planeComplexMap_comp, planeComplexMap_planeRot,
      planeComplexMap_planeRadial]
    funext z
    simp only [Function.comp_apply, radialScale, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_smul_comm])

theorem rotatePunctured_radialPunctured (c : ℝ) (a : IncreasingMap) :
    rotatePunctured.{u} c ≫ radialPunctured a = radialPunctured a ≫ rotatePunctured c :=
  punctured_hom_ext fun x => by
    simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured,
      puncturedCoord_rotatePunctured, radialScale, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_smul_comm]

/-- The marked plane turned about its mark. -/
abbrev markedRot (c : ℝ) : markedPlane.{u} ⟶ markedPlane :=
  markedEnd (planeRot c) (forget_map_planeRot_zero c)

theorem hits_markedRot (c : ℝ) :
    ∀ q ∈ markedPlane.{u}.marks, q ∈ range (MarkedPointSurface.forget.map (markedRot c)) :=
  fun _ hq => ⟨ModelDisk.ofPlane 0,
    (forget_map_planeRot_zero c).trans (Finset.mem_singleton.1 hq).symm⟩

/-- The marked plane turned about its mark, as a family. -/
def turnMark (c : ℝ) : markedOne markedPlane.{w + 1} ⟶ markedOne markedPlane :=
  coveredSingle.map (X := ⟨markedPlane⟩) (Y := ⟨markedPlane⟩) ⟨markedRot c, hits_markedRot c⟩

/-- The marked plane and a plane beside it, both turned. -/
def turnBeside (c : ℝ) : markedPair markedPlane.{w + 1} plane ⟶ markedPair markedPlane plane :=
  pairMap (markedRot c) (unmarkedFunctor.map (planeRot c)) (hits_markedRot c) (hits_unmarked _)

/-- **Turning after gluing** is turning both and gluing at the carried place. -/
theorem turnBeside_glueDiscIn (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (c : ℝ) :
    turnBeside c ≫ glueDiscIn (turned g c) = glueDiscIn g ≫ turnMark c := by
  rw [show glueDiscIn (turned g c) = _ from pairMap_inHom _ _ _ _ inSeparated_glueIn,
    show glueDiscIn g = _ from pairMap_inHom _ _ _ _ inSeparated_glueIn]
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component
      (markedPair markedPlane.{w + 1} plane).fam (markedOne markedPlane).fam (0 : Fin 2)))
      (Subtype.ext (planeRot_planeRadial c extendsToOrigin_innerRadial))
  · refine congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component
      (markedPair markedPlane.{w + 1} plane).fam (markedOne markedPlane).fam (1 : Fin 2)))
      (Subtype.ext ?_)
    change planeRot c ≫ (turned g c ≫ radialPunctured _) ≫ puncturedIncl =
      ((g ≫ radialPunctured _) ≫ puncturedIncl) ≫ planeRot c
    simp only [turned, Category.assoc]
    rw [← Category.assoc (planeRot c), planeRot_comp, add_neg_cancel, planeRot_zero,
      Category.id_comp, ← Category.assoc (rotatePunctured c), rotatePunctured_radialPunctured,
      Category.assoc, rotatePunctured_incl]

theorem turnMark_eq_id {c : ℝ} (h : planeRot.{w + 1} c = 𝟙 _) : turnMark.{w} c = 𝟙 _ :=
  (congrArg (fun f => coveredSingle.map (X := ⟨markedPlane⟩) (Y := ⟨markedPlane⟩) f)
    (Subtype.ext (Subtype.ext h))).trans (coveredSingle.map_id ⟨markedPlane⟩)

theorem turnBeside_eq_id {c : ℝ} (h : planeRot.{w + 1} c = 𝟙 _) : turnBeside.{w} c = 𝟙 _ :=
  (pairMap_congr (Subtype.ext h) ((congrArg unmarkedFunctor.map h).trans
    (unmarkedFunctor.map_id _)) _ _ _ _).trans (pairMap_id _ _)

theorem planeRot_two_pi_mul_zero : planeRot.{u} (2 * π * ((0 : unitInterval) : ℝ)) = 𝟙 _ := by
  simp [planeRot_zero]

theorem planeRot_two_pi_mul_one : planeRot.{u} (2 * π * ((1 : unitInterval) : ℝ)) = 𝟙 _ := by
  simp [planeRot_two_pi]

/-- The marked plane turned once round anticlockwise. -/
def markLoop : Path (𝟙 (markedOne markedPlane.{w + 1})) (𝟙 _) where
  toFun t := turnMark (2 * π * t)
  continuous_toFun := (continuous_coveredSingle_map _ _).comp (continuous_induced_rng.2
    ((continuous_planeRot.comp (by fun_prop)).subtype_mk _))
  source' := turnMark_eq_id planeRot_two_pi_mul_zero
  target' := turnMark_eq_id planeRot_two_pi_mul_one

/-- A plane without mark turned once round anticlockwise. -/
def discLoop : Path (𝟙 (markedOne plane.{w + 1})) (𝟙 _) where
  toFun t := unmarkedOne.map (planeRot (2 * π * t))
  continuous_toFun := (continuous_unmarkedOne _ _).comp (continuous_planeRot.comp (by fun_prop))
  source' := (congrArg unmarkedOne.map planeRot_two_pi_mul_zero).trans (unmarkedOne.map_id _)
  target' := (congrArg unmarkedOne.map planeRot_two_pi_mul_one).trans (unmarkedOne.map_id _)

/-- The marked plane and a plane beside it both turned once round anticlockwise. -/
def besideLoop : Path (𝟙 (markedPair markedPlane.{w + 1} plane)) (𝟙 _) where
  toFun t := turnBeside (2 * π * t)
  continuous_toFun := continuous_pairMap _ _
    ((continuous_planeRot.comp (by fun_prop)).subtype_mk _)
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_planeRot.comp (by fun_prop))) _ _
  source' := turnBeside_eq_id planeRot_two_pi_mul_zero
  target' := turnBeside_eq_id planeRot_two_pi_mul_one

theorem besideLoop_fst (t : unitInterval) :
    besideLoop.{w} t ≫ inertTo (markedPair markedPlane plane) (0 : Fin 2) =
      inertTo (markedPair markedPlane plane) (0 : Fin 2) ≫ markLoop t :=
  (comp_inertTo_pairMap _ _ (hits_markedRot _) (hits_unmarked _)).1

theorem besideLoop_snd (t : unitInterval) :
    besideLoop.{w} t ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2) =
      inertTo (markedPair markedPlane plane) (1 : Fin 2) ≫ discLoop t :=
  (comp_inertTo_pairMap _ _ (hits_markedRot _) (hits_unmarked _)).2

/-- Gluing a plane beside the mark carries both turns to the turn of the marked plane. -/
theorem besideLoop_glueDiscIn (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (t : unitInterval) :
    besideLoop t ≫ (turnLoop g).map continuous_glueDiscIn t = glueDiscIn g ≫ markLoop t := by
  change turnBeside (2 * π * t) ≫ glueDiscIn (turned g ((1 - (t : ℝ)) * 0 + t * (2 * π))) =
    glueDiscIn g ≫ turnMark (2 * π * t)
  rw [← turnBeside_glueDiscIn, mul_zero, zero_add, mul_comm (t : ℝ)]

end FactorizationHomology.Bridge

end
