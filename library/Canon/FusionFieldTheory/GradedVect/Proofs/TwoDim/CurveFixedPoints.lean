import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Cover
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.FusionFieldTheory.Proofs.FixedPoints.Cofree
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Turn
import Canon.FusionFieldTheory.Proofs.Rotation.Evaluation

/-!
# Theories of coloured curves as families of objects over the rotations

The directions are one orbit of the rotations of the plane, up to homotopy.  For a target with
duals a theory of coloured curves is thus given by the values at the base colour of its
translates: its adjunct into the maps from the rotations to the objects is a weak equivalence.
So the rotation fixed points of these theories are the objects.

## Main definitions

* `FusionFieldTheory.TwoDim.orbitDirection`: the base direction moved back by a rotation.
* `FusionFieldTheory.TwoDim.orbitValues C`: the values at the base colour of the translates.

## Main results

* `FusionFieldTheory.TwoDim.isWeakEquivalence_orbitDirection`
* `FusionFieldTheory.TwoDim.isWeakEquivalence_orbitValues`
* `FusionFieldTheory.TwoDim.isWeakEquivalence_forget_evalBase`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat HigherBord Canon.Bordism
open CobordismLow (objectIndex)
open CobordismLow.Slices (Directions directionSimplices baseDirection elementMap)

noncomputable section

namespace FusionFieldTheory.TwoDim

attribute [local instance] directionAction continuousSMul_directions curveSourceModObj
  curveSourceIsModHom

/-- The base direction moved back by a rotation. -/
def backwardsBase : C(Matrix.rotationGroup 2, Directions) :=
  ⟨fun g ↦ g⁻¹ • baseDirection, continuous_inv.smul continuous_const⟩

/-- A direction as a complex number, the last coordinate real. -/
def directionComplex : C(Directions, ℂ) where
  toFun b := ⟨b.1 1, b.1 0⟩
  continuous_toFun := Continuous.congr
    ((Complex.continuous_ofReal.comp
        ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
        ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)).mul continuous_const))
    fun b : Directions ↦ show (b.1 1 : ℂ) + (b.1 0 : ℂ) * Complex.I = ⟨b.1 1, b.1 0⟩ from
      Complex.ext (by simp) (by simp)

/-- Directions are nonzero complex numbers. -/
theorem directionComplex_ne_zero (b : Directions) : directionComplex b ≠ 0 := fun h ↦
  b.2 (funext (Fin.forall_fin_two.2 ⟨(congrArg Complex.im h :), (congrArg Complex.re h :)⟩))

/-- The complex number of norm one with the given direction. -/
def directionNumber : C(Directions, Circle) where
  toFun b := ⟨‖directionComplex b‖⁻¹ • directionComplex b, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (directionComplex_ne_zero b))])⟩
  continuous_toFun := Continuous.subtype_mk ((Continuous.inv₀ directionComplex.continuous.norm
    fun b ↦ norm_ne_zero_iff.2 (directionComplex_ne_zero b)).smul directionComplex.continuous) _

/-- The base direction moved back by the rotation of a complex number of norm one. -/
theorem backwardsBase_circleRotation (z : Circle) :
    (backwardsBase (circleRotationHomeomorph z)).1 = ![(z : ℂ).im, (z : ℂ).re] := by
  change ((circleRotationHomeomorph z)⁻¹ : Matrix.rotationGroup 2).1.1.mulVec baseDirection.1 = _
  funext i
  fin_cases i <;>
    simp [circleRotationHomeomorph, baseDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    rfl

/-- The base direction moved back by rotations, as a homotopy equivalence of the rotations with
the directions. -/
def backwardsBaseEquiv : ContinuousMap.HomotopyEquiv (Matrix.rotationGroup 2) Directions where
  toFun := backwardsBase
  invFun := (circleRotationHomeomorph : C(Circle, Matrix.rotationGroup 2)).comp directionNumber
  left_inv := by
    suffices h : ((circleRotationHomeomorph : C(Circle, Matrix.rotationGroup 2)).comp
        directionNumber).comp backwardsBase = ContinuousMap.id _ from
      h ▸ ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun g ↦ ?_
    obtain ⟨z, rfl⟩ := circleRotationHomeomorph.surjective g
    refine congrArg circleRotationHomeomorph (Circle.ext ?_)
    change ‖directionComplex (backwardsBase _)‖⁻¹ • directionComplex (backwardsBase _) = _
    rw [show directionComplex (backwardsBase (circleRotationHomeomorph z)) = (z : ℂ) from
      Complex.ext (congrFun (backwardsBase_circleRotation z) 1 :)
        (congrFun (backwardsBase_circleRotation z) 0 :), Circle.norm_coe, inv_one, one_smul]
  right_inv := by
    have hn : ∀ b, 0 < ‖directionComplex b‖⁻¹ := fun b ↦
      inv_pos.2 (norm_pos_iff.2 (directionComplex_ne_zero b))
    have hc : Continuous fun b ↦ ‖directionComplex b‖⁻¹ :=
      directionComplex.continuous.norm.inv₀ fun b ↦ (inv_pos.1 (hn b)).ne'
    refine ⟨{
      toFun := fun tb ↦ ⟨((1 - (tb.1 : ℝ)) * ‖directionComplex tb.2‖⁻¹ + tb.1) • tb.2.1,
        smul_ne_zero ?_ tb.2.2⟩
      continuous_toFun := ?_
      map_zero_left := fun b ↦ ?_
      map_one_left := fun b ↦ Subtype.ext ?_ }⟩
    · obtain ⟨⟨t, ht₀, ht₁⟩, b⟩ := tb
      rcases eq_or_lt_of_le ht₀ with rfl | ht
      · simpa using (hn b).ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht₁) (hn b).le) ht).ne'
    · exact (Continuous.smul
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hc.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    · refine Subtype.ext (Eq.trans ?_ (backwardsBase_circleRotation (directionNumber b)).symm)
      change ((1 - (0 : ℝ)) * ‖directionComplex b‖⁻¹ + 0) • b.1 =
        ![(‖directionComplex b‖⁻¹ • directionComplex b).im,
          (‖directionComplex b‖⁻¹ • directionComplex b).re]
      funext i
      fin_cases i <;> simp <;> exact Or.inl rfl
    · simp

/-- The base direction moved back by a rotation, on simplices. -/
def orbitDirection : planeRotations ⟶ directionSimplices :=
  extSing.map backwardsBase

/-- The base direction moved back by rotations gives a weak equivalence onto the directions. -/
theorem isWeakEquivalence_orbitDirection : HigherCat.IsWeakEquivalence orbitDirection := by
  refine (Bridge.isWeakEquivalence_iff _).1 ?_
  have hn : orbitDirection ≫ extSing.toSing Directions =
      extSing.toSing (Matrix.rotationGroup 2) ≫
        TopCat.toSSet.map (TopCat.ofHom backwardsBase) := rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_toSing Directions))).1 ?_
  rw [hn]
  exact ((Bridge.isWeakEquivalence_iff _).2
    (CobordismLow.isWeakEquivalence_toSing (Matrix.rotationGroup 2))).comp
      (Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (Matrix.rotationGroup 2))
        (Y := TopCat.of Directions) backwardsBaseEquiv)

/-- The points with all colours among the coloured curves. -/
def curvePointColours :
    CobordismLow.Local.corep (objectIndex 2) ⋙ tensorRight directionSimplices ⟶ curveSource :=
  Functor.whiskerRight CobordismLow.Slices.pointCurves (tensorRight directionSimplices) ≫
    CobordismLow.Slices.colourPoints Directions

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The values at the base colour of the translates of a theory of coloured curves. -/
def orbitValues :
    coherentNat curveSource (Functor.uncurry.obj C) ⟶
      (ihom planeRotations).obj ((Functor.uncurry.obj C).obj (objectIndex 2)) :=
  letI := curveTheoryModObj C
  curry (ModObj.smul (M := planeRotations) (X := coherentNat curveSource (Functor.uncurry.obj C))
    ≫ evalBase C)

/-- The values of theories of coloured curves on the points with all colours. -/
def colourValues :
    directionSimplices ⊗ coherentNat curveSource (Functor.uncurry.obj C) ⟶
      Canon.mapSpace (CobordismLow.Local.corep (objectIndex 2)) (CobordismLow.Local.model C) :=
  Rotation.familyValue (C := Functor.uncurry.obj C) curvePointColours

/-- Maps out of the point in two directions, as objects. -/
def pointObjects :
    Canon.mapSpace (CobordismLow.Local.corep (objectIndex 2)) (CobordismLow.Local.model C) ⟶
      (Functor.uncurry.obj C).obj (objectIndex 2) :=
  (Bridge.coherentNatIso (CobordismLow.Local.corep (objectIndex 2)) (Functor.uncurry.obj C)).inv ≫
    coherentNat.evalAt (F := CobordismLow.Local.corep (objectIndex 2))
      (G := Functor.uncurry.obj C) (objectIndex 2) (𝟙 (objectIndex 2))

/-- At the base direction the value on the points with all colours is the value at the base
colour. -/
theorem colourValues_base :
    lift (SSet.const (ContinuousMap.const (ExtSimplex 0) baseDirection :
        directionSimplices _⦋0⦌)) (𝟙 _) ≫ colourValues C ≫ pointObjects C = evalBase C := by
  have h : lift (SSet.const (ContinuousMap.const (ExtSimplex 0) baseDirection :
        directionSimplices _⦋0⦌)) (𝟙 _) ≫ colourValues C =
      (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
        Canon.mapSpace.precomp (elementMap (F := curveSource) basePair)
          (CobordismLow.Local.model C) := by
    refine Canon.mapSpace.homEquiv.injective ?_
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ?_)
    ext ⟨x, r⟩
    rfl
  rw [← Category.assoc, h, pointObjects, Category.assoc, ← Category.assoc
    (Canon.mapSpace.precomp _ _), ← Category.assoc, ← Bridge.precomp_eq, evalBase,
    CobordismLow.Slices.precomp_elementMap_evalAt]

/-- An action followed by a value at a fixed point is the value at a moved point, when it is so
pointwise. -/
theorem act_comp_lift {G D X Y Z : SSet.{0}} (o : G ⟶ D) (act : G ⊗ X ⟶ X) (b : X ⟶ D)
    (v : D ⊗ X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (r : X.obj L),
      v.app L (b.app L (act.app L (g, r)), act.app L (g, r)) = v.app L (o.app L g, r)) :
    act ≫ lift b (𝟙 X) ≫ v ≫ p = o ▷ X ≫ v ≫ p := by
  ext L ⟨g, r⟩
  exact congrArg (p.app L) (h L g r)

/-- The value of a translate is the value at the direction moved back. -/
theorem smul_evalBase :
    letI := curveTheoryModObj C
    ModObj.smul (M := planeRotations) (X := coherentNat curveSource (Functor.uncurry.obj C)) ≫
        evalBase C =
      orbitDirection ▷ _ ≫ colourValues C ≫ pointObjects C := by
  let _ := curveTheoryModObj C
  rw [← colourValues_base C]
  exact act_comp_lift _ _ _ _ _ fun L g r ↦
    Rotation.familyValue_smulApp planeRotations curvePointColours (fun _ _ _ _ _ ↦ rfl) L g _ r

variable {C}

/-- Families of maps out of the point are maps from the parameters to such maps. -/
theorem isIso_curry_tensorEquiv {J : Type} [SmallCategory J] (X Z : J ⥤ SSet.{0})
    (K : SSet.{0}) : IsIso (curry (Canon.mapSpace.tensorEquiv X Z K _ (𝟙 _))) := by
  refine ⟨(Canon.mapSpace.tensorEquiv X Z K _).symm (uncurry (𝟙 _)),
    (Canon.mapSpace.tensorEquiv X Z K _).injective ?_, ?_⟩
  · rw [CobordismLow.MappingTensor.tensorEquiv_naturality, Equiv.apply_symm_apply,
      ← uncurry_natural_left, Category.comp_id, uncurry_curry]
  · rw [← curry_natural_left, ← CobordismLow.MappingTensor.tensorEquiv_naturality,
      Category.comp_id, Equiv.apply_symm_apply, curry_uncurry]

/-- For a target with duals the values on the points with all colours determine the theories. -/
theorem isWeakEquivalence_curry_colourValues (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) : HigherCat.IsWeakEquivalence (curry (colourValues C)) := by
  let M := CobordismLow.Local.model C
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  let ψ := (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
    Canon.mapSpace.precomp curvePointColours M
  have e : colourValues C = Canon.mapSpace.tensorEquiv (CobordismLow.Local.corep (objectIndex 2))
      M directionSimplices _ ψ := by
    refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_))
    rw [Canon.mapSpace.homEquiv_tensorEquiv]
    exact NatTrans.congr_app (Equiv.apply_symm_apply Canon.mapSpace.homEquiv
      (Rotation.familyEvaluation (C := Functor.uncurry.obj C) curvePointColours)) j
  have hψ : curry (colourValues C) = ψ ≫ curry (Canon.mapSpace.tensorEquiv
      (CobordismLow.Local.corep (objectIndex 2)) M directionSimplices _ (𝟙 _)) := by
    rw [e, ← curry_natural_left, ← CobordismLow.MappingTensor.tensorEquiv_naturality,
      Category.comp_id]
  have := isIso_curry_tensorEquiv (CobordismLow.Local.corep (objectIndex 2)) M directionSimplices
  have := CobordismLow.Slices.isIso_pointCurves
  rw [hψ]
  refine ((HigherCat.isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1 ?_)
    ).comp (HigherCat.isWeakEquivalence_of_isIso _)
  rw [curvePointColours, Canon.mapSpace.precomp_comp]
  exact (CobordismLow.Slices.isWeakEquivalence_precomp_colourPoints Directions hC hd).comp
    ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence hT)

/-- **For a target with duals a theory of coloured curves is given by the values at the base
colour of its translates.** -/
theorem isWeakEquivalence_orbitValues (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    HigherCat.IsWeakEquivalence (orbitValues C) := by
  let G := Functor.uncurry.obj C
  have hK : ∀ d, SSet.KanComplex (G.obj d) := fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have : SSet.KanComplex (Canon.mapSpace (CobordismLow.Local.corep (objectIndex 2))
      (CobordismLow.Local.model C)) := Canon.mapSpace.kanComplex
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
  have := hK (objectIndex 2)
  have hp : HigherCat.IsWeakEquivalence (pointObjects C) :=
    (HigherCat.isWeakEquivalence_of_isIso _).comp (UniversalElement.isWeakEquivalence_evalAt
      (P := coyoneda.obj (op (objectIndex 2)))
      { elt := 𝟙 _
        arrow := fun p ↦ p
        map_arrow := fun p ↦ Category.id_comp p
        arrow_map := fun f ↦ Category.id_comp f } G)
  have e : orbitValues C = curry (colourValues C) ≫
      (ihom directionSimplices).map (pointObjects C) ≫
        (MonoidalClosed.pre orbitDirection).app _ := by
    rw [orbitValues, smul_evalBase, ← curry_pre_app, curry_natural_right, Category.assoc]
  rw [e]
  exact (isWeakEquivalence_curry_colourValues hC hd).comp
    (((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map
      (L := directionSimplices) ((Bridge.isWeakEquivalence_iff _).2 hp))).comp
        (isWeakEquivalence_orbitDirection.pre_app _))

/-- **For a target with duals the rotation fixed points of theories of coloured curves are
objects**, by the value at the base colour. -/
theorem isWeakEquivalence_forget_evalBase (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    letI := curveTheoryModObj C
    HigherCat.IsWeakEquivalence (homotopyFixedPoints.forget planeRotations
      (coherentNat curveSource (Functor.uncurry.obj C)) ≫ evalBase C) := by
  let _ := curveTheoryModObj C
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  have := hK (objectIndex 2)
  exact isWeakEquivalence_forget_comp_of_adjunct (evalBase C)
    (isWeakEquivalence_orbitValues hC hd)

end FusionFieldTheory.TwoDim
