import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.HigherCat.SingularAction
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Turn
import Canon.Topology.RotationGroup

/-!
# Rotations and curves coloured by directions

Rotations of the plane act on the nonzero vectors, hence on the colours of coloured curves, and
taking products with the interval is equivariant from these to the bordisms with a frame as
field.  So restriction of theories to coloured curves is equivariant, and a theory that forgets
the colours is fixed by the rotations.

## Main definitions

* `FusionFieldTheory.TwoDim.curveSource`: framed curves and simplices of directions, read in two
  directions, with the action `FusionFieldTheory.TwoDim.curveSourceModObj` on the directions.
* `FusionFieldTheory.TwoDim.curveProduct`: their products with the interval.
* `FusionFieldTheory.TwoDim.restrictCurves C`: restriction of theories to coloured curves.
* `FusionFieldTheory.TwoDim.constantColour C`: theories that forget the colours.

## Main results

* `FusionFieldTheory.TwoDim.isModHom_restrictCurves`
* `FusionFieldTheory.TwoDim.smulApp_constantColour`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (stdRestrict)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredPairing colouredFrameType
  suspFrame suspension)
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory.TwoDim

attribute [local instance] framesModObj framesIsModHom

/-- The simplicial group of the rotations of the plane. -/
abbrev planeRotations : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)

/-- A rotated nonzero vector. -/
def rotateDirection (g : Matrix.rotationGroup 2) (b : Directions) : Directions :=
  ⟨g.1.1.mulVec b.1, fun h ↦ b.2 (by
    calc b.1 = (g.1⁻¹ * g.1 : Matrix.orthogonalGroup (Fin 2) ℝ).1.mulVec b.1 := by
          rw [inv_mul_cancel, Submonoid.coe_one, Matrix.one_mulVec]
      _ = 0 := by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩

/-- Rotations act on the nonzero vectors of the plane. -/
@[reducible]
def directionAction : MulAction (Matrix.rotationGroup 2) Directions where
  smul := rotateDirection
  one_smul b := Subtype.ext (Matrix.one_mulVec b.1)
  mul_smul g h b := Subtype.ext (Matrix.mulVec_mulVec b.1 g.1.1 h.1.1).symm

attribute [local instance] directionAction

/-- Rotations move nonzero vectors continuously. -/
theorem continuousSMul_directions : ContinuousSMul (Matrix.rotationGroup 2) Directions :=
  ⟨((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).matrix_mulVec
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

attribute [local instance] continuousSMul_directions

/-- The product with the interval over a rotated colour has the rotated frame. -/
theorem suspFrame_rotateDirection (g : Matrix.rotationGroup 2) (e : Fin 1 → Ambient 1)
    (b : Directions) :
    suspFrame (e, g • b) = Canon.frameSMul g.1 (suspFrame (e, b)) := by
  obtain ⟨h₁₁, h₀₁, hone⟩ := rotationGroup_two_entries g
  have h₁₀ : g.1.1 1 0 = -g.1.1 0 1 := by rw [h₀₁, neg_neg]
  rw [show g.1.1 1 0 * g.1.1 1 0 = g.1.1 0 1 * g.1.1 0 1 by rw [h₁₀, neg_mul_neg]] at hone
  have hd := (CobordismLow.Slices.sq_add_sq_pos b).ne'
  have hb : ∀ i, (g • b : Directions).1 i = g.1.1 i 0 * b.1 0 + g.1.1 i 1 * b.1 1 := fun i ↦ by
    change g.1.1.mulVec b.1 i = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hn : (g • b : Directions).1 0 ^ 2 + (g • b : Directions).1 1 ^ 2 =
      b.1 0 ^ 2 + b.1 1 ^ 2 := by
    rw [hb, hb, h₁₁, h₁₀]
    linear_combination (b.1 0 ^ 2 + b.1 1 ^ 2) * hone
  have hc : ∀ i, ![(g • b : Directions).1 1, -(g • b : Directions).1 0] i =
      g.1.1 i 0 * b.1 1 + g.1.1 i 1 * -b.1 0 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (g • b : Directions).1 1 = _
      rw [hb, h₁₁, h₁₀]
      ring
    · show -(g • b : Directions).1 0 = _
      rw [hb, h₁₁, h₁₀]
      ring
  funext j
  simp only [Canon.frameSMul, Fin.sum_univ_two, suspFrame, hn, hc]
  refine Prod.ext (funext fun q ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp
    field_simp
  · simp
    field_simp
  · simp [hb]

/-- Framed curves and simplices of directions, read in two directions. -/
abbrev curveSource : CobordismLow.Local.Diagram 2 :=
  forgetLast ⋙ (Functor.uncurry.obj (PBordFrGamma 1 1) ⊗ (Functor.const _).obj directionSimplices)

/-- The rotations act on the pairs through the directions. -/
@[reducible]
def curveSourceModObj (d : CobordismLow.Local.Index 2) :
    ModObj planeRotations (curveSource.obj d) where
  smul :=
    { app := fun c ↦ ↾fun z ↦ (z.2.1, smulApp planeRotations directionSimplices z.1 z.2.2)
      naturality := fun c c' θ ↦ by
        ext ⟨g, x, u⟩
        exact Prod.ext rfl (map_smulApp planeRotations directionSimplices θ g u).symm }
  one_smul := by
    ext c ⟨u, x, v⟩
    exact Prod.ext rfl (oneApp_smulApp planeRotations directionSimplices v)
  mul_smul := by
    ext c ⟨⟨g, h⟩, x, v⟩
    exact Prod.ext rfl (mulApp_smulApp planeRotations directionSimplices g h v)

attribute [local instance] curveSourceModObj

/-- The maps of the pairs are equivariant. -/
theorem curveSourceIsModHom (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    IsModHom planeRotations (curveSource.map f) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ ↦ rfl

attribute [local instance] curveSourceIsModHom

/-- The rotations act on the bordisms with a frame of the plane as field. -/
@[reducible]
def planeFramesModObj (d : CobordismLow.Local.Index 2) :
    ModObj planeRotations ((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d) :=
  extSing.compHom (Matrix.rotationGroup.inclusion 2) _

attribute [local instance] planeFramesModObj

/-- The maps of the bordisms with a frame of the plane are equivariant. -/
theorem planeFramesIsModHom (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    IsModHom planeRotations ((CobordismLow.Opens.fieldBord (frameType 2 2)).map f) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun L g x ↦
    (isModHom_iff_smulApp _ _ _ _).1 (framesIsModHom d d' f) L
      ((extSing.map (Matrix.rotationGroup.inclusion 2 :
        C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app L g) x

attribute [local instance] planeFramesIsModHom

/-- Coloured curves times the interval, as bordisms with a frame as field. -/
def curveProduct : curveSource ⟶ CobordismLow.Opens.fieldBord (frameType 2 2) :=
  Functor.whiskerLeft forgetLast (colouredPairing Directions) ≫ suspension ≫ (framesIso 2).hom

/-- Products with the interval are equivariant for the rotations. -/
theorem isModHom_curveProduct (d : CobordismLow.Local.Index 2) :
    IsModHom planeRotations (curveProduct.app d) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g z ↦ ?_
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦
    suspFrame_rotateDirection
      (stdRestrict (P := Matrix.rotationGroup 2) g p.2) _ _

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The rotations act on theories of bordisms with a frame of the plane. -/
@[reducible]
def planeTheoryModObj :
    ModObj planeRotations
      (coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2)) (Functor.uncurry.obj C)) :=
  coherentNat.modObj planeRotations _ _

/-- The rotations act on theories of coloured curves. -/
@[reducible]
def curveTheoryModObj :
    ModObj planeRotations (coherentNat curveSource (Functor.uncurry.obj C)) :=
  coherentNat.modObj planeRotations _ _

/-- The action of the rotations on theories of bordisms with a frame is the one of the orthogonal
group through the inclusion. -/
theorem planeTheoryModObj_eq :
    planeTheoryModObj C =
      @extSing.compHom _ _ _ _ _ _ _ _ (Matrix.rotationGroup.inclusion 2) _
        (fieldModelModObj C) := by
  refine ModObj.ext _ _ ?_
  ext L ⟨g, φ⟩
  refine Subtype.ext (funext fun m ↦ funext fun σ ↦ ?_)
  ext c x
  rfl

/-- Restriction of theories to coloured curves. -/
def restrictCurves :
    coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⟶
      coherentNat curveSource (Functor.uncurry.obj C) :=
  coherentNat.precomp curveProduct _

/-- **Restriction to coloured curves is equivariant for the rotations.** -/
theorem isModHom_restrictCurves :
    letI := planeTheoryModObj C
    letI := curveTheoryModObj C
    IsModHom planeRotations (restrictCurves C) := by
  have := isModHom_curveProduct
  exact CobordismLow.PairOrbit.isModHom_precomp (G := planeRotations) curveProduct _

/-- The change of model is equivariant for the rotations. -/
theorem isModHom_fromFieldModel_plane :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    letI := planeTheoryModObj C
    IsModHom planeRotations (fromFieldModel C) := by
  rw [planeTheoryModObj_eq C]
  exact isModHom_fromFieldModel_compHom C (Matrix.rotationGroup.inclusion 2)

/-- Theories of framed curves as theories of coloured curves that forget the colours. -/
def constantColour :
    coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)) (Functor.uncurry.obj C) ⟶
      coherentNat curveSource (Functor.uncurry.obj C) :=
  coherentNat.precomp (Functor.whiskerLeft forgetLast
    (fst (Functor.uncurry.obj (PBordFrGamma 1 1)) ((Functor.const _).obj directionSimplices))) _

/-- **A theory that forgets the colours is fixed by the rotations.** -/
theorem smulApp_constantColour {L : SimplexCategoryᵒᵖ} (g : planeRotations.obj L)
    (φ : (coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)).obj L) :
    letI := curveTheoryModObj C
    smulApp planeRotations (coherentNat curveSource (Functor.uncurry.obj C)) g
        ((constantColour C).app L φ) = (constantColour C).app L φ := by
  refine Subtype.ext (funext fun m ↦ funext fun σ ↦ ?_)
  ext c x
  rfl

/-- The vertices of the theories that forget the colours are fixed by the rotations. -/
theorem smulApp_constantColour_vertex
    (φ : (coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c) :
    letI := curveTheoryModObj C
    smulApp planeRotations (coherentNat curveSource (Functor.uncurry.obj C)) g
        ((coherentNat curveSource (Functor.uncurry.obj C)).map (c.unop.const ⦋0⦌ 0).op
          ((constantColour C).app (op ⦋0⦌) φ)) =
      (coherentNat curveSource (Functor.uncurry.obj C)).map (c.unop.const ⦋0⦌ 0).op
        ((constantColour C).app (op ⦋0⦌) φ) := by
  rw [← NatTrans.naturality_apply]
  exact smulApp_constantColour C g _

end FusionFieldTheory.TwoDim
