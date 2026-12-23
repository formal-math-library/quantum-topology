/-
The twists of the tubes and of the joining tubes of the standard model are Dehn twists.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.FrobeniusatorCurve
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SmoothTwistCurves
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.RowPieces
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardGenus
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The twists of the standard model

For an input of the circle the paragraphs of the twists of the tubes of a torus and of the tube
joining two tori, placed in a closed row, have for values mapping cylinders of Dehn twists, all of
one handedness: about the meridians of the handles and about the curves of the junctions.

## Main results

* `BordismPresentation.Action.exists_isPieceAut_insertHom`: an inserted loop turns a seam collar.
* `BordismPresentation.Action.exists_isDehnTwist_leftTubePara`,
  `exists_isDehnTwist_rightTubePara`: the meridians.
* `BordismPresentation.Action.exists_isDehnTwist_joinTubePara_of_isotopic`: the junctions.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A one)

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.MappingClass
open BordismPresentation.Generation (componentMeridian componentHandle handleMeridian legLevel
  closedComponentSentence dataBordism IsInteriorPiece splitPiece mergePiece middleSeam junctionCurve
  IsotopicFixingEnds)

variable {X Y Z : CobBicat 1}

/-- The turn of a disjoint union of cylinders by turns of the summands. -/
abbrev factorTurn (D : CollarDiffeo (cylinder X.as) (cylinder X.as))
    (D' : CollarDiffeo (cylinder Y.as) (cylinder Y.as)) :
    CollarDiffeo (cylinder (X.as.sum Y.as)) (cylinder (X.as.sum Y.as)) :=
  (cylinderSumIso X.as Y.as).symm.trans ((D.sum D').trans (cylinderSumIso X.as Y.as))

/-- Loops which are mapping cylinders act on the two factors by a mapping cylinder. -/
theorem factorLoop_ofDiffeo {x : 𝟙 X ⟶ 𝟙 X} {y : 𝟙 Y ⟶ 𝟙 Y}
    {D : CollarDiffeo (cylinder X.as) (cylinder X.as)}
    {D' : CollarDiffeo (cylinder Y.as) (cylinder Y.as)} (hx : x = Class.ofDiffeo D)
    (hy : y = Class.ofDiffeo D') :
    ModularObjectData.factorLoop (N := BordismBicat 1) x y =
      Class.ofDiffeo (factorTurn D D') := by
  subst hx hy
  refine (congrArg (fun i => Iso.inv i ≫ tensorMap₂ (BordismBicat 1).monoidal.tensor
    (Class.ofDiffeo D) (Class.ofDiffeo D') ≫ Iso.hom i) (tensorIdIso_eq X Y)).trans ?_
  refine (congrArg (fun z => Class.vcomp (Class.ofDiffeo (cylinderSumIso X.as Y.as).symm)
    (Class.vcomp z (Class.ofDiffeo (cylinderSumIso X.as Y.as)))) (Class.sum_ofDiffeo D D')).trans ?_
  exact (congrArg (fun z => Class.vcomp _ z) (Class.vcomp_ofDiffeo _ _)).trans
    (Class.vcomp_ofDiffeo _ _)

/-- A loop inserted between two 1-cells is a cell of the seam. -/
theorem insertHom_hom_eq_seam {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : Aut (𝟙 b)) :
    (insertHom f g x).hom = ((ρ_ f).inv ≫ (f ◁ x.hom) ≫ (ρ_ f).hom) ▷ g := by
  rw [insertHom_hom]
  generalize x.hom = y
  bicategory

/-- **An inserted twist of a circle** moves only the collar of this circle, by a turn. -/
theorem exists_isPieceAut_insertHom (f : X ⟶ Y) (g : Y ⟶ Z) {j : Circle → Y.as.carrier}
    {D : CollarDiffeo (cylinder Y.as) (cylinder Y.as)}
    (hD : IsCylinderTurn j twistCollarProfile D) {x : Aut (𝟙 Y)}
    (hx : x.hom = Class.ofDiffeo D) :
    ∃ L : (glue f g).carrier → (glue f g).carrier,
      IsCollarTurn (glueL f g ∘ fun q => BordismB.outCollar f (q.1, j q.2)) twistCollarProfile L ∧
        IsPieceAut (insertHom f g x) (fun w : (glue f g).carrier => w) L := by
  obtain ⟨L, hL, e⟩ := exists_seamTwist f g isCollarProfile_twistCollarProfile hD hx
  exact ⟨L, hL, (Iso.ext ((insertHom_hom_eq_seam f g x).trans e) :
    insertHom f g x = mapCyl L) ▸ isPieceAut_mapCyl (f := f ≫ g) L⟩

variable {I : BuildInput}

/-- The twist of an input is the turn of the circle. -/
theorem exists_turn_twist (hI : I.IsCircleInput) :
    ∃ D : CollarDiffeo (cylinder circle) (cylinder circle),
      I.data.twist.hom = Class.ofDiffeo D ∧
        IsCylinderTurn (N := circle) (fun z => z) twistCollarProfile D := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨D, hD, hDt⟩ := exists_cylinderTurn isCollarProfile_twistCollarProfile
  exact ⟨D, hθ.unique hDt, hD⟩

/-- The identity loop of the circle is the mapping cylinder of the identity. -/
theorem id_eq_ofDiffeo_refl (X : CobBicat 1) :
    (𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X) = Class.ofDiffeo (CollarDiffeo.refl (cylinder X.as)) :=
  (Class.ofDiffeo_refl _).symm

/-- A twist of a leg of one handle in the closed row. -/
theorem isTwistCell_tube {x : Aut (𝟙 ((BordismBicat 1).monoidal.tensorObj I.data.obj I.data.obj))}
    {D : CollarDiffeo (cylinder (circle.sum circle)) (cylinder (circle.sum circle))}
    {j : Circle → (circle.sum circle).carrier} (hj : Function.Injective j)
    (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    (hjo : circle.orientation.Preserves (circle.sum circle).orientation j)
    (hD : IsCylinderTurn j twistCollarProfile D) (hx : x.hom = Class.ofDiffeo D) (g : ℕ)
    (i : Fin g) :
    IsTwistCell (surfaceHom I.data g (torusAt I.data g (i + 1)
        (insertHom I.data.comul I.data.mul x)))
      (surfaceHandle I.data g i '' range fun z => glueL (BordismB.reverse I.mul) I.mul
        (I.mul.inCollar (halfLineMk (collarWidth / 2), j z))) := by
  obtain ⟨L, hL, hp⟩ := exists_isPieceAut_insertHom I.data.comul I.data.mul hD hx
  exact Eq.mp (congrArg (IsTwistCell _) (range_comp _ _))
    (isTwistCell_of_seamTurn (A := BordismB.reverse I.mul) (B := I.mul)
      (F := surfaceHandle I.data g i) (isPieceAut_surfaceHom (isPieceAut_torusAt hp g i))
      ((isOrientedPiece_rowPiece I.data g).comp (isOrientedPiece_towerHandle I.data g i))
      hj hjl hjo hL)

/-- **The left tube** of a torus twists about the meridian of its handle. -/
theorem isTwistCell_leftTube (hI : I.IsCircleInput) (g : ℕ) (i : Fin g) :
    IsTwistCell (surfaceHom I.data g (torusAt I.data g (i + 1) (leftTube I.data)))
      (surfaceHandle I.data g i '' handleMeridian I.mul (collarWidth / 2)) := by
  obtain ⟨D, hx, hD⟩ := exists_turn_twist hI
  rw [show handleMeridian I.mul (collarWidth / 2) = range fun z => glueL (BordismB.reverse I.mul)
    I.mul (I.mul.inCollar (halfLineMk (collarWidth / 2), Sum.inl z)) from (range_comp _ _).symm]
  exact isTwistCell_tube Sum.inl_injective (fun z => isLocalDiffeomorphAt_inl z)
    (Manifold.Orientation.preserves_inl _ _) (hD.sumLeft circle)
    (factorLoop_ofDiffeo hx (id_eq_ofDiffeo_refl _)) g i

/-- **The right tube** of a torus twists about the level of its leg. -/
theorem isTwistCell_rightTube (hI : I.IsCircleInput) (g : ℕ) (i : Fin g) :
    IsTwistCell (surfaceHom I.data g (torusAt I.data g (i + 1) (rightTube I.data)))
      (surfaceHandle I.data g i '' range fun z => glueL (BordismB.reverse I.mul) I.mul
        (I.mul.inCollar (halfLineMk (collarWidth / 2), Sum.inr z))) := by
  obtain ⟨D, hx, hD⟩ := exists_turn_twist hI
  exact isTwistCell_tube Sum.inr_injective (fun z => isLocalDiffeomorphAt_inr z)
    (Manifold.Orientation.preserves_inr _ _) (hD.sumRight circle)
    (factorLoop_ofDiffeo (id_eq_ofDiffeo_refl _) hx) g i

/-- A twist cell of the row, read on an equal 1-cell. -/
theorem exists_isDehnTwist_of_isTwistCell {f f' : X ⟶ Y} [IsEmpty X.as.carrier]
    [IsEmpty Y.as.carrier] (e : f = f') {x : Aut f} {c : Set (BordismB.carrier f)}
    (h : IsTwistCell x c) {y : f' ⟶ f'} (hy : HEq y x.hom) {c' : Set (BordismB.carrier f')}
    (hc : HEq c c') :
    ∃ q : CollarDiffeo f' f', y = Class.ofDiffeo q ∧ Surface.IsDehnTwist f'.orientation ∅ c'
      (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) := by
  subst e
  obtain rfl := eq_of_heq hc
  obtain ⟨q, rfl, hq⟩ := h
  exact ⟨q, eq_of_heq hy, hq⟩

/-- Images by equal maps into equal types. -/
theorem heq_image_surface {α : Type} {f f' : X ⟶ Y} (e : f = f')
    {F : α → BordismB.carrier f} {F' : α → BordismB.carrier f'} (h : HEq F F') (s : Set α) :
    HEq (F '' s) (F' '' s) := by
  subst e
  rw [eq_of_heq h]

/-- The copies of the handles in the value of the standard sentence. -/
theorem heq_surfaceHandle_image (g : ℕ) (i : Fin g) (s : Set (torusValue I.data).carrier) :
    HEq (surfaceHandle I.data g i '' s) (componentHandle I g i '' s) := by
  have key : ∀ {Q : BordismB _ _} (e : surfaceValue I.data g = Q)
      (G : Fin g → (torusValue I.data).carrier → Q.carrier),
      HEq (surfaceHandle I.data g) G → HEq (surfaceHandle I.data g i '' s) (G i '' s) := by
    intro Q e G h
    subst e
    rw [eq_of_heq h]
  exact key (surface_eq I g).1 _ (surface_eq I g).2

/-- **The twists of the left tubes are Dehn twists about the meridians**, all of one
handedness. -/
theorem exists_isDehnTwist_leftTubePara (hI : I.IsCircleInput) {g i : ℕ} (hi : i < g) :
    ∃ q, dataValue I.data (surfacePara (torusAtPara
        (tubePara.{0} (.ofGen .theta) (Paragraph.idCell (one A))) g (i + 1))) = Class.ofDiffeo q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
        (componentMeridian (I := I) (collarWidth / 2) g i)
        (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) := by
  rw [show componentMeridian (I := I) (collarWidth / 2) g i =
    componentHandle I g ⟨i, hi⟩ '' handleMeridian I.mul (collarWidth / 2) from iSup_pos hi]
  exact exists_isDehnTwist_of_isTwistCell (sentence_closedComponent.{1, 1, 1, 0} I.data g).symm
    (isTwistCell_leftTube hI g ⟨i, hi⟩)
    (dataValue_surfacePara_heq I.data
      (dataValue_torusAtPara_heq I.data (dataValue_tubes I.data).1 g (i + 1)))
    (heq_surfaceHandle_image g ⟨i, hi⟩ _)

/-- **The twists of the right tubes are Dehn twists about the levels of the second legs**, of
the same handedness. -/
theorem exists_isDehnTwist_rightTubePara (hI : I.IsCircleInput) {g i : ℕ} (hi : i < g) :
    ∃ q, dataValue I.data (surfacePara (torusAtPara
        (tubePara.{0} (Paragraph.idCell (one A)) (.ofGen .theta)) g (i + 1))) = Class.ofDiffeo q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
        (componentHandle I g ⟨i, hi⟩ '' range fun z => glueL (BordismB.reverse I.mul) I.mul
          (I.mul.inCollar (halfLineMk (collarWidth / 2), Sum.inr z)))
        (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) :=
  exists_isDehnTwist_of_isTwistCell (sentence_closedComponent.{1, 1, 1, 0} I.data g).symm
    (isTwistCell_rightTube hI g ⟨i, hi⟩)
    (dataValue_surfacePara_heq I.data
      (dataValue_torusAtPara_heq I.data (dataValue_tubes I.data).2 g (i + 1)))
    (heq_surfaceHandle_image g ⟨i, hi⟩ _)

/-- The middle one of three circles. -/
abbrev middleOfThree (z : Circle) : (circle.sum (circle.sum circle)).carrier :=
  Sum.inr (Sum.inl z)

/-- The inverse of the left Frobeniusator is the inverse mapping cylinder. -/
theorem frobeniusatorLeftInv_eq_ofDiffeo (hI : I.IsCircleInput)
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p) :
    I.data.frobeniusatorLeftInv = Class.ofDiffeo p.symm := by
  have hr := rigidityLaw_of_isRibbon hI.isAnomalyFree_data.1.1
  have e : Class.vcomp (Class.ofDiffeo p) I.data.frobeniusatorLeftInv = Class.id _ :=
    (congrArg (Class.vcomp · I.data.frobeniusatorLeftInv) hp).symm.trans hr.1.1
  refine (Class.id_vcomp _).symm.trans ((congrArg (Class.vcomp · _)
    (Class.vcomp_ofDiffeo_symm' p).symm).trans ?_)
  exact (Class.vcomp_assoc _ _ _).trans ((congrArg (Class.vcomp _) e).trans (Class.vcomp_id _))

/-- The twist II is a twist on the middle seam carried by an isomorphism in the class of the left
Frobeniusator. -/
theorem exists_segmentCell (hI : I.IsCircleInput)
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p) :
    ∃ (s : Aut (I.data.mul ≫ I.data.comul))
      (L : (glue (splitPiece I.mul) (mergePiece I.mul)).carrier →
        (glue (splitPiece I.mul) (mergePiece I.mul)).carrier),
      dataValue I.data (segmentPara.{0} (.ofGen .theta)) = s.hom ∧ IsPieceAut s p L ∧
        IsCollarTurn (glueL (splitPiece I.mul) (mergePiece I.mul) ∘
          fun q => (splitPiece I.mul).outCollar (q.1, middleOfThree q.2)) twistCollarProfile L := by
  obtain ⟨D, hx, hD⟩ := exists_turn_twist hI
  let C : CollarDiffeo (cylinder circle) (cylinder circle) := CollarDiffeo.refl _
  have hM := factorLoop_ofDiffeo (X := circleObj) (Y := CobBicat.of (circle.sum circle))
    (id_eq_ofDiffeo_refl circleObj) (factorLoop_ofDiffeo hx (id_eq_ofDiffeo_refl circleObj))
  let f := (BordismBicat 1).monoidal.tensorHom (𝟙 I.data.obj) I.data.comul
  let g := (BordismBicat 1).monoidal.assocInvApp I.data.obj I.data.obj I.data.obj ≫
    (BordismBicat 1).monoidal.tensorHom I.data.mul (𝟙 I.data.obj)
  let x := mapCyl (factorTurn (X := circleObj) (Y := CobBicat.of (circle.sum circle)) C
    (factorTurn (X := circleObj) (Y := circleObj) D C))
  obtain ⟨L, hL, hP⟩ := exists_isPieceAut_insertHom f g
    (j := middleOfThree) ((hD.sumLeft circle).sumRight circle) (x := x) rfl
  refine ⟨carryHom (mapCyl p) (insertHom f g x), L, ?_, hP.carry p, hL⟩
  have hinv := frobeniusatorLeftInv_eq_ofDiffeo hI hp
  refine (dataValue_segmentPara I.data).1.trans ?_
  refine congrArg₂ Class.vcomp hinv (congrArg₂ Class.vcomp ?_ hp)
  refine (middleCircle_eq I.data _).trans (congrArg (fun z => f ◁ Planar.inLoop z g) ?_)
  exact hM

/-- The middle pair of pieces in two tori. -/
abbrev jointPiece : (glue I.mul (BordismB.reverse I.mul)).carrier →
    (glue (torusValue I.data) (torusValue I.data)).carrier :=
  (assocDiffeo I.data.comul I.data.mul (torus I.data)).symm ∘
    glueR (BordismB.reverse I.mul) (glue I.mul (torusValue I.data)) ∘
    assocDiffeo I.data.mul I.data.comul I.data.mul ∘
    glueL (glue I.mul (BordismB.reverse I.mul)) I.mul

/-- The middle pair is made of the last piece of the first torus and the first of the second. -/
theorem jointPiece_apply :
    (∀ w, jointPiece (I := I) (glueL I.mul (BordismB.reverse I.mul) w) =
        glueL (torusValue I.data) (torusValue I.data) (glueR (BordismB.reverse I.mul) I.mul w)) ∧
      ∀ w, jointPiece (I := I) (glueR I.mul (BordismB.reverse I.mul) w) =
        glueR (torusValue I.data) (torusValue I.data) (glueL (BordismB.reverse I.mul) I.mul w) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · refine (congrArg _ (congrArg _
      (assocDiffeo_left I.mul (BordismB.reverse I.mul) I.mul w))).trans ?_
    exact (congrArg _ (assocDiffeo_middle (BordismB.reverse I.mul) I.mul
      (torusValue I.data) w).symm).trans (CollarDiffeo.symm_apply_apply _ _)
  · refine (congrArg _ (congrArg _
      (assocDiffeo_middle I.mul (BordismB.reverse I.mul) I.mul w))).trans ?_
    exact (congrArg _ (assocDiffeo_right (BordismB.reverse I.mul) I.mul (torusValue I.data)
      (glueL (BordismB.reverse I.mul) I.mul w)).symm).trans (CollarDiffeo.symm_apply_apply _ _)

/-- The middle pair is an oriented piece of two tori. -/
theorem isOrientedPiece_jointPiece :
    IsOrientedPiece (glue I.mul (BordismB.reverse I.mul))
      (glue (torusValue I.data) (torusValue I.data)) jointPiece :=
  (isOrientedPiece_collarDiffeo _).comp
    (((isOrientedPiece_collarDiffeo _).comp
      (isOrientedPiece_id.left (show BordismB _ _ from I.mul))).right (BordismB.reverse I.mul))

/-- An automorphism of the middle pair in the middle of two tori moves only it. -/
theorem isPieceAut_joinHom {M N : ClosedOrientedManifold 1} {S : BordismB M N}
    {L : S.carrier → S.carrier} {x : Aut (I.data.mul ≫ I.data.comul)}
    {F : S.carrier → (glue I.mul (BordismB.reverse I.mul)).carrier} (h : IsPieceAut x F L) :
    IsPieceAut (joinHom I.data x) (jointPiece ∘ F) L := by
  exact ((((h.after I.data.mul).carry
    (assocDiffeo I.data.mul I.data.comul I.data.mul)).before I.data.comul).carry
      (assocDiffeo I.data.comul I.data.mul (torus I.data)).symm)

/-- **A twist of the tube joining two tori in the closed row**, on the curve pulled out by the
left Frobeniusator. -/
theorem exists_isTwistCell_joinTube (hI : I.IsCircleInput)
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p) (g i : ℕ) (hi : i + 1 < g) :
    ∃ a : Aut (torus I.data ≫ torus I.data),
      dataValue I.data (joinTubePara.{0} (.ofGen .theta)) = a.hom ∧
      IsTwistCell (surfaceHom I.data g (joinAt I.data g (i + 1) a))
        ((surfacePair I.data g i hi ∘ jointPiece) ''
          (p '' middleSeam I.mul (collarWidth / 2))) := by
  obtain ⟨s, L, hs, hP, hL⟩ := exists_segmentCell hI hp
  refine ⟨joinHom I.data s, dataValue_joinTubePara I.data hs, ?_⟩
  have hF : IsOrientedPiece (glue (splitPiece I.mul) (mergePiece I.mul)) (surfaceValue I.data g)
      ((surfacePair I.data g i hi ∘ jointPiece) ∘ p) :=
    (((isOrientedPiece_rowPiece I.data g).comp (isOrientedPiece_towerPair I.data g i hi)).comp
      isOrientedPiece_jointPiece).comp (isOrientedPiece_collarDiffeo p)
  have hx : IsPieceAut (surfaceHom I.data g (joinAt I.data g (i + 1) (joinHom I.data s)))
      ((surfacePair I.data g i hi ∘ jointPiece) ∘ p) L :=
    isPieceAut_surfaceHom (isPieceAut_joinAt (isPieceAut_joinHom hP) g i hi)
  have hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ middleOfThree := fun z =>
    (isLocalDiffeomorphAt_inl z).comp _ _ (isLocalDiffeomorphAt_inr _)
  have hjo : circle.orientation.Preserves (circle.sum (circle.sum circle)).orientation
      middleOfThree :=
    (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2 (Manifold.Orientation.preserves_inl _ _)
  have h := isTwistCell_of_seamTurn (A := splitPiece I.mul) (B := mergePiece I.mul) hx hF
    (j := middleOfThree) (Sum.inr_injective.comp Sum.inl_injective) hjl hjo hL
  have e : (range fun z => ((surfacePair I.data g i hi ∘ jointPiece) ∘ p)
      (glueL (splitPiece I.mul) (mergePiece I.mul)
        ((splitPiece I.mul).outCollar (halfLineMk (collarWidth / 2), middleOfThree z)))) =
      (surfacePair I.data g i hi ∘ jointPiece) '' (p '' middleSeam I.mul (collarWidth / 2)) := by
    have hk : (range fun z : Circle => glueL (splitPiece I.mul) (mergePiece I.mul)
        ((splitPiece I.mul).outCollar (halfLineMk (collarWidth / 2), middleOfThree z))) =
        middleSeam I.mul (collarWidth / 2) := rfl
    rw [← hk]
    exact ((range_comp _ _).trans (congrArg _ (range_comp _ _)))
  exact e ▸ h

/-- A map of the middle pair given by the copies of the handles is the middle pair in the row. -/
theorem heq_surfacePair_image {g i : ℕ} (hi : i + 1 < g)
    {f : (glue I.mul (BordismB.reverse I.mul)).carrier →
      (dataBordism I (closedComponentSentence.{0} g)).carrier}
    (hl : ∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
      componentHandle I g ⟨i, Nat.lt_of_succ_lt hi⟩ (glueR (BordismB.reverse I.mul) I.mul p))
    (hr : ∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
      componentHandle I g ⟨i + 1, hi⟩ (glueL (BordismB.reverse I.mul) I.mul q))
    (s : Set (glue I.mul (BordismB.reverse I.mul)).carrier) :
    HEq ((surfacePair I.data g i hi ∘ jointPiece) '' s) (f '' s) := by
  have key : ∀ {Q : BordismB _ _} (e : surfaceValue I.data g = Q)
      (G : Fin g → (torusValue I.data).carrier → Q.carrier), HEq (surfaceHandle I.data g) G →
      ∀ f : (glue I.mul (BordismB.reverse I.mul)).carrier → Q.carrier,
      (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
        G ⟨i, Nat.lt_of_succ_lt hi⟩ (glueR (BordismB.reverse I.mul) I.mul p)) →
      (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
        G ⟨i + 1, hi⟩ (glueL (BordismB.reverse I.mul) I.mul q)) →
      HEq ((surfacePair I.data g i hi ∘ jointPiece) '' s) (f '' s) := by
    intro Q e G h f hl hr
    subst e
    obtain rfl := eq_of_heq h
    refine heq_of_eq (congrArg (· '' s) (funext fun w => ?_))
    rcases glue_cases I.mul (BordismB.reverse I.mul) w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ((congrArg (surfacePair I.data g i hi) (jointPiece_apply.1 u)).trans
        (congrArg (rowPiece I.data g) (towerPair_apply I.data g i hi _).1)).trans (hl u).symm
    · exact ((congrArg (surfacePair I.data g i hi) (jointPiece_apply.2 u)).trans
        (congrArg (rowPiece I.data g) (towerPair_apply I.data g i hi _).2)).trans (hr u).symm
  exact key (surface_eq I g).1 _ (surface_eq I g).2 f hl hr

/-- The twists of the joining tubes about the curves of the junctions, for a planar model of the
pants and an isomorphism in the class of the left Frobeniusator which carries the middle circle
to the curve of the junction. -/
theorem exists_isDehnTwist_joinTubePara_of_isotopic (hI : I.IsCircleInput) {ι : I.mul.carrier → ℂ}
    (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p)
    (hiso : IsotopicFixingEnds (glue I.mul (BordismB.reverse I.mul))
      (p '' middleSeam I.mul (collarWidth / 2)) (junctionCurve I.mul ι))
    {g i : ℕ} (hi : i + 1 < g) {f : (glue I.mul (BordismB.reverse I.mul)).carrier →
      (dataBordism I (closedComponentSentence.{0} g)).carrier}
    (hf : IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
      (dataBordism I (closedComponentSentence g)) f)
    (hl : ∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
      componentHandle I g ⟨i, Nat.lt_of_succ_lt hi⟩ (glueR (BordismB.reverse I.mul) I.mul p))
    (hr : ∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
      componentHandle I g ⟨i + 1, hi⟩ (glueL (BordismB.reverse I.mul) I.mul q)) :
    ∃ q, dataValue I.data (surfacePara (joinAtPara
        (joinTubePara.{0} (.ofGen .theta)) g (i + 1))) = Class.ofDiffeo q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
        (f '' junctionCurve I.mul ι)
        (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) := by
  obtain ⟨a, ha, htw⟩ := exists_isTwistCell_joinTube hI hp g i hi
  obtain ⟨q, hq, hqt⟩ := exists_isDehnTwist_of_isTwistCell
    (sentence_closedComponent.{1, 1, 1, 0} I.data g).symm htw
    (dataValue_surfacePara_heq I.data (dataValue_joinAtPara_heq I.data ha g (i + 1)))
    (heq_surfacePair_image hi hl hr _)
  obtain ⟨e, he, hsm, hor, hint, hm⟩ := Generation.exists_annulus_junctionCurve hι
  obtain ⟨τ, hτ⟩ := Generation.exists_isDehnTwist_image hf he hsm hor hint
  replace hτ := (congrArg (fun c => Surface.IsDehnTwist _ ∅ (f '' c) τ) hm).mp hτ
  have := Generation.eq_of_isDehnTwist_of_isotopic
    (Generation.isOfType_closedComponentValue hI g) (by omega) hqt hτ
    (hf.isotopicWithCompactSupport_image hiso)
  exact ⟨q, hq, this ▸ hτ⟩

end BordismPresentation.Action
