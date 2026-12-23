import Canon.HigherCat.LoopAction.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.Ribbon.Category.Sanity
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherFusion.Ribbon.CoherentSquares
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.LoopTruncation
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Sphere
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityTwist
import Canon.Lemmas.HigherFusion.Ribbon.FullTurnLoop
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnique
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnit

/-!
# Tests of the full turn and of the truncation of ribbon categories

The rotations of the full turn are the identity at the two ends, the half turn at the middle and
a quarter turn after a quarter of the interval, about the last axis; the tube fixes the centre and
turns the square, is the identity at the two ends, and the loop of its rotations is not
null-homotopic.  The ribbon category with one object and one morphism induces the only twist
there is, and in every ribbon category the full turn determines the twist.  In the ribbon category
of the loops of an abelian group the trivial twist is induced, and no other automorphism of the
identity functor is.  In the ribbon category of lines with a parity the full turn is the parity:
the induced twist is a ribbon structure and is not trivial, and the trivial twist is not induced.
In the double loops of the two-sphere the twist is the clockwise loop of the collapse, of order
above two, and its inverse is not induced.
The twice delooped group has exactly its elements as objects of the truncation, two induced
structures are braided equivalent by the identity functor with equal twists, and in every ribbon
category the twist is the identity at the unit.
-/

noncomputable section

namespace HigherFusion.Truncation.Sanity

open scoped Real

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

/-- The point of the interval of parameters at `t`. -/
def parameterAt (t : ℝ) : ExtSimplex 1 :=
  ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩

/-- The matrix of a rotation of the full turn picture. -/
abbrev turnRotMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotationMatrix (Picture.rot fullTurnPicture (parameterAt t))

/-- A quarter of the way the first axis is turned to the negative second one, so preimages turn
counterclockwise. -/
theorem rot_quarter :
    turnRotMatrix (1 / 4) = !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
  have h : turnAngle (parameterAt (1 / 4)) = -(π / 2) := by
    simp [turnAngle, parameterAt]
    ring
  change axisMatrix (turnAngle (parameterAt (1 / 4))) = _
  rw [h]
  simp [axisMatrix]

/-- Half way the rotation is the half turn about the last axis, not the identity. -/
theorem rot_half : turnRotMatrix (1 / 2) = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  have h : turnAngle (parameterAt (1 / 2)) = -π := by
    simp [turnAngle, parameterAt]
    ring
  change axisMatrix (turnAngle (parameterAt (1 / 2))) = _
  rw [h]
  simp [axisMatrix]

/-- At the two ends there is no rotation. -/
theorem rot_ends : turnRotMatrix 0 = 1 ∧ turnRotMatrix 1 = 1 := by
  constructor
  all_goals
    change axisMatrix (turnAngle (parameterAt _)) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, turnAngle, parameterAt]

/-- The preimage of the point on the left passes below the centre to the right: at a quarter of
the interval the point below lies over it and half way the point on the right.  In the exchange
`β : b ⊗ c ⟶ c ⊗ b` of the interchange the factor `b` so passes, below `c`, from the left to the
right: the second in the first direction and the first in the second. -/
theorem ψ_half_turn :
    (Picture.tube fullTurnPicture).ψ (![0, -(1 / 2), -2], parameterAt (1 / 4)) =
        ![-(1 / 2), 0, -2] ∧
      (Picture.tube fullTurnPicture).ψ (![1 / 2, 0, -2], parameterAt (1 / 2)) =
        ![-(1 / 2), 0, -2] := by
  have e : Real.arctan (Real.tan (π / 2 * (1 / 2))) = π / 4 := by
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have hq : turnAngle (parameterAt (1 / 4)) = -(π / 2) := by
    simp [turnAngle, parameterAt]
    ring
  have hh : turnAngle (parameterAt (1 / 2)) = -π := by
    simp [turnAngle, parameterAt]
    ring
  constructor
  · refine (fullTurnMap_of_mem (mem_tubeSpace_squareCell.2 (by simp; norm_num))).trans ?_
    ext i
    fin_cases i <;> simp [turnSquare, turnedPlane, squareToPlane, planeToSquare, -one_div, hq, e]
    field_simp
    norm_num
  · refine (fullTurnMap_of_mem (mem_tubeSpace_squareCell.2 (by simp; norm_num))).trans ?_
    ext i
    fin_cases i <;> simp [turnSquare, turnedPlane, squareToPlane, planeToSquare, -one_div, hh, e]
    field_simp
    norm_num

/-- The picture turns the square: at a quarter of the interval the point over `1/2` on the first
axis goes to the point over `-1/2` on the second, and the height stays. -/
theorem ψ_quarter :
    (Picture.tube fullTurnPicture).ψ (![1 / 2, 0, -2], parameterAt (1 / 4)) =
      ![0, -(1 / 2), -2] := by
  have hm : ((![1 / 2, 0, -2], parameterAt (1 / 4)) : SpacePoint 1) ∈
      (squareCell 1).tubeSpace := mem_tubeSpace_squareCell.2 (by simp; norm_num)
  refine (fullTurnMap_of_mem hm).trans ?_
  have h : turnAngle (parameterAt (1 / 4)) = -(π / 2) := by
    simp [turnAngle, parameterAt]
    ring
  have e : Real.arctan (Real.tan (π / 2 * (1 / 2))) = π / 4 := by
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  ext i
  fin_cases i
  · simp only [turnSquare, turnedPlane, h]
    simp [squareToPlane, planeToSquare]
  · change planeToSquare (turnedPlane _ _ 1) = -(1 / 2)
    simp only [turnedPlane, h, squareToPlane, planeToSquare, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
      zero_mul, add_zero, neg_mul, one_mul, Real.arctan_neg, e]
    field_simp
    norm_num
  · rfl

/-- The centre of the square is fixed throughout. -/
theorem ψ_centre (t : ℝ) :
    (Picture.tube fullTurnPicture).ψ (![0, 0, -2], parameterAt t) = ![0, 0, -2] := by
  have hm : ((![0, 0, -2], parameterAt t) : SpacePoint 1) ∈ (squareCell 1).tubeSpace :=
    mem_tubeSpace_squareCell.2 (by simp; norm_num)
  refine (fullTurnMap_of_mem hm).trans ?_
  ext i
  fin_cases i <;> simp [turnSquare, turnedPlane, squareToPlane, planeToSquare]

/-- At both ends of the interval the tube is the identity of the square. -/
theorem ψ_ends {x : Fin 3 → ℝ} (v : Fin 2)
    (hx : ((x, ExtSimplex.vertex v) : SpacePoint 1) ∈ (squareCell 1).tubeSpace) :
    (Picture.tube fullTurnPicture).ψ (x, ExtSimplex.vertex v) = x := by
  obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
  obtain ⟨hc, hn⟩ := turnAngle_vertex v
  refine (fullTurnMap_of_mem hx).trans (funext fun i => ?_)
  fin_cases i <;> simp [turnSquare, turnedPlane, hc, hn, planeToSquare_squareToPlane, h0, h1]

/-- The rotations of the full turn picture form a loop at the identity that is not homotopic to
the constant loop in the rotation group. -/
theorem rot_loop_not_homotopic :
    ∃ p : Path (1 : Matrix.rotationGroup 3) 1,
      (∀ t : unitInterval, p t = Picture.rot fullTurnPicture (parameterAt t)) ∧
        ¬ p.Homotopic (Path.refl 1) :=
  ⟨fullTurnLoop, fun _ => rfl, not_homotopic_fullTurnLoop⟩

/-- The twist is determined: two twists induced by the same ribbon category agree on all values
of the cell of one point. -/
theorem twist_unique (C : RotatedPictureExtension) [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)]
    {θ θ' : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    (h : C.FullTurnTwistComparisons θ) (h' : C.FullTurnTwistComparisons θ')
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    θ.hom.app (C.objectClass a) = θ'.hom.app (C.objectClass a) := by
  have : IsIso (C.endHom a 0) := HigherCat.LoopActionSanity.isIso_homOfPath _ _ _
  exact (cancel_epi (C.endHom a 0)).1 ((h.twist_eq a).trans (h'.twist_eq a).symm)

/-- Every object of the truncation is isomorphic to a value on the cell of one point, as the
comparison with the delooping is a weak equivalence there. -/
theorem exists_iso_truncationObj (C : RotatedPictureExtension) (p : BraidedTruncation C.Y) :
    ∃ a, Nonempty (C.objectClass a ≅ p) := by
  let J : BoxCell := squareBox 0
  let w := (C.Y.map (eqToHom RotatedPictureExtension.toIndex_squareBox).op).app (op ⦋0⦌) p.as
  have : SSet.KanComplex ((BoxCell.toPicture.op ⋙ C.G).obj (op J)) := C.kanComplex _
  have : SSet.KanComplex ((BoxCell.toIndex.op ⋙ C.Y).obj (op J)) :=
    C.isPresentation.1.1.kanComplex_obj 0 (BoxCell.toIndex.obj J)
  obtain ⟨g, -, hg⟩ := (C.isWeakEquivalence_comparison (op J)).exists_homotopyInverse
  let f := coherentNat.component C.comparison (op J)
  let r : _ → BraidedTruncation C.Y := fun h : C.Y.obj (op (BoxCell.toIndex.obj J)) ⟶
      C.Y.obj (op (BoxCell.toIndex.obj J)) =>
    hoCat.mk (C.squareObjects.app (op ⦋0⦌) (h.app (op ⦋0⦌) w))
  have key : ∀ h h', Relation.EqvGen (fun h h' => Nonempty (SSet.Homotopy h h')) h h' →
      Nonempty (r h ≅ r h') := by
    intro h h' e
    induction e with
    | refl => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ih.map Iso.symm
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩
    | rel h h' e =>
      obtain ⟨H⟩ := e
      let q : Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌ :=
        CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫ H.h ≫ C.squareObjects ≫
        C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
      have hv : ∀ (v : Fin 2) (u : C.Y.obj (op (BoxCell.toIndex.obj J)) ⟶
          C.Y.obj (op (BoxCell.toIndex.obj J))),
          CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫
            H.h = u → intervalVertex v ≫ q =
            SSet.const (C.truncationSpace.objZero (C.squareObjects.app (op ⦋0⦌)
              (u.app (op ⦋0⦌) w))) := by
        rintro v u rfl
        simp only [q, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]
        rw [show CartesianMonoidalCategory.lift (SSet.const w) (intervalVertex v) =
          SSet.const (w, SSet.stdSimplex.obj₀Equiv.symm v) from rfl]
        exact SSet.const_comp _ _
      have := HigherCat.LoopActionSanity.isIso_homOfPath q (hv 0 h H.h₀) (hv 1 h' H.h₁)
      exact ⟨@asIso _ _ (r h) (r h') (hoCat.homOfPath q (hv 0 h H.h₀) (hv 1 h' H.h₁)) this⟩
  have e : C.Y.map (eqToHom RotatedPictureExtension.toIndex_squareBox).op ≫ C.squareObjects = 𝟙 _ :=
    (C.Y.map_comp _ _).symm.trans
      ((congrArg C.Y.map (show _ = 𝟙 _ by simp [eqToHom_op])).trans (C.Y.map_id _))
  have hr : r (𝟙 _) = p := congrArg (fun φ => hoCat.mk (φ.app (op ⦋0⦌) p.as)) e
  obtain ⟨i⟩ := key (g ≫ f) (𝟙 _) (Quot.eqvGen_exact hg)
  refine ⟨g.app (op ⦋0⦌) w, ⟨eqToIso ?_ ≪≫ i ≪≫ eqToIso hr⟩⟩
  exact congrArg (fun y => hoCat.mk (C.squareObjects.app (op ⦋0⦌) y))
    (MonoidalFunSanity.component_app_eq_evalAt_app C.comparison (op J) _).symm

open Category.Sanity in
/-- **Example**: the ribbon category with one object and one morphism induces the trivial
structure with the trivial twist. -/
theorem exists_truncationComparisons_point :
    ∃ (_ : MonoidalCategory (BraidedTruncation pointRibbon.Y))
      (_ : BraidedCategory (BraidedTruncation pointRibbon.Y)),
      Nonempty (pointRibbon.FullTurnTwistComparisons (Iso.refl _)) := by
  have hterm : ∀ (a b : SimplexCategory) K,
      Nonempty (Limits.IsTerminal (((firstDirection pointY b).obj (op a)).obj K)) := fun a b K =>
    ⟨Limits.IsTerminal.ofUniqueHom
      (fun X => { app := fun q => ↾fun _ => (nonempty_pointY _ q).some
                  naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
                    (subsingleton_pointY _ _).elim _ _ })
      (fun X m => NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun _ =>
        (subsingleton_pointY _ q).elim _ _))⟩
  have hobj : Subsingleton (BraidedTruncation pointRibbon.Y) :=
    hoCat.subsingleton_of_isTerminal _ (hterm ⦋1⦌ ⦋1⦌)
  have hhom : ∀ p q : BraidedTruncation pointRibbon.Y, Subsingleton (p ⟶ q) :=
    hoCat.subsingleton_hom_of_isTerminal _ (hterm ⦋1⦌ ⦋1⦌)
  let o : BraidedTruncation pointRibbon.Y :=
    pointRibbon.objectClass PUnit.unit
  let T : BraidedTruncation pointRibbon.Y → BraidedTruncation pointRibbon.Y →
    BraidedTruncation pointRibbon.Y := fun _ _ => o
  let S : MonoidalCategoryStruct (BraidedTruncation pointRibbon.Y) :=
    { tensorObj := T
      whiskerLeft := fun _ _ _ _ => 𝟙 o
      whiskerRight := fun _ _ => 𝟙 o
      tensorHom := fun _ _ => 𝟙 o
      tensorUnit := o
      associator := fun _ _ _ => eqToIso (Subsingleton.elim _ _)
      leftUnitor := fun _ => eqToIso (Subsingleton.elim _ _)
      rightUnitor := fun _ => eqToIso (Subsingleton.elim _ _) }
  let M : MonoidalCategory (BraidedTruncation pointRibbon.Y) :=
    { S with
      tensorHom_def := fun _ _ => (hhom _ _).elim _ _
      id_tensorHom_id := fun _ _ => (hhom _ _).elim _ _
      tensorHom_comp_tensorHom := fun _ _ _ _ => (hhom _ _).elim _ _
      whiskerLeft_id := fun _ _ => (hhom _ _).elim _ _
      id_whiskerRight := fun _ _ => (hhom _ _).elim _ _
      associator_naturality := fun _ _ _ => (hhom _ _).elim _ _
      leftUnitor_naturality := fun _ => (hhom _ _).elim _ _
      rightUnitor_naturality := fun _ => (hhom _ _).elim _ _
      pentagon := fun _ _ _ _ => (hhom _ _).elim _ _
      triangle := fun _ _ => (hhom _ _).elim _ _ }
  let B : BraidedCategory (BraidedTruncation pointRibbon.Y) :=
    { braiding := fun _ _ => Iso.refl o
      braiding_naturality_right := fun _ _ _ _ => (hhom _ _).elim _ _
      braiding_naturality_left := fun _ _ => (hhom _ _).elim _ _
      hexagon_forward := fun _ _ _ => (hhom _ _).elim _ _
      hexagon_reverse := fun _ _ _ => (hhom _ _).elim _ _ }
  let e : ∀ {D : Type} [Category.{0} D] (F G : D ⥤ BraidedTruncation pointRibbon.Y), F ≅ G :=
    fun F G => NatIso.ofComponents (fun d => eqToIso (Subsingleton.elim _ _))
      fun _ => (hhom _ _).elim _ _
  exact ⟨M, B, ⟨⟨{ tensorIso := e _ _, unitIso := e _ _, stackIso := e _ _, stackUnitIso := e _ _
                   associator_eq := fun _ => (hhom _ _).elim _ _
                   leftUnitor_eq := fun _ => (hhom _ _).elim _ _
                   stackLeftUnitor_eq := fun _ => (hhom _ _).elim _ _
                   rightUnitor_eq := fun _ => (hhom _ _).elim _ _
                   stackAssociator_eq := fun _ => (hhom _ _).elim _ _
                   stackRightUnitor_eq := fun _ => (hhom _ _).elim _ _
                   unit_eq := fun _ => (hhom _ _).elim _ _
                   interchange_eq := fun _ => (hhom _ _).elim _ _ },
    fun _ => (hhom _ _).elim _ _⟩⟩⟩

/-- In the ribbon category of a group different labels give different objects of the
truncation. -/
theorem truncationObj_injective_group {A : Type} [AddCommGroup A] :
    Function.Injective (GroupExample.ribbon A).objectClass := by
  intro a a' h
  have h' := congrArg (fun p => ((GroupExample.ribbon A).Y.map
    (eqToHom RotatedPictureExtension.toIndex_squareBox).op).app (op ⦋0⦌) p.as) h
  have e : (GroupExample.ribbon A).squareObjects ≫ (GroupExample.ribbon A).Y.map
      (eqToHom RotatedPictureExtension.toIndex_squareBox).op = 𝟙 _ :=
    ((GroupExample.ribbon A).Y.map_comp _ _).symm.trans
      ((congrArg (GroupExample.ribbon A).Y.map (show _ = 𝟙 _ by simp [eqToHom_op])).trans
        ((GroupExample.ribbon A).Y.map_id _))
  have he : ∀ y, ((GroupExample.ribbon A).Y.map (eqToHom RotatedPictureExtension.toIndex_squareBox).op).app
      (op ⦋0⦌) ((GroupExample.ribbon A).squareObjects.app (op ⦋0⦌) y) = y := fun y =>
    congrArg (fun g => g.app (op ⦋0⦌) y) e
  have h'' := ((he _).symm.trans h').trans (he _)
  let α := Functor.whiskerRight (GroupExample.boxesIso A).hom discrete
  have h''' : (α.app (op (squareBox 0))).app (op ⦋0⦌) a =
      (α.app (op (squareBox 0))).app (op ⦋0⦌) a' :=
    ((coherentNat.pointAt_ofNatTrans α (op (squareBox 0)) a).symm.trans h'').trans
      (coherentNat.pointAt_ofNatTrans α (op (squareBox 0)) a')
  have : IsIso α := inferInstance
  exact (injective_of_mono ((α.app (op (squareBox 0))).app (op ⦋0⦌))) h'''

/-- In the ribbon category of a group every object of the truncation is the object of exactly
one label of the square. -/
theorem truncationObj_bijective_group {A : Type} [AddCommGroup A] :
    Function.Bijective (GroupExample.ribbon A).objectClass := by
  refine ⟨truncationObj_injective_group, fun p => ?_⟩
  let C := GroupExample.ribbon A
  let α := Functor.whiskerRight (GroupExample.boxesIso A).hom discrete
  have : IsIso α := inferInstance
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    ((α.app (op (squareBox 0))).app (op ⦋0⦌))).2
    ((C.Y.map (eqToHom RotatedPictureExtension.toIndex_squareBox).op).app (op ⦋0⦌) p.as)
  refine ⟨a, ?_⟩
  have e : C.Y.map (eqToHom RotatedPictureExtension.toIndex_squareBox).op ≫ C.squareObjects = 𝟙 _ :=
    (C.Y.map_comp _ _).symm.trans
      ((congrArg C.Y.map (show _ = 𝟙 _ by simp [eqToHom_op])).trans (C.Y.map_id _))
  exact congrArg hoCat.mk ((congrArg (C.squareObjects.app (op ⦋0⦌))
    ((coherentNat.pointAt_ofNatTrans α (op (squareBox 0)) a).trans ha)).trans
      (congrArg (fun g => g.app (op ⦋0⦌) p.as) e))

/-- **The induced structure and twist are unique**: two braided monoidal structures with twists
that one ribbon category induces are braided equivalent by the identity functor, and the twists
are equal. -/
theorem exists_braided_id_and_twist_eq (C : RotatedPictureExtension)
    {m m' : MonoidalCategory (BraidedTruncation C.Y)}
    {b : @BraidedCategory _ _ m} {b' : @BraidedCategory _ _ m'}
    {θ θ' : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    (h : @RotatedPictureExtension.FullTurnTwistComparisons C m b θ)
    (h' : @RotatedPictureExtension.FullTurnTwistComparisons C m' b' θ') :
    Nonempty (@Functor.Braided (BraidedTruncation C.Y) _ m b (BraidedTruncation C.Y) _ m' b'
      (𝟭 (BraidedTruncation C.Y))) ∧ θ = θ' := by
  refine ⟨BraidedTruncationComparisons.exists_braided_id C.isPresentation.1 C.isPresentation.2.1
    (@RotatedPictureExtension.FullTurnTwistComparisons.braided C m b θ h)
    (@RotatedPictureExtension.FullTurnTwistComparisons.braided C m' b' θ' h'), Iso.ext (NatTrans.ext (funext fun p => ?_))⟩
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_truncationObj C p
  have : IsIso (C.endHom a 0) := HigherCat.LoopActionSanity.isIso_homOfPath _ _ _
  have ha : θ.hom.app (C.objectClass a) = θ'.hom.app (C.objectClass a) :=
    (cancel_epi (C.endHom a 0)).1 ((@RotatedPictureExtension.FullTurnTwistComparisons.twist_eq C m b θ h a).trans
      (@RotatedPictureExtension.FullTurnTwistComparisons.twist_eq C m' b' θ' h' a).symm)
  have e := θ.hom.naturality i.hom
  have e' := θ'.hom.naturality i.hom
  rw [ha, ← e'] at e
  exact (cancel_epi i.hom).1 e

/-- **In every ribbon category the twist is the identity at the unit**, as balancing demands:
the full turn of a cell without strands is trivial. -/
theorem twist_app_unit (C : RotatedPictureExtension) [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)]
    {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (h : C.FullTurnTwistComparisons θ) :
    θ.hom.app (𝟙_ (BraidedTruncation C.Y)) = 𝟙 (𝟙_ (BraidedTruncation C.Y)) :=
  h.app_unit

section Loops

open LoopExample

variable {A : Type} [AddCommGroup A]

/-- The path of a natural transformation at an arrow is constant. -/
theorem edgeAt_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}} (α : F ⟶ G) {a b : D}
    (f : a ⟶ b) (x : F.obj a _⦋0⦌) :
    ∃ z, (CoherentFamily.ofNatTrans α (Δ[0] : SSet.{0})).edgeAt f x = SSet.const z := by
  refine ⟨(α.app b).app (op ⦋0⦌) ((F.map f).app (op ⦋0⦌) x), ?_⟩
  change CartesianMonoidalCategory.lift _ _ ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ _ ≫ _ = _
  rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
  rfl

/-- In the category of loops the full turn is the trivial loop at both ends. -/
theorem endHom_loops
    (a : ((ribbon A).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    (ribbon A).endHom a 0 = (ribbon A).endHom a 1 := by
  have key : ∀ v : Fin 2, (ribbon A).endPath a v = SSet.const ((ribbon A).truncationSpace.objZero
      ((ribbon A).squareObjects.app (op ⦋0⦌)
        ((ribbon A).comparisonFamily.pointAt (op (squareBox 0)) a))) := fun v => by
    obtain ⟨z, hz⟩ : ∃ z, (ribbon A).endPath a v = SSet.const z := by
      obtain ⟨z, hz⟩ := edgeAt_ofNatTrans (Functor.whiskerRight (boxesIso A).hom classify)
        (squareVertexOperator v).op (((ribbon A).G.map fullTurnPicture.op).app (op ⦋0⦌) a)
      exact ⟨_, (congrArg (· ≫ _) hz).trans (SSet.const_comp _ _)⟩
    have h := (ribbon A).intervalVertex_one_endPath a v
    rw [hz, SSet.comp_const] at h
    rw [hz]
    exact congrArg SSet.const
      ((SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
        (SSet.yonedaEquiv_const _)))
  have hc : ∀ (x y : (ribbon A).truncationSpace.Obj)
      (q q' : Δ[1] ⟶ (ribbon A).truncationSpace.zeroSlice _⦋0⦌) (_ : q = q') a₀ a₁ b₀ b₁,
      hoCat.homOfPath (x := x) (y := y) q a₀ a₁ = hoCat.homOfPath q' b₀ b₁ := by
    rintro _ _ q _ rfl _ _ _ _
    rfl
  exact hc _ _ _ _ ((key 0).trans (key 1).symm) _ _ _ _

/-- **Example**: the category of loops of an abelian group, with elements of the group as
automorphisms, induces a braided monoidal structure and the trivial twist. -/
theorem exists_truncationComparisons_loops :
    ∃ (_ : MonoidalCategory (BraidedTruncation (ribbon A).Y))
      (_ : BraidedCategory (BraidedTruncation (ribbon A).Y)),
      Nonempty ((ribbon A).FullTurnTwistComparisons (Iso.refl _)) := by
  obtain ⟨m, br, ⟨hc⟩⟩ := exists_braidedTruncationComparisons
    (Y := (ribbon A).Y) (ribbon A).isPresentation.1 (ribbon A).isPresentation.2.1
  exact ⟨m, br, ⟨⟨hc, fun a => (Category.comp_id _).trans (endHom_loops a)⟩⟩⟩

/-- **Non-example**: an automorphism of the identity functor that is not the identity at an object
is no twist of the category of loops. -/
theorem isEmpty_truncationComparisons_loops [MonoidalCategory (BraidedTruncation (ribbon A).Y)]
    [BraidedCategory (BraidedTruncation (ribbon A).Y)]
    (θ : 𝟭 (BraidedTruncation (ribbon A).Y) ≅ 𝟭 (BraidedTruncation (ribbon A).Y))
    (p : BraidedTruncation (ribbon A).Y) (hp : θ.hom.app p ≠ 𝟙 p) :
    IsEmpty ((ribbon A).FullTurnTwistComparisons θ) := by
  refine ⟨fun h => ?_⟩
  let a : ((ribbon A).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ :=
    (Functor.const _).obj PUnit.unit
  have : IsIso ((ribbon A).endHom a 0) := HigherCat.LoopActionSanity.isIso_homOfPath _ _ _
  have e : θ.hom.app ((ribbon A).objectClass a) = 𝟙 _ :=
    (cancel_epi ((ribbon A).endHom a 0)).1 (((h.twist_eq a).trans (endHom_loops a).symm).trans
      (Category.comp_id _).symm)
  obtain rfl := truncation_eq A p ((ribbon A).objectClass a)
  exact hp e

/-- The truncation of loops has automorphisms other than identities unless the group is
trivial. -/
theorem exists_iso_ne_id_loops [Nontrivial A] (p : BraidedTruncation (ribbon A).Y) :
    ∃ u : p ≅ p, u.hom ≠ 𝟙 p :=
  exists_iso_ne_id A p

end Loops

section Parity

/-- **Example**: in the ribbon category of lines with a parity the truncation carries a braided
monoidal structure with duals and the parity as twist, a ribbon structure that is not trivial. -/
theorem exists_truncationComparisons_parity :
    ∃ (_ : MonoidalCategory (BraidedTruncation ParityExample.ribbon.Y))
      (_ : BraidedCategory (BraidedTruncation ParityExample.ribbon.Y))
      (_ : RigidCategory (BraidedTruncation ParityExample.ribbon.Y))
      (θ : 𝟭 (BraidedTruncation ParityExample.ribbon.Y) ≅
        𝟭 (BraidedTruncation ParityExample.ribbon.Y)),
      Nonempty (ParityExample.ribbon.FullTurnTwistComparisons θ) ∧ TensorCat.IsRibbon θ ∧
        θ ≠ Iso.refl _ :=
  ParityExample.exists_ribbon_truncationComparisons

/-- **Non-example**: the identity is no twist of lines with a parity, as at an odd line the two
ends of the full turn differ by a sign. -/
theorem isEmpty_truncationComparisons_parity
    [MonoidalCategory (BraidedTruncation ParityExample.ribbon.Y)]
    [BraidedCategory (BraidedTruncation ParityExample.ribbon.Y)] :
    IsEmpty (ParityExample.ribbon.FullTurnTwistComparisons (Iso.refl _)) := by
  refine ⟨fun h => ?_⟩
  let G := gridValue ParityLine
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_truncationObj ParityExample.ribbon (G.objPreimage ⟨1⟩)
  have hd : (G.obj (ParityExample.ribbon.objectClass a)).deg = 1 :=
    (G.map i.hom ≫ (G.objObjPreimageIso ⟨1⟩).hom).2
  have e : G.map (ParityExample.ribbon.endHom a 0) = G.map (ParityExample.ribbon.endHom a 1) :=
    congrArg G.map ((Category.comp_id _).symm.trans (h.twist_eq a))
  have t := congrArg Subtype.val ((ParityExample.gridValue_endHom_comp_twist a).trans e.symm)
  exact one_ne_zero (hd.symm.trans (add_eq_left.1 t))

end Parity


section Sphere

open MapsExample MapsExample.TwiceTurned

/-- **Example**: in the double loops of the two-sphere the twist and its inverse differ, and only
the twist is induced. -/
theorem exists_twist_ne_symm :
    ∃ (C : RotatedPictureExtension) (_ : MonoidalCategory (BraidedTruncation C.Y))
      (_ : BraidedCategory (BraidedTruncation C.Y))
      (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
      Nonempty (C.FullTurnTwistComparisons θ) ∧ IsEmpty (C.FullTurnTwistComparisons θ.symm) :=
  exists_ribbon_twist_ne_symm

/-- **The sense of the twist**: at the collapse of the two-sphere it is the loop that at time `t`
precomposes the collapse with the rotation of the plane by `exp (-2πit)`, not by `exp (2πit)`. -/
theorem twist_collapse_sense [MonoidalCategory (BraidedTruncation (ribbon S2 pole).Y)]
    [BraidedCategory (BraidedTruncation (ribbon S2 pole).Y)]
    {θ : 𝟭 (BraidedTruncation (ribbon S2 pole).Y) ≅ 𝟭 (BraidedTruncation (ribbon S2 pole).Y)}
    (h : (ribbon S2 pole).FullTurnTwistComparisons θ) :
    ∃ γ : Path (readSquare pole collapseSquare) (readSquare pole collapseSquare),
      (∀ t u, ((γ t).eval (gridPoint u)).1 =
        collapse (Complex.exp ((-(2 * π * t) : ℝ) * Complex.I) * plane u)) ∧
      ∃ r : (loopReading S2 pole).obj ((ribbon S2 pole).objectClass collapseValue) =
          ⟨readSquare pole collapseSquare⟩,
        (loopReading S2 pole).map (θ.hom.app ((ribbon S2 pole).objectClass collapseValue)) =
          eqToHom r ≫ Quotient.mk'' γ ≫ eqToHom r.symm :=
  ⟨(turnHomotopy pole 1).evalAt collapseSquare, eval_turnHomotopy,
    exists_loopReading_map_of_endHom_comp pole collapseValue (h.twist_eq collapseValue)⟩

/-- **The twist of the sphere has order above two**: at the collapse its square is not the
identity. -/
theorem twist_collapse_sq_ne [MonoidalCategory (BraidedTruncation (ribbon S2 pole).Y)]
    [BraidedCategory (BraidedTruncation (ribbon S2 pole).Y)]
    {θ : 𝟭 (BraidedTruncation (ribbon S2 pole).Y) ≅ 𝟭 (BraidedTruncation (ribbon S2 pole).Y)}
    (h : (ribbon S2 pole).FullTurnTwistComparisons θ) :
    θ.hom.app ((ribbon S2 pole).objectClass collapseValue) ≫
      θ.hom.app ((ribbon S2 pole).objectClass collapseValue) ≠ 𝟙 _ := by
  intro hh
  obtain ⟨r, e⟩ : ∃ r : (loopReading S2 pole).obj ((ribbon S2 pole).objectClass collapseValue) =
      ⟨readSquare pole collapseSquare⟩, (loopReading S2 pole).map
        (θ.hom.app ((ribbon S2 pole).objectClass collapseValue)) =
          eqToHom r ≫ turnLoop pole 1 collapseSquare ≫ eqToHom r.symm :=
    exists_loopReading_map_of_endHom_comp pole collapseValue (h.twist_eq collapseValue)
  have hh' := congrArg (loopReading S2 pole).map hh
  rw [(loopReading S2 pole).map_comp] at hh'
  rw [e] at hh'
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hh'
  refine turnLoop_comp_turnLoop_ne ?_
  rw [← cancel_epi (eqToHom r), ← cancel_mono (eqToHom r.symm)]
  simpa using hh'

end Sphere

end HigherFusion.Truncation.Sanity

end
