import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.Opposites
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.RigidBraidedNerve

/-!
# The action of the diagonal rotations by opposites

The nerve of the category of rigid braided monoidal (∞,1)-categories and their equivalences is
weakly equivalent to `Brd`, by `Supplements.exists_isWeakEquivalence_nerve_brd`.  The diagonal
rotations, the identity and the half turns about the coordinate axes, act on both: on `Brd` as all
rotations do, by turning the framings, and on the nerve by the opposites in the directions with sign
`-1`.  These two actions are equivalent.  So on the group of diagonal rotations the action of the
rotations is the one of Lurie's Remark 4.4.10 (i).

The comparison goes through the values on cells framed by a diagonal rotation: the rotations turn
these framings.

## Main definitions

* `Supplements.Brd.diagonalAction`: the action of the diagonal rotations on `Brd`.
* `Supplements.oppositeAction`: the action by opposites.

## Main result

* `Supplements.eqvGen_diagonalAction_oppositeAction`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheory.RibbonTurns CobordismProgram.Bisimplicial
open AdditionalLemmas.SegalCompletion (toDiag)

noncomputable section

namespace Supplements

/-! ### Restriction of diagrams -/

namespace EquivalenceCategory

variable {C D D' E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] {P : ObjectProperty (C ⥤ SSet.{0})} {Q : ObjectProperty (D ⥤ SSet.{0})}
  {Q' : ObjectProperty (D' ⥤ SSet.{0})} {R : ObjectProperty (E ⥤ SSet.{0})}

/-- Restriction along the identity is the identity. -/
theorem restrict_eq_id {p : C ⥤ C} (e : p = 𝟭 C) (h : ∀ Y, P Y → P (p ⋙ Y)) :
    restrict p h = 𝟭 _ := by
  subst e
  rfl

/-- Restriction along a composite is a composite. -/
theorem restrict_eq_comp {p : D ⥤ C} {q : E ⥤ D} {r : E ⥤ C} (e : r = q ⋙ p)
    (hp : ∀ Y, P Y → Q (p ⋙ Y)) (hq : ∀ Y, Q Y → R (q ⋙ Y)) (hr : ∀ Y, P Y → R (r ⋙ Y)) :
    restrict r hr = restrict p hp ⋙ restrict q hq := by
  subst e
  rfl

/-- Restrictions along the sides of a square of shapes are a square. -/
theorem restrict_comp_restrict {p : D ⥤ C} {q : E ⥤ D} {p' : D' ⥤ C} {q' : E ⥤ D'}
    (e : q ⋙ p = q' ⋙ p') (hp : ∀ Y, P Y → Q (p ⋙ Y)) (hq : ∀ Y, Q Y → R (q ⋙ Y))
    (hp' : ∀ Y, P Y → Q' (p' ⋙ Y)) (hq' : ∀ Y, Q' Y → R (q' ⋙ Y)) :
    restrict p hp ⋙ restrict q hq = restrict p' hp' ⋙ restrict q' hq' :=
  (restrict_eq_comp rfl hp hq fun Y hY => hq _ (hp Y hY)).symm.trans
    (restrict_eq_comp e hp' hq' _)

/-- Restriction along an equivalence of shapes is a weak equivalence of the nerves. -/
theorem isWeakEquivalence_nerveMap_restrict_of_isEquivalence (p : D ⥤ C) [p.IsEquivalence]
    (h : ∀ Y, P Y → Q (p ⋙ Y)) (h' : ∀ M, Q M → P (p.inv ⋙ M)) :
    IsWeakEquivalence (nerveMap (restrict p h)) := by
  let u : 𝟭 _ ⟶ restrict p h ⋙ restrict p.inv h' := liftHom
    { app Y := Functor.whiskerRight p.asEquivalence.counitInv Y.diagram
      naturality _ _ f := NatTrans.ext <| funext fun c => (f.1.naturality _).symm }
    fun Y c => isWeakEquivalence_of_isIso (Y.diagram.map (p.asEquivalence.counitInv.app c))
  let v : 𝟭 _ ⟶ restrict p.inv h' ⋙ restrict p h := liftHom
    { app M := Functor.whiskerRight p.asEquivalence.unit M.diagram
      naturality _ _ f := NatTrans.ext <| funext fun c => (f.1.naturality _).symm }
    fun M d => isWeakEquivalence_of_isIso (M.diagram.map (p.asEquivalence.unit.app d))
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap (restrict p.inv h')) ?_ ?_
  · rw [← nerveMap_comp, ← nerveMap_id]
    exact (homotopyClass_nerveMap_eq u).symm
  · rw [← nerveMap_comp, ← nerveMap_id]
    exact (homotopyClass_nerveMap_eq v).symm

end EquivalenceCategory

/-! ### Opposites -/

/-- A rigid braided category with directions reversed is one. -/
theorem RigidBraided.reverse_property (C : RigidBraided) (δ : diagonalSigns) :
    IsKMonoidal 2 0 ((reverse δ).op ⋙ C.diagram) ∧ HasAdjoints ((reverse δ).op ⋙ C.diagram) := by
  obtain ⟨x, Γ, ⟨e⟩⟩ := exists_vertex_of_isKMonoidal C.property.1 C.property.2
  obtain ⟨Γ', ⟨e'⟩⟩ := Brd.exists_calculus_smul_diagonalRotation δ C.kanComplex Γ e
  obtain ⟨Y, Γ'', hY, ha, ⟨e''⟩⟩ :=
    (smulApp rotations Brd (ULift.up (ContinuousMap.const _ (diagonalRotation δ))) x).2.2.2 0 1
  obtain ⟨M, a, b, hM, ha', hb⟩ := (mk_eq_mk_iff_areEquivalent
    (Y' := (reverse δ).op ⋙ C.diagram) (fun k => hY.1.2.1 k.unop) (fun _ => C.kanComplex _)
      e'' e').1 rfl
  exact (isKMonoidal_and_hasAdjoints_iff b (fun _ => C.kanComplex _) hM hb).2
    ((isKMonoidal_and_hasAdjoints_iff a (fun k => hY.1.2.1 k.unop) hM ha').1 ⟨hY, ha⟩)

/-- The opposite of a rigid braided category in the directions with sign `-1`. -/
def RigidBraided.opposite (δ : diagonalSigns) : RigidBraided ⥤ RigidBraided :=
  EquivalenceCategory.restrict (reverse δ).op fun Y hY =>
    RigidBraided.reverse_property ⟨Y, hY⟩ δ

/-- **The action by opposites.**  A triple of signs takes a rigid braided category to its opposite
in the directions with sign `-1`. -/
def oppositeAction : SingleObj diagonalSigns ⥤ SSet.{1} where
  obj _ := nerve RigidBraided
  map δ := nerveMap (RigidBraided.opposite δ)
  map_id _ := congrArg nerveMap (EquivalenceCategory.restrict_eq_id
    (congrArg Functor.op reverse_one) _)
  map_comp := fun (δ δ' : diagonalSigns) => (congrArg nerveMap
    (EquivalenceCategory.restrict_eq_comp (congrArg Functor.op (reverse_mul δ' δ)) _ _ _)).trans
      (nerveMap_comp _ _)

/-! ### Values on diagonally framed cells -/

/-- The diagrams of Kan complexes on diagonally framed cells that are equivalent to the values of a
rigid braided category, read in the directions of the framings. -/
abbrev TurnedValues : Type 1 :=
  EquivalenceCategory fun M : diagonalFramings.Elements ⥤ SSet.{0} =>
    (∀ x, SSet.KanComplex (M.obj x)) ∧
      ∃ C : RigidBraided, AreEquivalent M (diagonalFramings.index ⋙ C.diagram)

/-- The diagonal rotations turn the framings. -/
def TurnedValues.turn (δ : diagonalSigns) : TurnedValues ⥤ TurnedValues :=
  EquivalenceCategory.restrict (CategoryOfElements.map (diagonalFramings.turn δ))
    fun _ ⟨hM, C, e⟩ => ⟨fun _ => hM _, (RigidBraided.opposite δ).obj C,
      (congrArg (fun Φ => AreEquivalent _ (Φ ⋙ C.diagram))
        (diagonalFramings.map_turn_comp_index δ)).mp (e.restrict _)⟩

/-- The action of the diagonal rotations on the values on diagonally framed cells. -/
def turnedAction : SingleObj diagonalSigns ⥤ SSet.{1} where
  obj _ := nerve TurnedValues
  map δ := nerveMap (TurnedValues.turn δ)
  map_id _ := congrArg nerveMap (EquivalenceCategory.restrict_eq_id
    (congrArg CategoryOfElements.map diagonalFramings.turn_one) _)
  map_comp := fun (δ δ' : diagonalSigns) => (congrArg nerveMap
    (EquivalenceCategory.restrict_eq_comp
      (congrArg CategoryOfElements.map (diagonalFramings.turn_mul δ' δ)) _ _ _)).trans
        (nerveMap_comp _ _)

/-- The values of a rigid braided category on diagonally framed cells. -/
def RigidBraided.turnedValues : RigidBraided ⥤ TurnedValues :=
  EquivalenceCategory.restrict diagonalFramings.index fun Y hY =>
    ⟨fun _ => RigidBraided.kanComplex ⟨Y, hY⟩ _, ⟨Y, hY⟩,
      .refl fun _ => RigidBraided.kanComplex ⟨Y, hY⟩ _⟩

/-- The values of the opposite are turned. -/
theorem RigidBraided.opposite_comp_turnedValues (δ : diagonalSigns) :
    opposite δ ⋙ turnedValues = turnedValues ⋙ TurnedValues.turn δ :=
  EquivalenceCategory.restrict_comp_restrict (diagonalFramings.map_turn_comp_index δ).symm _ _ _ _

/-! ### Families of calculi -/

section Elements

variable {C : Type*} [Category* C]

/-- The identity acts on elements as the identity. -/
theorem elementsMap_id (P : C ⥤ Type) : CategoryOfElements.map (𝟙 P) = 𝟭 _ :=
  rfl

/-- A composite acts on elements as a composite. -/
theorem elementsMap_comp {P Q R : C ⥤ Type} (α : P ⟶ Q) (β : Q ⟶ R) :
    CategoryOfElements.map (α ≫ β) = CategoryOfElements.map α ⋙ CategoryOfElements.map β :=
  rfl

end Elements

/-- A diagonal rotation, as a constant family. -/
def constantRotation (p : SimplexCategory) :
    diagonalSigns →* C(ExtSimplex p.len, Matrix.rotationGroup 3) where
  toFun δ := ContinuousMap.const _ (diagonalRotation δ)
  map_one' := ContinuousMap.ext fun _ => map_one diagonalRotation
  map_mul' δ δ' := ContinuousMap.ext fun _ => map_mul diagonalRotation δ δ'

/-- A diagonal rotation turns the framings over a simplex. -/
def turnConstant (p : SimplexCategory) (δ : diagonalSigns) :
    (solidFramings p).Elements ⥤ (solidFramings p).Elements :=
  CategoryOfElements.map (solidFramings.turn (constantRotation p δ))

/-- The identity turns nothing. -/
theorem turnConstant_one (p : SimplexCategory) : turnConstant p 1 = 𝟭 _ := by
  rw [turnConstant, map_one, solidFramings.turn_one, elementsMap_id]

/-- A product turns one after the other. -/
theorem turnConstant_mul (p : SimplexCategory) (δ δ' : diagonalSigns) :
    turnConstant p (δ * δ') = turnConstant p δ ⋙ turnConstant p δ' := by
  rw [turnConstant, map_mul, solidFramings.turn_mul, elementsMap_comp]
  rfl

/-- The turns are natural in the simplex. -/
theorem turnConstant_comp_map {p q : SimplexCategory} (θ : p ⟶ q) (δ : diagonalSigns) :
    turnConstant p δ ⋙ CategoryOfElements.map (solidFramings.map θ) =
      CategoryOfElements.map (solidFramings.map θ) ⋙ turnConstant q δ := by
  rw [turnConstant, turnConstant, ← elementsMap_comp, ← elementsMap_comp, ← solidFramings.turn_map]
  rfl

/-- A diagonal rotation turns the families of calculi over a simplex. -/
def CalculusFamilies.turn (p : SimplexCategory) (δ : diagonalSigns) :
    CalculusFamilies p ⥤ CalculusFamilies p :=
  EquivalenceCategory.restrict (turnConstant p δ) fun F hF =>
    (smulApp rotations Brd (n := op p) (ULift.up (constantRotation p δ)) ⟨F, hF⟩).2

/-- The turns are natural in the simplex. -/
theorem CalculusFamilies.restrict_comp_turn {p q : SimplexCategory} (θ : p ⟶ q)
    (δ : diagonalSigns) : restrict θ ⋙ turn p δ = turn q δ ⋙ restrict θ :=
  EquivalenceCategory.restrict_comp_restrict (turnConstant_comp_map θ δ)
    (fun F hF => ((restrict θ).obj ⟨F, hF⟩).property) _ _
      fun F hF => ((restrict θ).obj ⟨F, hF⟩).property

/-- The action of the diagonal rotations on the families of calculi over simplices and their strings
of equivalences: they turn the framings. -/
def familyAction : SingleObj diagonalSigns ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{1} where
  obj _ := calculusNerves
  map δ :=
    { app p := nerveMap (CalculusFamilies.turn p.unop δ)
      naturality _ _ θ := (nerveMap_comp (CalculusFamilies.restrict θ.unop) _).symm.trans
        ((congrArg nerveMap (CalculusFamilies.restrict_comp_turn θ.unop δ)).trans
          (nerveMap_comp _ (CalculusFamilies.restrict θ.unop))) }
  map_id _ := NatTrans.ext <| funext fun p => congrArg nerveMap
    (EquivalenceCategory.restrict_eq_id (turnConstant_one p.unop) _)
  map_comp := fun (δ δ' : diagonalSigns) => NatTrans.ext <| funext fun p => (congrArg nerveMap
    (EquivalenceCategory.restrict_eq_comp (turnConstant_mul p.unop δ' δ) _ _ _)).trans
      (nerveMap_comp _ _)

/-- The values of a calculus on diagonally framed cells. -/
def CalculusFamilies.turnedValues : CalculusFamilies ⦋0⦌ ⥤ TurnedValues :=
  EquivalenceCategory.restrict diagonalFramings.toSolid fun F hF => by
    obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 0 1
    exact ⟨fun _ => hF.kanComplex _, ⟨Y, hY, ha⟩, diagonalFramings.areEquivalent_values
      (fun k => hY.1.2.1 k.unop) Γ (x := ⟨F, hF⟩) e⟩

/-- The values of the turned calculus are turned. -/
theorem CalculusFamilies.turn_comp_turnedValues (δ : diagonalSigns) :
    turn ⦋0⦌ δ ⋙ turnedValues = turnedValues ⋙ TurnedValues.turn δ :=
  EquivalenceCategory.restrict_comp_restrict (diagonalFramings.map_turn_comp_toSolid δ).symm _ _ _ _

/-! ### The comparison -/

/-- The diagonal rotations act on the ∞-groupoid `Brd` of rigid braided categories. -/
def Brd.diagonalAction : SingleObj diagonalSigns ⥤ SSet.{1} where
  obj _ := Brd
  map δ :=
    { app n := ↾fun x => smulApp rotations Brd (ULift.up (constantRotation n.unop δ)) x
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (congrArg (· ⋙ x.1) (turnConstant_comp_map θ.unop δ)) }
  map_id _ := NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (congrArg (· ⋙ x.1) (turnConstant_one n.unop))
  map_comp := fun (δ δ' : diagonalSigns) => NatTrans.ext <| funext fun n =>
    ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (congrArg (· ⋙ x.1) (turnConstant_mul n.unop δ' δ))

/-- The values on the cells framed by the identity, among those on all diagonally framed cells. -/
def TurnedValues.toCells : TurnedValues ⥤ CellValues :=
  EquivalenceCategory.restrict diagonalFramings.ofBox fun _ ⟨k, C, e⟩ =>
    ⟨fun _ => k _, C, e.restrict diagonalFramings.ofBox⟩

/-- The cells framed by the identity are all diagonally framed cells up to isomorphism. -/
theorem TurnedValues.isWeakEquivalence_nerveMap_toCells : IsWeakEquivalence (nerveMap toCells) :=
  EquivalenceCategory.isWeakEquivalence_nerveMap_restrict_of_isEquivalence _ _
    fun M ⟨k, C, e⟩ => ⟨fun _ => k _, C, .of_isEquivalence diagonalFramings.ofBox
      ((AreEquivalent.of_iso k (Functor.isoWhiskerRight
        diagonalFramings.ofBox.asEquivalence.unitIso.symm M)).trans e)⟩

/-- The cells framed by the identity have the values of the category. -/
theorem RigidBraided.turnedValues_comp_toCells : turnedValues ⋙ TurnedValues.toCells = cellValues :=
  (EquivalenceCategory.restrict_eq_comp
    (show BoxCell.toIndex.op = diagonalFramings.ofBox ⋙ diagonalFramings.index from rfl) _ _ _).symm

/-- The cells framed by the identity have the values of the calculus. -/
theorem CalculusFamilies.turnedValues_comp_toCells :
    turnedValues ⋙ TurnedValues.toCells = calculusValues :=
  (EquivalenceCategory.restrict_eq_comp diagonalFramings.ofBox_comp_toSolid.symm _ _ _).symm

/-- The values on diagonally framed cells determine a rigid braided category. -/
theorem RigidBraided.isWeakEquivalence_nerveMap_turnedValues :
    IsWeakEquivalence (nerveMap turnedValues) := by
  refine TurnedValues.isWeakEquivalence_nerveMap_toCells.of_comp_right ?_
  rw [← nerveMap_comp, turnedValues_comp_toCells]
  exact isWeakEquivalence_nerveMap_cellValues

/-- The values on diagonally framed cells determine a calculus. -/
theorem CalculusFamilies.isWeakEquivalence_nerveMap_turnedValues :
    IsWeakEquivalence (nerveMap turnedValues) := by
  refine TurnedValues.isWeakEquivalence_nerveMap_toCells.of_comp_right ?_
  rw [← nerveMap_comp, turnedValues_comp_toCells]
  exact isWeakEquivalence_nerveMap_calculusValues

/-- The values of rigid braided categories on diagonally framed cells, as an equivariant map. -/
def oppositeToTurned : oppositeAction ⟶ turnedAction where
  app _ := nerveMap RigidBraided.turnedValues
  naturality _ _ δ := (nerveMap_comp _ _).symm.trans ((congrArg nerveMap
    (RigidBraided.opposite_comp_turnedValues δ)).trans (nerveMap_comp _ _))

/-- The values of calculi on diagonally framed cells, as an equivariant map. -/
def familyToTurned : familyAction ⋙ (evaluation _ _).obj (op ⦋0⦌) ⟶ turnedAction where
  app _ := nerveMap CalculusFamilies.turnedValues
  naturality _ _ δ := (nerveMap_comp _ _).symm.trans ((congrArg nerveMap
    (CalculusFamilies.turn_comp_turnedValues δ)).trans (nerveMap_comp _ _))

/-- The families of calculi, as constant strings, are an equivariant map. -/
def brdToFamily : Brd.diagonalAction ⟶ familyAction ⋙ diag where
  app _ := brdToDiag
  naturality _ _ δ := NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    (NatTrans.naturality_apply (nerveMap (CalculusFamilies.turn n.unop δ))
      (SimplexCategory.isTerminalZero.from n.unop).op
      (nerveEquiv.symm (⟨x.1, x.2⟩ : CalculusFamilies n.unop))).symm

/-- A category and its calculus have values on diagonally framed cells in one component. -/
theorem mk_turnedValues_eq (C : RigidBraided) {x : Brd _⦋0⦌}
    {Γ : FramedPictureKanExtension C.diagram} (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    SSet.mapπ₀ (nerveMap RigidBraided.turnedValues) (SSet.π₀.mk (nerveEquiv.symm C)) =
      SSet.mapπ₀ (nerveMap CalculusFamilies.turnedValues)
        (SSet.π₀.mk (nerveEquiv.symm ⟨x.1, x.2⟩)) := by
  apply TurnedValues.isWeakEquivalence_nerveMap_toCells.bijective_mapπ₀.1
  iterate 2 rw [← SSet.mapπ₀_comp_apply, ← nerveMap_comp]
  rw [RigidBraided.turnedValues_comp_toCells, CalculusFamilies.turnedValues_comp_toCells]
  exact mk_cellValues_eq C e

/-- The actions of the diagonal rotations on spaces with a component for every rigid braided
category. -/
abbrev LabelledAction : Type 2 :=
  Σ A : SingleObj diagonalSigns ⥤ SSet.{1}, RigidBraided → SSet.π₀ (A.obj (SingleObj.star _))

/-- An equivariant weak equivalence that takes each component to the one of the same category. -/
def LabelledAction.IsEquivalent (A B : LabelledAction) : Prop :=
  ∃ f : A.1 ⟶ B.1, IsWeakEquivalence (f.app (SingleObj.star _)) ∧
    ∀ C, SSet.mapπ₀ (f.app (SingleObj.star _)) (A.2 C) = B.2 C

/-- **The diagonal rotations act by opposites.**  Equivariant weak equivalences join the action of
the diagonal rotations on `Brd` to their action by opposites on the ∞-groupoid of rigid braided
categories, each category going to its graphical calculus. -/
theorem eqvGen_diagonalAction_oppositeAction (x : RigidBraided → Brd _⦋0⦌)
    (hx : ∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
      Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (x C).1)) :
    Relation.EqvGen LabelledAction.IsEquivalent ⟨Brd.diagonalAction, fun C => .mk (x C)⟩
      ⟨oppositeAction, fun C => .mk (nerveEquiv.symm C)⟩ := by
  let D : LabelledAction := ⟨familyAction ⋙ diag, fun C => .mk (brdToDiag.app _ (x C))⟩
  let F : LabelledAction := ⟨familyAction ⋙ (evaluation _ _).obj (op ⦋0⦌),
    fun C => .mk (nerveEquiv.symm (⟨(x C).1, (x C).2⟩ : CalculusFamilies ⦋0⦌))⟩
  let V : LabelledAction := ⟨turnedAction, fun C =>
    SSet.mapπ₀ (nerveMap RigidBraided.turnedValues) (.mk (nerveEquiv.symm C))⟩
  have h₁ : LabelledAction.IsEquivalent ⟨Brd.diagonalAction, fun C => .mk (x C)⟩ D :=
    ⟨brdToFamily, isWeakEquivalence_brdToDiag, fun _ => rfl⟩
  have h₂ : F.IsEquivalent D := ⟨Functor.whiskerLeft familyAction toDiag,
    isWeakEquivalence_verticesToDiag, fun C => congrArg SSet.π₀.mk (verticesToDiag_app_mk₀ _)⟩
  have h₃ : F.IsEquivalent V :=
    ⟨familyToTurned, CalculusFamilies.isWeakEquivalence_nerveMap_turnedValues, fun C =>
      let ⟨_, ⟨e⟩⟩ := hx C
      (mk_turnedValues_eq C e).symm⟩
  have h₄ : LabelledAction.IsEquivalent ⟨oppositeAction, fun C => .mk (nerveEquiv.symm C)⟩ V :=
    ⟨oppositeToTurned, RigidBraided.isWeakEquivalence_nerveMap_turnedValues, fun _ => rfl⟩
  exact (Relation.EqvGen.rel _ _ h₁).trans _ _ _ <| (Relation.EqvGen.rel _ _ h₂).symm.trans _ _ _ <|
    (Relation.EqvGen.rel _ _ h₃).trans _ _ _ (Relation.EqvGen.rel _ _ h₄).symm

end Supplements

end
