/-
The square of two edges side by side as equations of cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertedHandle
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardParallel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Two edges side by side

After two components are joined, a handle inserted at their neck and turned to one tube of its
torus or to the other gives the same cell; so does, backwards, such a handle removed before the
split; and one inserted along a tube and removed along the other is the split and the join, by
Modularity.

## Main definitions

* `BordismPresentation.StandardSquare.tubeTurn`: the twist which turns a new handle to a tube.

## Main results

* `lowerAt_eq_removeHandle`: the removal in a component as one from its row.
* `join_insert_turn`, `turn_remove_split`, `insert_turns_remove`: the equations of the square.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.StandardHandle

open MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus between two rows removed, as a removal from their sum. -/
theorem towerAdd_removeAt : ∀ a b : ℕ,
    ((towerAdd D a (b + 1)).inv :
          tower D (b + 1 + a) ⟶ tower D a ≫ torus D ≫ tower D b) ≫
        tower D a ◁ (D.epsilon ▷ tower D b ≫ (λ_ (tower D b)).hom) ≫ (towerAdd D a b).hom =
      eqToHom (tower_congr D (Nat.add_right_comm b a 1).symm) ≫ removeAt D (b + a) a
  | 0, b => by
    show (λ_ (torus D ≫ tower D b)).inv ≫
        𝟙 D.obj ◁ (D.epsilon ▷ tower D b ≫ (λ_ (tower D b)).hom) ≫ (λ_ (tower D b)).hom =
      𝟙 (torus D ≫ tower D b) ≫ D.epsilon ▷ tower D b ≫ (λ_ (tower D b)).hom
    bicategory
  | a + 1, b => by
    show (torus D ◁ (towerAdd D a (b + 1)).inv ≫ (α_ (torus D) (tower D a) _).inv) ≫
        (torus D ≫ tower D a) ◁ (D.epsilon ▷ tower D b ≫ (λ_ (tower D b)).hom) ≫
          ((α_ (torus D) (tower D a) (tower D b)).hom ≫ torus D ◁ (towerAdd D a b).hom) =
      eqToHom _ ≫ torus D ◁ removeAt D (b + a) a
    have e := congrArg (fun t => torus D ◁ t) (towerAdd_removeAt a b)
    simp only [whiskerLeft_comp] at e
    refine (Eq.trans ?_ e).trans (congrArg (· ≫ torus D ◁ removeAt D (b + a) a)
      (torus_eqToHom_tower D (Nat.add_right_comm b a 1).symm))
    simp only [tower]
    bicategory

/-- The cell which removes a handle in a component, as a removal from its row. -/
theorem lowerAt_eq_removeHandle (a b : ℕ) :
    lowerAt D a b = eqToHom (surface_congr D (Nat.add_right_comm b a 1).symm) ≫
      StandardSquare.removeHandle D (b + a) a := by
  rw [← unit_eqToHom_tower D (Nat.add_right_comm b a 1).symm, StandardSquare.removeHandle,
    ← whiskerLeft_comp, ← comp_whiskerRight, ← towerAdd_removeAt]
  dsimp only [lowerAt, surfaceAdd, surface, tower]
  bicategory

end BordismPresentation.StandardHandle

namespace BordismPresentation.StandardSquare

open MappingClass MappingClass.Position
open StandardHandle (middleHom join split genusAt lowerAt)

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The turn of the new torus `a + 1` of `g + 1` by `x`. -/
abbrev tubeTurn (g a : ℕ) (x : Aut (torus D)) : Aut (surface D (g + 1)) :=
  surfaceHom D (g + 1) (torusAt D (g + 1) (a + 1) x)

/-- Read between equal components, the turn is that in the middle. -/
theorem middleHom_eq_tubeTurn (a b : ℕ) (x : Aut (torus D)) :
    eqToHom (StandardHandle.surface_congr D (Nat.add_right_comm b a 1)) ≫
        (middleHom D a b x).hom =
      (tubeTurn D (b + a) a x).hom ≫
        eqToHom (StandardHandle.surface_congr D (Nat.add_right_comm b a 1)) := by
  rw [StandardHandle.middleHom_apply]
  exact eqToHom_torusAt (Nat.add_right_comm b a 1) (a + 1) x

/-- Commuting automorphisms which agree before a cell agree backwards before it. -/
theorem inv_comp_eq_of_commute {C : Type*} [Category C] {T U : C} (L R : Aut T) (hc : Commute L R)
    {X : T ⟶ U} (e : L.hom ≫ X = R.hom ≫ X) : R.inv ≫ X = L.inv ≫ X := by
  rw [← Iso.inv_hom_id_assoc L (R.inv ≫ X), ← Category.assoc L.hom,
    show L.hom ≫ R.inv = R.inv ≫ L.hom from (congrArg Iso.hom hc.inv_right.eq).symm,
    Category.assoc, e]
  exact congrArg (L.inv ≫ ·) (Iso.inv_hom_id_assoc R X)

variable {D} (h : D.IsModular)

/-- Before a handle at a neck the two turns agree. -/
theorem mu_turn : D.mu ≫ D.epsilonDagger ≫ (loopTwist h * rightTube D).hom =
    D.mu ≫ D.epsilonDagger ≫ (loopTwist h * leftTube D).hom := by
  simp only [aut_mul_hom, ← Category.assoc]
  refine congrArg (· ≫ (loopTwist h).hom) ?_
  simp only [Category.assoc]
  exact (StandardHandle.mu_epsilonDagger_leftTube D (ribbonLaw_of_isRibbon h.1)
    (biadjointLaw_of_isRibbon h.1)).symm

/-- After a handle at a neck the two turns back agree. -/
theorem turn_muDagger : (loopTwist h * rightTube D)⁻¹.hom ≫ D.epsilon ≫ D.muDagger =
    (loopTwist h * leftTube D)⁻¹.hom ≫ D.epsilon ≫ D.muDagger := by
  simp only [mul_inv_rev, aut_mul_hom, aut_inv_hom, Category.assoc]
  exact congrArg ((loopTwist h).inv ≫ ·) (inv_comp_eq_of_commute _ _ (commute_leftTube_rightTube D)
    (StandardHandle.leftTube_epsilon_muDagger D (ribbonLaw_of_isRibbon h.1)
      (biadjointLaw_of_isRibbon h.1)))

include h in
/-- **A handle between the two turns**, with the tubes twisted against each other. -/
theorem tubes_opposite :
    D.epsilonDagger ≫ ((leftTube D)⁻¹ * rightTube D).hom ≫ D.epsilon = D.muDagger ≫ D.mu ∧
      D.epsilonDagger ≫ ((rightTube D)⁻¹ * leftTube D).hom ≫ D.epsilon = D.muDagger ≫ D.mu := by
  simp only [aut_mul_hom, aut_inv_hom, Category.assoc]
  constructor
  · rw [← h.2.2]
    show D.epsilonDagger ≫ D.comul ◁ ((λ_ D.mul).inv ≫
        (ModularObjectData.factorLoop (𝟙 _) D.twist.hom) ▷ D.mul ≫ (λ_ D.mul).hom) ≫
      (D.comul ◁ (((λ_ D.mul).inv ≫
        (ModularObjectData.factorLoop D.twist.inv (𝟙 _)) ▷ D.mul) ≫ (λ_ D.mul).hom)) ≫
          D.epsilon = _
    rw [← whiskerLeft_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← ModularObjectData.factorLoop_comp, Category.id_comp, Category.comp_id]
    unfold ModularObjectData.bubble ModularObjectData.factorLoop
    bicategory
  · rw [← h.2.1]
    show D.epsilonDagger ≫ D.comul ◁ ((λ_ D.mul).inv ≫
        (ModularObjectData.factorLoop D.twist.hom (𝟙 _)) ▷ D.mul ≫ (λ_ D.mul).hom) ≫
      (D.comul ◁ (((λ_ D.mul).inv ≫
        (ModularObjectData.factorLoop (𝟙 _) D.twist.inv) ▷ D.mul) ≫ (λ_ D.mul).hom)) ≫
          D.epsilon = _
    rw [← whiskerLeft_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← ModularObjectData.factorLoop_comp, Category.id_comp, Category.comp_id]
    unfold ModularObjectData.bubble ModularObjectData.factorLoop
    bicategory

open StandardHandle (closed joinFirst splitFirst)

/-- An insertion in the row, turned, read in the middle. -/
theorem insert_turn_eq (a b : ℕ) (x : Aut (torus D)) :
    (insertHandle D (b + a) a ≫ (tubeTurn D (b + a) a x).hom) ≫
        eqToHom (StandardHandle.surface_congr D (Nat.add_right_comm b a 1)) =
      genusAt D a b ≫ (middleHom D a b x).hom := by
  rw [Category.assoc, ← middleHom_eq_tubeTurn, StandardHandle.genusAt_eq_insertAt,
    Category.assoc]

/-- A removal from the row, after a turn, read in the middle. -/
theorem turn_remove_eq (a b : ℕ) (x : Aut (torus D)) :
    eqToHom (StandardHandle.surface_congr D (Nat.add_right_comm b a 1)) ≫
        (middleHom D a b x).hom ≫ lowerAt D a b =
      (tubeTurn D (b + a) a x).hom ≫ removeHandle D (b + a) a := by
  rw [← Category.assoc, middleHom_eq_tubeTurn, StandardHandle.lowerAt_eq_removeHandle]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

include h in
/-- **A handle inserted at a neck along either tube.** -/
theorem join_insert_turn (a b : ℕ) :
    join D a b ≫ insertHandle D (b + a) a ≫
        (tubeTurn D (b + a) a (loopTwist h * rightTube D)).hom =
      join D a b ≫ insertHandle D (b + a) a ≫
        (tubeTurn D (b + a) a (loopTwist h * leftTube D)).hom := by
  rw [← cancel_mono (eqToHom (StandardHandle.surface_congr D (Nat.add_right_comm b a 1))),
    Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  refine (congrArg (join D a b ≫ ·) ((Category.assoc _ _ _).symm.trans
    (insert_turn_eq a b _))).trans (Eq.trans ?_ (congrArg (join D a b ≫ ·)
      ((Category.assoc _ _ _).symm.trans (insert_turn_eq a b _)).symm))
  rw [StandardHandle.join_genusAt_middle, StandardHandle.join_genusAt_middle, mu_turn h]

include h in
/-- **A handle removed at a neck along either tube.** -/
theorem turn_remove_split (a b : ℕ) :
    (tubeTurn D (b + a) a (loopTwist h * rightTube D)).inv ≫ removeHandle D (b + a) a ≫
        split D a b =
      (tubeTurn D (b + a) a (loopTwist h * leftTube D)).inv ≫ removeHandle D (b + a) a ≫
        split D a b := by
  simp only [← aut_inv_hom, tubeTurn, ← map_inv]
  rw [← reassoc_of% turn_remove_eq a b (loopTwist h * rightTube D)⁻¹,
    ← reassoc_of% turn_remove_eq a b (loopTwist h * leftTube D)⁻¹]
  refine congrArg (_ ≫ ·) ?_
  rw [StandardHandle.middle_lowerAt_split, StandardHandle.middle_lowerAt_split, turn_muDagger h]

/-- A turn after another turned back. -/
theorem turn_trans (g a : ℕ) (x y : Aut (torus D)) :
    (tubeTurn D g a x).hom ≫ (tubeTurn D g a y).inv = (tubeTurn D g a (y⁻¹ * x)).hom := by
  rw [tubeTurn, tubeTurn, tubeTurn, map_mul, map_inv, map_mul, map_inv, aut_mul_hom, aut_inv_hom]

include h in
/-- **A handle inserted along one tube and removed along the other.** -/
theorem insert_turns_remove (a b : ℕ) :
    (insertHandle D (b + a) a ≫ (tubeTurn D (b + a) a (loopTwist h * rightTube D)).hom ≫
          (tubeTurn D (b + a) a (loopTwist h * leftTube D)).inv ≫ removeHandle D (b + a) a =
        split D a b ≫ join D a b) ∧
      insertHandle D (b + a) a ≫ (tubeTurn D (b + a) a (loopTwist h * leftTube D)).hom ≫
          (tubeTurn D (b + a) a (loopTwist h * rightTube D)).inv ≫ removeHandle D (b + a) a =
        split D a b ≫ join D a b := by
  have key : ∀ x : Aut (torus D), D.epsilonDagger ≫ x.hom ≫ D.epsilon = D.muDagger ≫ D.mu →
      insertHandle D (b + a) a ≫ (tubeTurn D (b + a) a x).hom ≫ removeHandle D (b + a) a =
        split D a b ≫ join D a b := fun x hx => by
    rw [← StandardHandle.genusAt_lowerAt D hx a b, ← turn_remove_eq,
      StandardHandle.genusAt_eq_insertAt]
    simp only [Category.assoc]
  refine ⟨?_, ?_⟩ <;> rw [← Category.assoc (tubeTurn D (b + a) a _).hom, turn_trans]
  · refine key _ ?_
    rw [show (loopTwist h * leftTube D)⁻¹ * (loopTwist h * rightTube D) =
      (leftTube D)⁻¹ * rightTube D by group]
    exact (tubes_opposite h).1
  · refine key _ ?_
    rw [show (loopTwist h * rightTube D)⁻¹ * (loopTwist h * leftTube D) =
      (rightTube D)⁻¹ * leftTube D by group]
    exact (tubes_opposite h).2

variable (a b : ℕ) (hs : List ℕ) (x y : Aut (torus D))

/-- The cell of a handle inserted at the neck and turned. -/
abbrev tubeInsert : closed D ((b + a) :: hs) ⟶ closed D ((b + a + 1) :: hs) :=
  insertHandle D (b + a) a ▷ closed D hs ≫ (tubeTurn D (b + a) a x).hom ▷ closed D hs

/-- The cell of a handle removed after a turn back. -/
abbrev tubeRemove : closed D ((b + a + 1) :: hs) ⟶ closed D ((b + a) :: hs) :=
  (tubeTurn D (b + a) a x).inv ▷ closed D hs ≫ removeHandle D (b + a) a ▷ closed D hs

include h in
/-- **The two orders**, forwards. -/
theorem joinFirst_tubes :
    joinFirst D a b hs ≫ tubeInsert a b hs (loopTwist h * rightTube D) =
      joinFirst D a b hs ≫ tubeInsert a b hs (loopTwist h * leftTube D) := by
  have e := congrArg (fun z => (α_ _ _ _).inv ≫ z ▷ closed D hs) (join_insert_turn h a b)
  simp only [comp_whiskerRight] at e
  exact (Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm)

include h in
/-- **The two orders**, backwards. -/
theorem tubes_splitFirst :
    tubeRemove a b hs (loopTwist h * rightTube D) ≫ splitFirst D a b hs =
      tubeRemove a b hs (loopTwist h * leftTube D) ≫ splitFirst D a b hs := by
  have e := congrArg (fun z => z ▷ closed D hs ≫ (α_ _ _ _).hom) (turn_remove_split h a b)
  simp only [comp_whiskerRight, Category.assoc] at e
  exact (Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm)

include h in
/-- **The two sides pass each other.** -/
theorem tubes_pass :
    (tubeInsert a b hs (loopTwist h * rightTube D) ≫
        tubeRemove a b hs (loopTwist h * leftTube D) = splitFirst D a b hs ≫ joinFirst D a b hs) ∧
      tubeInsert a b hs (loopTwist h * leftTube D) ≫
        tubeRemove a b hs (loopTwist h * rightTube D) =
          splitFirst D a b hs ≫ joinFirst D a b hs := by
  obtain ⟨e, e'⟩ := insert_turns_remove h a b
  constructor
  · have k := congrArg (fun z => z ▷ closed D hs) e
    simp only [comp_whiskerRight] at k
    exact (Category.assoc _ _ _).trans (k.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (α_ _ _ _) _))).symm)
  · have k := congrArg (fun z => z ▷ closed D hs) e'
    simp only [comp_whiskerRight] at k
    exact (Category.assoc _ _ _).trans (k.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (α_ _ _ _) _))).symm)

end BordismPresentation.StandardSquare
