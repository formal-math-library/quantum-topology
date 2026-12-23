import Canon.Lemmas.Autonomous.ListCross
import Canon.Lemmas.RibbonGraph.Eval.ListObj
import Canon.Lemmas.Tangle.Coloured.Value
import Canon.Lemmas.TensorCat.TwistKink

/-!
# The slabs of the two sides of a move

Slabs with one coupon, one turn or one crossing of neighbours have as their morphisms coupons,
pairings and braidings between the products of the words of their rows.  For the shapes of the
drawings of the patterns `{1, 4}`, `{0, 1}`, `{3, 4}` an identity of the composites of coupons,
pairings and braidings passes to the composites of the slabs.

## Main definitions

* `DefectTQFT.SurgeryHQFT.couponSlab`, `DefectTQFT.SurgeryHQFT.cupSlab`,
  `DefectTQFT.SurgeryHQFT.capSlab`, `DefectTQFT.SurgeryHQFT.crossSlab`: the morphisms of slabs.

## Main results

* `DefectTQFT.SurgeryHQFT.oneFour_slabs`, `DefectTQFT.SurgeryHQFT.zeroOne_slabs`,
  `DefectTQFT.SurgeryHQFT.threeFour_slabs`, each with an `_opposite` companion.
* `DefectTQFT.SurgeryHQFT.oneFour_two_slabs`, `DefectTQFT.SurgeryHQFT.oneFour_two_slabs_opposite`:
  the two side of `{1, 4}` with one coupon to a band.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open RibbonGraphB Autonomous Autonomous.WordCat TangleB.RibbonCat

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Preadditive D]

/-- The slab of a coupon behind the places of `l` and before those of `r`. -/
abbrev couponSlab (l a b r : List (D × Bool))
    (f : RibbonGraphB.tensorList (a.map signedObj) ⟶ RibbonGraphB.tensorList (b.map signedObj)) :
    listObj signedObj (l ++ (a ++ r)) ⟶ listObj signedObj (l ++ (b ++ r)) :=
  listWhiskerLeft signedObj l ((appIso signedObj a r).hom ≫
    ((tensorListIso signedObj a).inv ≫ f ≫ (tensorListIso signedObj b).hom) ▷
      listObj signedObj r ≫ (appIso signedObj b r).inv)

/-- The slab of a cup of the colour `V`, of sign `d` on the left. -/
abbrev cupSlab (θ : 𝟭 D ≅ 𝟭 D) (l : List (D × Bool)) (V : D) (d : Bool) (r : List (D × Bool)) :
    listObj signedObj (l ++ ([] ++ r)) ⟶ listObj signedObj (l ++ ([(V, d), (V, !d)] ++ r)) :=
  listWhiskerLeft signedObj l ((appIso signedObj [] r).hom ≫
    ((valuation θ V).gen (.cup d) : listObj signedObj [] ⟶
      listObj signedObj [(V, d), (V, !d)]) ▷ listObj signedObj r ≫
    (appIso signedObj [(V, d), (V, !d)] r).inv)

/-- The slab of a cap of the colour `V`, of sign `d` on the right. -/
abbrev capSlab (θ : 𝟭 D ≅ 𝟭 D) (l : List (D × Bool)) (V : D) (d : Bool) (r : List (D × Bool)) :
    listObj signedObj (l ++ ([(V, !d), (V, d)] ++ r)) ⟶ listObj signedObj (l ++ ([] ++ r)) :=
  listWhiskerLeft signedObj l ((appIso signedObj [(V, !d), (V, d)] r).hom ≫
    ((valuation θ V).gen (.cap d) : listObj signedObj [(V, !d), (V, d)] ⟶
      listObj signedObj []) ▷ listObj signedObj r ≫
    (appIso signedObj [] r).inv)

/-- The slab of a crossing of neighbours, the one that moves right in front for `p = true`. -/
abbrev crossSlab (l : List (D × Bool)) (p : Bool) (y t : D × Bool) (r : List (D × Bool)) :
    listObj signedObj (l ++ y :: t :: r) ⟶ listObj signedObj (l ++ t :: y :: r) :=
  listWhiskerLeft signedObj l (passMap signedObj p y [t] r)

variable {k : Type w} [Semiring k] [Linear k D] {A B E F G Q S T V W : D}
  {d : k}

/-- **The slabs of the move `{1, 4}`**, from the identity of its coupons. -/
theorem oneFour_slabs {t₁ : A ⊗ F ⟶ G ⊗ S} {t₂ : S ⊗ Q ⟶ T ⊗ V} {t₃ : G ⊗ T ⟶ E ⊗ W}
    {u₁ : F ⊗ Q ⟶ B ⊗ W} {u₂ : A ⊗ B ⟶ E ⊗ V}
    (h : (α_ A F Q).inv ≫ t₁ ▷ Q ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ V ≫
        (α_ _ _ _).hom =
      d • (A ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ W ≫ (α_ _ _ _).hom ≫ E ◁ (β_ W V).inv)) :
    couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(Q, true)] t₁ ≫
        couponSlab [(G, true)] [(S, true), (Q, true)] [(T, true), (V, true)] [] t₂ ≫
        couponSlab [] [(G, true), (T, true)] [(E, true), (W, true)] [(V, true)] t₃ =
      d • (couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (W, true)] [] u₁ ≫
        couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(W, true)] u₂ ≫
        crossSlab [(E, true)] false (V, true) (W, true) []) := by
  have h' := congrArg (fun z => (A ◁ F ◁ (ρ_ Q).hom) ≫ z ≫ (E ◁ W ◁ (ρ_ V).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · dsimp [couponSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso, tensorListCons,
      Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    dsimp [couponSlab, crossSlab, listWhiskerLeft, passMap, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    rw [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal

/-- **The slabs of the move `{1, 4}`** with the signs changed. -/
theorem oneFour_slabs_opposite {t₁ : E ⊗ W ⟶ G ⊗ T} {t₂ : T ⊗ V ⟶ S ⊗ Q} {t₃ : G ⊗ S ⟶ A ⊗ F}
    {u₁ : E ⊗ V ⟶ A ⊗ B} {u₂ : B ⊗ W ⟶ F ⊗ Q}
    (h : (α_ E W V).inv ≫ t₁ ▷ V ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ Q ≫
        (α_ _ _ _).hom =
      d • (E ◁ (β_ W V).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ W ≫ (α_ _ _ _).hom ≫ A ◁ u₂)) :
    couponSlab [] [(E, true), (W, true)] [(G, true), (T, true)] [(V, true)] t₁ ≫
        couponSlab [(G, true)] [(T, true), (V, true)] [(S, true), (Q, true)] [] t₂ ≫
        couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(Q, true)] t₃ =
      d • (crossSlab [(E, true)] true (W, true) (V, true) [] ≫
        couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(W, true)] u₁ ≫
        couponSlab [(A, true)] [(B, true), (W, true)] [(F, true), (Q, true)] [] u₂) := by
  have h' := congrArg (fun z => (E ◁ W ◁ (ρ_ V).hom) ≫ z ≫ (A ◁ F ◁ (ρ_ Q).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · dsimp [couponSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso, tensorListCons,
      Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    dsimp [couponSlab, crossSlab, listWhiskerLeft, passMap, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    rw [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal

omit [RightRigidCategory D] [Preadditive D] in
/-- A strand that passes in front of the strands of a morphism, to its left and back over the
first of them, crosses behind it the last one only. -/
theorem pass_around (u : A ⊗ B ⟶ E ⊗ V) :
    (α_ A B W).inv ≫ u ▷ W ≫ (α_ E V W).hom ≫ E ◁ (β_ W V).inv =
      A ◁ (β_ W B).inv ≫ (α_ A W B).inv ≫ (β_ W A).inv ▷ B ≫ (α_ W A B).hom ≫ W ◁ u ≫
        (α_ W E V).inv ≫ (β_ W E).hom ▷ V ≫ (α_ E W V).hom := by
  calc _ = 𝟙 _ ⊗≫ u ▷ W ⊗≫ E ◁ (β_ W V).inv ⊗≫
        ((β_ W E).inv ≫ (β_ W E).hom) ▷ V ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ W ≫ (β_ W (E ⊗ V)).inv) ⊗≫ (β_ W E).hom ▷ V ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W (A ⊗ B)).inv ≫ W ◁ u) ⊗≫ (β_ W E).hom ▷ V ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_inv_naturality_left]
    _ = _ := by
        rw [BraidedCategory.braiding_tensor_right_inv]; monoidal

omit [RightRigidCategory D] [Preadditive D] in
/-- A strand that passes in front of the strands of a morphism, over the first of them to the left
and back, crosses in front of the last one only. -/
theorem pass_around_opposite (u : E ⊗ V ⟶ A ⊗ B) :
    E ◁ (β_ W V).hom ≫ (α_ E V W).inv ≫ u ▷ W ≫ (α_ A B W).hom =
      (α_ E W V).inv ≫ (β_ W E).inv ▷ V ≫ (α_ W E V).hom ≫ W ◁ u ≫ (α_ W A B).inv ≫
        (β_ W A).hom ▷ B ≫ (α_ A W B).hom ≫ A ◁ (β_ W B).hom := by
  calc _ = 𝟙 _ ⊗≫ ((β_ W E).inv ≫ (β_ W E).hom) ▷ V ⊗≫ E ◁ (β_ W V).hom ⊗≫ u ▷ W ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ W E).inv ▷ V ⊗≫ ((β_ W (E ⊗ V)).hom ≫ u ▷ W) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ W E).inv ▷ V ⊗≫ (W ◁ u ≫ (β_ W (A ⊗ B)).hom) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal

omit [Preadditive D] in
/-- **The two side of the move `{1, 4}` in separate bands**: the strand that crosses at the end
passes in front of the others to the left and back. -/
theorem oneFour_two_slabs {u₁ : F ⊗ Q ⟶ B ⊗ W} {u₂ : A ⊗ B ⟶ E ⊗ V} :
    couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (W, true)] [] u₁ ≫
        crossSlab [(A, true)] false (B, true) (W, true) [] ≫
        crossSlab [] false (A, true) (W, true) [(B, true)] ≫
        couponSlab [(W, true)] [(A, true), (B, true)] [(E, true), (V, true)] [] u₂ ≫
        crossSlab [] true (W, true) (E, true) [(V, true)] =
      couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (W, true)] [] u₁ ≫
        couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(W, true)] u₂ ≫
        crossSlab [(E, true)] false (V, true) (W, true) [] := by
  have h := congrArg
    (fun z => (A ◁ F ◁ (ρ_ Q).hom ≫ A ◁ u₁) ≫ z ≫ E ◁ W ◁ (ρ_ V).inv) (pass_around (W := W) u₂)
  refine Eq.trans ?_ (h.symm.trans ?_)
  all_goals
    dsimp [couponSlab, crossSlab, listWhiskerLeft, passMap, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal

omit [Preadditive D] in
/-- **The two side of the move `{1, 4}` in separate bands**, the signs changed. -/
theorem oneFour_two_slabs_opposite {u₁ : E ⊗ V ⟶ A ⊗ B} {u₂ : B ⊗ W ⟶ F ⊗ Q} :
    crossSlab [] false (E, true) (W, true) [(V, true)] ≫
        couponSlab [(W, true)] [(E, true), (V, true)] [(A, true), (B, true)] [] u₁ ≫
        crossSlab [] true (W, true) (A, true) [(B, true)] ≫
        crossSlab [(A, true)] true (W, true) (B, true) [] ≫
        couponSlab [(A, true)] [(B, true), (W, true)] [(F, true), (Q, true)] [] u₂ =
      crossSlab [(E, true)] true (W, true) (V, true) [] ≫
        couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(W, true)] u₁ ≫
        couponSlab [(A, true)] [(B, true), (W, true)] [(F, true), (Q, true)] [] u₂ := by
  have h := congrArg (fun z => E ◁ W ◁ (ρ_ V).hom ≫ z ≫ (A ◁ u₂ ≫ A ◁ F ◁ (ρ_ Q).inv))
    (pass_around_opposite (W := W) u₁)
  refine Eq.trans ?_ (h.symm.trans ?_)
  all_goals
    dsimp [couponSlab, crossSlab, listWhiskerLeft, passMap, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal

section Pivotal

variable [PivotalCategoryB D]

omit [Preadditive D] in
/-- The cup of the colour on the left is the coevaluation. -/
theorem valuation_cup_true (X : D) :
    (valuation (pivotalTwist D pivotalIso pivotalIso_naturality)
        X).gen (.cup true) = η_ X (Xᘁ : D) ≫ X ◁ (ρ_ (Xᘁ : D)).inv :=
  rfl

omit [Preadditive D] in
/-- The cup of the dual on the left is the coevaluation of the left duality. -/
theorem valuation_cup_false (X : D) :
    (valuation (pivotalTwist D pivotalIso pivotalIso_naturality) X).gen (.cup false) =
      @ExactPairing.coevaluation D _ _ (Xᘁ : D) X (leftDualPairing X) ≫
        (Xᘁ : D) ◁ (ρ_ X).inv := by
  rw [leftDualPairing_coevaluation_eq_twistedPairing]
  rfl

omit [Preadditive D] in
/-- The cap of the colour on the right is the evaluation. -/
theorem valuation_cap_true (X : D) :
    (valuation (pivotalTwist D pivotalIso pivotalIso_naturality)
        X).gen (.cap true) = (Xᘁ : D) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : D) :=
  rfl

omit [Preadditive D] in
/-- The cap of the dual on the right is the evaluation of the left duality. -/
theorem valuation_cap_false (X : D) :
    (valuation (pivotalTwist D pivotalIso pivotalIso_naturality)
        X).gen (.cap false) = X ◁ (ρ_ (Xᘁ : D)).hom ≫
      @ExactPairing.evaluation D _ _ (Xᘁ : D) X (leftDualPairing X) := by
  rw [leftDualPairing_evaluation_eq_twistedPairing]
  rfl

/-- **The slabs of the move `{0, 1}`**, from the identity of its coupons. -/
theorem zeroOne_slabs {t₁ : B ⊗ W ⟶ F ⊗ Q} {t₂ : A ⊗ F ⟶ G ⊗ S} {t₃ : G ⊗ T ⟶ E ⊗ W}
    {u₁ : A ⊗ B ⟶ E ⊗ V} {u₂ : T ⊗ V ⟶ S ⊗ Q}
    (h : (𝟙 (A ⊗ (B ⊗ (Qᘁ : D))) ⊗≫
        (A ⊗ B) ◁ η_ W (Wᘁ : D) ▷ (Qᘁ : D) ⊗≫
        A ◁ t₁ ▷ ((Wᘁ : D) ⊗ (Qᘁ : D)) ⊗≫
        (A ⊗ F) ◁ (β_ (Wᘁ : D) Q).inv ▷ (Qᘁ : D) ⊗≫
        ((A ⊗ F) ⊗ (Wᘁ : D)) ◁ @ExactPairing.evaluation D _ _ (Qᘁ : D) Q
            (leftDualPairing Q) ⊗≫
        t₂ ▷ (Wᘁ : D) ⊗≫
        G ◁ (β_ (Wᘁ : D) S).inv ⊗≫
        G ◁ η_ T (Tᘁ : D) ▷ ((Wᘁ : D) ⊗ S) ⊗≫
        t₃ ▷ ((Tᘁ : D) ⊗ ((Wᘁ : D) ⊗ S)) ⊗≫
        E ◁ (β_ W (Tᘁ : D)).hom ▷ ((Wᘁ : D) ⊗ S) ⊗≫
        (E ⊗ (Tᘁ : D)) ◁ @ExactPairing.evaluation D _ _ (Wᘁ : D) W
            (leftDualPairing W) ▷ S ⊗≫
        𝟙 (E ⊗ ((Tᘁ : D) ⊗ S))) =
      d • (𝟙 (A ⊗ (B ⊗ (Qᘁ : D))) ⊗≫
        u₁ ▷ (Qᘁ : D) ⊗≫
        E ◁ @ExactPairing.coevaluation D _ _ (Tᘁ : D) T
            (leftDualPairing T) ▷ (V ⊗ (Qᘁ : D)) ⊗≫
        (E ⊗ (Tᘁ : D)) ◁ u₂ ▷ (Qᘁ : D) ⊗≫
        ((E ⊗ (Tᘁ : D)) ⊗ S) ◁ @ExactPairing.evaluation D _ _ (Qᘁ : D) Q
            (leftDualPairing Q) ⊗≫
        𝟙 (E ⊗ ((Tᘁ : D) ⊗ S)))) :
    cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
        [(A, true), (B, true)] W true [(Q, false)] ≫
        couponSlab [(A, true)] [(B, true), (W, true)] [(F, true), (Q, true)]
          [(W, false), (Q, false)] t₁ ≫
        crossSlab [(A, true), (F, true)] false (Q, true) (W, false) [(Q, false)] ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(A, true), (F, true), (W, false)] Q false [] ≫
        couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(W, false)] t₂ ≫
        crossSlab [(G, true)] false (S, true) (W, false) [] ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(G, true)] T true [(W, false), (S, true)] ≫
        couponSlab [] [(G, true), (T, true)] [(E, true), (W, true)]
          [(T, false), (W, false), (S, true)] t₃ ≫
        crossSlab [(E, true)] true (W, true) (T, false) [(W, false), (S, true)] ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true), (T, false)] W false [(S, true)] =
      d • (couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(Q, false)] u₁ ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true)] T false [(V, true), (Q, false)] ≫
        couponSlab [(E, true), (T, false)] [(T, true), (V, true)] [(S, true), (Q, true)]
          [(Q, false)] u₂ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true), (T, false), (S, true)] Q false []) := by
  have h' := congrArg (fun z => (A ◁ B ◁ (ρ_ (Qᘁ : D)).hom) ≫ z ≫ (E ◁ (Tᘁ : D) ◁ (ρ_ S).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, crossSlab, listWhiskerLeft, passMap, signedObj,
      valuationObj, tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
      RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    simp only [cupSlab, capSlab, valuation_cup_false, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal

/-- **The slabs of the move `{0, 1}`** with the signs changed. -/
theorem zeroOne_slabs_opposite {t₁ : E ⊗ W ⟶ G ⊗ T} {t₂ : G ⊗ S ⟶ A ⊗ F} {t₃ : F ⊗ Q ⟶ B ⊗ W}
    {u₁ : S ⊗ Q ⟶ T ⊗ V} {u₂ : E ⊗ V ⟶ A ⊗ B}
    (h : (𝟙 (E ⊗ ((Tᘁ : D) ⊗ S)) ⊗≫
        (E ⊗ (Tᘁ : D)) ◁ η_ W (Wᘁ : D) ▷ S ⊗≫
        E ◁ (β_ W (Tᘁ : D)).inv ▷ ((Wᘁ : D) ⊗ S) ⊗≫
        t₁ ▷ ((Tᘁ : D) ⊗ ((Wᘁ : D) ⊗ S)) ⊗≫
        G ◁ @ExactPairing.evaluation D _ _ (Tᘁ : D) T
            (leftDualPairing T) ▷ ((Wᘁ : D) ⊗ S) ⊗≫
        G ◁ (β_ (Wᘁ : D) S).hom ⊗≫
        t₂ ▷ (Wᘁ : D) ⊗≫
        ((A ⊗ F) ⊗ (Wᘁ : D)) ◁ η_ Q (Qᘁ : D) ⊗≫
        (A ⊗ F) ◁ (β_ (Wᘁ : D) Q).hom ▷ (Qᘁ : D) ⊗≫
        A ◁ t₃ ▷ ((Wᘁ : D) ⊗ (Qᘁ : D)) ⊗≫
        (A ⊗ B) ◁ @ExactPairing.evaluation D _ _ (Wᘁ : D) W
            (leftDualPairing W) ▷ (Qᘁ : D) ⊗≫
        𝟙 (A ⊗ (B ⊗ (Qᘁ : D)))) =
      d • (𝟙 (E ⊗ ((Tᘁ : D) ⊗ S)) ⊗≫
        (E ⊗ ((Tᘁ : D) ⊗ S)) ◁ η_ Q (Qᘁ : D) ⊗≫
        (E ⊗ (Tᘁ : D)) ◁ u₁ ▷ (Qᘁ : D) ⊗≫
        E ◁ ε_ T (Tᘁ : D) ▷ (V ⊗ (Qᘁ : D)) ⊗≫
        u₂ ▷ (Qᘁ : D) ⊗≫
        𝟙 (A ⊗ (B ⊗ (Qᘁ : D))))) :
    cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
        [(E, true), (T, false)] W true [(S, true)] ≫
        crossSlab [(E, true)] false (T, false) (W, true) [(W, false), (S, true)] ≫
        couponSlab [] [(E, true), (W, true)] [(G, true), (T, true)]
          [(T, false), (W, false), (S, true)] t₁ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(G, true)] T false [(W, false), (S, true)] ≫
        crossSlab [(G, true)] true (W, false) (S, true) [] ≫
        couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(W, false)] t₂ ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(A, true), (F, true), (W, false)] Q true [] ≫
        crossSlab [(A, true), (F, true)] true (W, false) (Q, true) [(Q, false)] ≫
        couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (W, true)]
          [(W, false), (Q, false)] t₃ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(A, true), (B, true)] W false [(Q, false)] =
      d • (cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
          [(E, true), (T, false), (S, true)] Q true [] ≫
        couponSlab [(E, true), (T, false)] [(S, true), (Q, true)] [(T, true), (V, true)]
          [(Q, false)] u₁ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true)] T true [(V, true), (Q, false)] ≫
        couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(Q, false)] u₂) := by
  have h' := congrArg (fun z => (E ◁ (Tᘁ : D) ◁ (ρ_ S).hom) ≫ z ≫ (A ◁ B ◁ (ρ_ (Qᘁ : D)).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, crossSlab, listWhiskerLeft, passMap, signedObj,
      valuationObj, tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
      RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_true]
    dsimp [couponSlab, cupSlab, capSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal

/-- **The slabs of the move `{3, 4}`**, from the identity of its coupons. -/
theorem threeFour_slabs {t₁ : E ⊗ V ⟶ A ⊗ B} {t₂ : A ⊗ F ⟶ G ⊗ S} {t₃ : S ⊗ Q ⟶ T ⊗ V}
    {u₁ : F ⊗ Q ⟶ B ⊗ W} {u₂ : E ⊗ W ⟶ G ⊗ T}
    (h : (𝟙 (E ⊗ ((Bᘁ : D) ⊗ F)) ⊗≫
        E ◁ η_ V (Vᘁ : D) ▷ ((Bᘁ : D) ⊗ F) ⊗≫
        t₁ ▷ ((Vᘁ : D) ⊗ ((Bᘁ : D) ⊗ F)) ⊗≫
        A ◁ (β_ B (Vᘁ : D)).hom ▷ ((Bᘁ : D) ⊗ F) ⊗≫
        (A ⊗ (Vᘁ : D)) ◁ @ExactPairing.evaluation D _ _ (Bᘁ : D) B
            (leftDualPairing B) ▷ F ⊗≫
        A ◁ (β_ F (Vᘁ : D)).inv ⊗≫
        t₂ ▷ (Vᘁ : D) ⊗≫
        (G ⊗ S) ◁ η_ Q (Qᘁ : D) ▷ (Vᘁ : D) ⊗≫
        G ◁ t₃ ▷ ((Qᘁ : D) ⊗ (Vᘁ : D)) ⊗≫
        (G ⊗ T) ◁ (β_ (Qᘁ : D) V).inv ▷ (Vᘁ : D) ⊗≫
        ((G ⊗ T) ⊗ (Qᘁ : D)) ◁ @ExactPairing.evaluation D _ _ (Vᘁ : D) V
            (leftDualPairing V) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : D)))) =
      d • (𝟙 (E ⊗ ((Bᘁ : D) ⊗ F)) ⊗≫
        (E ⊗ ((Bᘁ : D) ⊗ F)) ◁ η_ Q (Qᘁ : D) ⊗≫
        (E ⊗ (Bᘁ : D)) ◁ u₁ ▷ (Qᘁ : D) ⊗≫
        E ◁ ε_ B (Bᘁ : D) ▷ (W ⊗ (Qᘁ : D)) ⊗≫
        u₂ ▷ (Qᘁ : D) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : D))))) :
    cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
        [(E, true)] V true [(B, false), (F, true)] ≫
        couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)]
          [(V, false), (B, false), (F, true)] t₁ ≫
        crossSlab [(A, true)] true (B, true) (V, false) [(B, false), (F, true)] ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(A, true), (V, false)] B false [(F, true)] ≫
        crossSlab [(A, true)] false (V, false) (F, true) [] ≫
        couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(V, false)] t₂ ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(G, true), (S, true)] Q true [(V, false)] ≫
        couponSlab [(G, true)] [(S, true), (Q, true)] [(T, true), (V, true)]
          [(Q, false), (V, false)] t₃ ≫
        crossSlab [(G, true), (T, true)] false (V, true) (Q, false) [(V, false)] ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(G, true), (T, true), (Q, false)] V false [] =
      d • (cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
          [(E, true), (B, false), (F, true)] Q true [] ≫
        couponSlab [(E, true), (B, false)] [(F, true), (Q, true)] [(B, true), (W, true)]
          [(Q, false)] u₁ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true)] B true [(W, true), (Q, false)] ≫
        couponSlab [] [(E, true), (W, true)] [(G, true), (T, true)] [(Q, false)] u₂) := by
  have h' := congrArg (fun z => (E ◁ (Bᘁ : D) ◁ (ρ_ F).hom) ≫ z ≫ (G ◁ T ◁ (ρ_ (Qᘁ : D)).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, crossSlab, listWhiskerLeft, passMap, signedObj,
      valuationObj, tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
      RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_true]
    dsimp [couponSlab, cupSlab, capSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal

/-- **The slabs of the move `{3, 4}`** with the signs changed. -/
theorem threeFour_slabs_opposite {t₁ : T ⊗ V ⟶ S ⊗ Q} {t₂ : G ⊗ S ⟶ A ⊗ F} {t₃ : A ⊗ B ⟶ E ⊗ V}
    {u₁ : G ⊗ T ⟶ E ⊗ W} {u₂ : B ⊗ W ⟶ F ⊗ Q}
    (h : (𝟙 (G ⊗ (T ⊗ (Qᘁ : D))) ⊗≫
        ((G ⊗ T) ⊗ (Qᘁ : D)) ◁ η_ V (Vᘁ : D) ⊗≫
        (G ⊗ T) ◁ (β_ (Qᘁ : D) V).hom ▷ (Vᘁ : D) ⊗≫
        G ◁ t₁ ▷ ((Qᘁ : D) ⊗ (Vᘁ : D)) ⊗≫
        (G ⊗ S) ◁ @ExactPairing.evaluation D _ _ (Qᘁ : D) Q
            (leftDualPairing Q) ▷ (Vᘁ : D) ⊗≫
        t₂ ▷ (Vᘁ : D) ⊗≫
        A ◁ (β_ F (Vᘁ : D)).hom ⊗≫
        (A ⊗ (Vᘁ : D)) ◁ η_ B (Bᘁ : D) ▷ F ⊗≫
        A ◁ (β_ B (Vᘁ : D)).inv ▷ ((Bᘁ : D) ⊗ F) ⊗≫
        t₃ ▷ ((Vᘁ : D) ⊗ ((Bᘁ : D) ⊗ F)) ⊗≫
        E ◁ @ExactPairing.evaluation D _ _ (Vᘁ : D) V
            (leftDualPairing V) ▷ ((Bᘁ : D) ⊗ F) ⊗≫
        𝟙 (E ⊗ ((Bᘁ : D) ⊗ F))) =
      d • (𝟙 (G ⊗ (T ⊗ (Qᘁ : D))) ⊗≫
        u₁ ▷ (Qᘁ : D) ⊗≫
        E ◁ @ExactPairing.coevaluation D _ _ (Bᘁ : D) B
            (leftDualPairing B) ▷ (W ⊗ (Qᘁ : D)) ⊗≫
        (E ⊗ (Bᘁ : D)) ◁ u₂ ▷ (Qᘁ : D) ⊗≫
        (E ⊗ ((Bᘁ : D) ⊗ F)) ◁ @ExactPairing.evaluation D _ _ (Qᘁ : D) Q
            (leftDualPairing Q) ⊗≫
        𝟙 (E ⊗ ((Bᘁ : D) ⊗ F)))) :
    cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
        [(G, true), (T, true), (Q, false)] V true [] ≫
        crossSlab [(G, true), (T, true)] true (Q, false) (V, true) [(V, false)] ≫
        couponSlab [(G, true)] [(T, true), (V, true)] [(S, true), (Q, true)]
          [(Q, false), (V, false)] t₁ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(G, true), (S, true)] Q false [(V, false)] ≫
        couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(V, false)] t₂ ≫
        crossSlab [(A, true)] true (F, true) (V, false) [] ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(A, true), (V, false)] B true [(F, true)] ≫
        crossSlab [(A, true)] false (V, false) (B, true) [(B, false), (F, true)] ≫
        couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)]
          [(V, false), (B, false), (F, true)] t₃ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true)] V false [(B, false), (F, true)] =
      d • (couponSlab [] [(G, true), (T, true)] [(E, true), (W, true)] [(Q, false)] u₁ ≫
        cupSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true)] B false [(W, true), (Q, false)] ≫
        couponSlab [(E, true), (B, false)] [(B, true), (W, true)] [(F, true), (Q, true)]
          [(Q, false)] u₂ ≫
        capSlab (pivotalTwist D pivotalIso pivotalIso_naturality)
            [(E, true), (B, false), (F, true)] Q false []) := by
  have h' := congrArg (fun z => (G ◁ T ◁ (ρ_ (Qᘁ : D)).hom) ≫ z ≫ (E ◁ (Bᘁ : D) ◁ (ρ_ F).inv)) h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp only [cupSlab, capSlab, valuation_cup_true, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, crossSlab, listWhiskerLeft, passMap, signedObj,
      valuationObj, tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
      RibbonGraphB.tensorList]
    simp only [crossMap_tensor_right, crossMap_unit_right]
    simp [crossMap]
    monoidal
  · simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    simp only [cupSlab, capSlab, valuation_cup_false, valuation_cap_false]
    dsimp [couponSlab, cupSlab, capSlab, listWhiskerLeft, signedObj, valuationObj, tensorListIso,
      tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
    simp
    monoidal

end Pivotal

end DefectTQFT.SurgeryHQFT

end
