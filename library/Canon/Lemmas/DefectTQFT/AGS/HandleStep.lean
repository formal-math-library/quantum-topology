import Canon.Lemmas.AGS.GenusFamilies

/-!
# One more handle, with its operators named

`AGS.IsHandleFamily.exists_succ` gives some handle family of genus `g + 1`; here it is named: the
old operators carried to the right, then the two families of the punctured torus on the new
factor.

## Main results

* `DefectTQFT.isHandleFamily_congr`: only the operators of the `2 g` loops matter.
* `DefectTQFT.isHandleFamily_succ`: the step of the induction.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory AGS

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {F : CoendAlgebra C} {t : ∀ V : C, V ⟶ V}

/-- Only the operators of the `2 g` loops matter. -/
theorem isHandleFamily_congr {g : ℕ} {W : C} {φ φ' : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsHandleFamily F t g φ) (h : ∀ i < 2 * g, φ i = φ' i) : IsHandleFamily F t g φ' where
  action i hi := h i hi ▸ hφ.action i hi
  exchange i j hij hj := h i (hij.trans hj) ▸ h j hj ▸ hφ.exchange i j hij hj
  faithful b hb := hφ.faithful b fun i hi V _ => by rw [hb i hi V, h i hi]
  commutator V := by
    obtain ⟨A, B, hAB, hprod⟩ := hφ.commutator V
    refine ⟨A, B, fun i => ?_, hprod⟩
    rw [← h (2 * i) (by omega), ← h (2 * i + 1) (by omega)]
    exact hAB i

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **One more handle.** The loops of a new handle act on a new factor `F` by the two families
of the punctured torus, carried past the old factors. -/
theorem isHandleFamily_succ {g : ℕ} {W : C} {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : _root_.AGS.IsHandleFamily F t g φ) {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
    (hΨa : IsActionFamily Ψ)
    (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X)
    {B : F.X ⊗ F.X ⟶ F.X}
    (hB : ∀ (V : C) [HasRightDual V],
      F.ι V ▷ F.X ≫ B = (α_ (Vᘁ : C) V F.X).hom ≫ dualEval V (Ψ V))
    (hT : IsFaithfulAction ((α_ F.X F.X F.X).hom ≫ F.X ◁ B ≫ F.mul))
    (ht : ∀ V : C, η_ V (Vᘁ : C) ≫ t V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) :
    IsHandleFamily F t (g + 1) (W := W ⊗ F.X) fun i V =>
      if i < 2 * g then extendRight F.X (φ i V)
      else if i = 2 * g then conjLeft W (regular F V) else conjLeft W (Ψ V) := by
  let φ' : ℕ → ∀ V : C, V ⊗ (W ⊗ F.X) ⟶ V ⊗ (W ⊗ F.X) := fun i V =>
    if i < 2 * g then extendRight F.X (φ i V)
    else if i = 2 * g then conjLeft W (regular F V) else conjLeft W (Ψ V)
  change IsHandleFamily F t (g + 1) φ'
  have h₀ : ∀ i < 2 * g, φ' i = fun V => extendRight F.X (φ i V) := fun i h => by
    funext V
    simp only [φ', if_pos h]
  have h₁ : φ' (2 * g) = fun V => conjLeft W (regular F V) := by
    funext V
    simp only [φ', lt_irrefl, if_false, if_true]
  have h₂ : φ' (2 * g + 1) = fun V => conjLeft W (Ψ V) := by
    funext V
    simp [φ']
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun b hb => ?_, fun V => ?_⟩
  · rcases (by omega : i < 2 * g ∨ i = 2 * g ∨ i = 2 * g + 1) with h | rfl | rfl
    · rw [h₀ i h]; exact (hφ.action i h).extendRight
    · rw [h₁]; exact (isActionFamily_regular F).conjLeft W
    · rw [h₂]; exact hΨa.conjLeft W
  · rcases (by omega : j < 2 * g ∨ (i < 2 * g ∧ 2 * g ≤ j) ∨ (i = 2 * g ∧ j = 2 * g + 1)) with
      h | ⟨h, h'⟩ | ⟨rfl, rfl⟩
    · rw [h₀ i (by omega), h₀ j h]
      exact (hφ.exchange i j hij h).extendRight F.X
    · simp only [if_neg (show ¬ i / 2 = j / 2 by omega)]
      rw [h₀ i h]
      rcases (by omega : j = 2 * g ∨ j = 2 * g + 1) with rfl | rfl
      · rw [h₁]; exact operatorExchange_extendRight_conjLeft (φ i) _
      · rw [h₂]; exact operatorExchange_extendRight_conjLeft (φ i) _
    · simp only [if_pos (show 2 * g / 2 = (2 * g + 1) / 2 by omega)]
      rw [h₁, h₂]
      exact OperatorExchange.conjLeft (fun U V => regular_exchange_loop F hΨ U V) W
  · have hex : ∀ i, ∃ a : F.X ⊗ W ⟶ W, i < 2 * g → ∀ (V : C) [HasRightDual V],
        F.ι V ▷ W ≫ a = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ i V) := fun i => by
      by_cases h : i < 2 * g
      · obtain ⟨a, ha⟩ := exists_action_of_natural F (φ i) (hφ.action i h).natural
        exact ⟨a, fun _ => ha⟩
      · obtain ⟨a, -⟩ := exists_action_of_natural F (fun V => 𝟙 (V ⊗ W)) (by simp)
        exact ⟨a, fun h' => absurd h' h⟩
    choose a ha using hex
    have hold : ∀ i < 2 * g, b i = (α_ F.X W F.X).inv ≫ a i ▷ F.X := fun i h =>
      F.whiskerRight_hom_ext _ fun V _ => by
        rw [hb i (by omega), h₀ i h, dualEval_extendRight, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight, ha i h]
    have hnew : ∀ (i : ℕ) (c : F.X ⊗ F.X ⟶ F.X) (ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X),
        i < 2 * (g + 1) → φ' i = (fun V => conjLeft W (ψ V)) →
        (∀ (V : C) [HasRightDual V],
          F.ι V ▷ F.X ≫ c = (α_ (Vᘁ : C) V F.X).hom ≫ dualEval V (ψ V)) →
        b i = (α_ F.X W F.X).inv ≫ (β_ F.X W).hom ▷ F.X ≫ (α_ W F.X F.X).hom ≫ W ◁ c :=
      fun i c ψ hi hi' hc => F.whiskerRight_hom_ext _ fun V _ => by
        rw [hb i hi, hi', dualEval_conjLeft, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc,
          associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hc]
    have hreg : ∀ (V : C) [HasRightDual V],
        F.ι V ▷ F.X ≫ F.mul = (α_ (Vᘁ : C) V F.X).hom ≫ dualEval V (regular F V) := fun V _ => by
      rw [whiskerRight_comp_eq]
      congr 2
      have e := @natural_matrixOperator C _ _ _ F F.X F.X F.mul V V _
        (RightRigidCategory.rightDual V) (𝟙 V)
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at e
      exact e.symm
    have eA := hnew (2 * g) F.mul (regular F) (by omega) h₁ hreg
    have eB := hnew (2 * g + 1) B Ψ (by omega) h₂ hB
    have hf := IsFaithfulAction.tensor (W := W) (W' := F.X)
      (hφ.faithful a fun i h => ha i h) hT
    refine isFaithfulAction_of_bijective fun Z => ?_
    set L := GluingPattern.tensorPow F.X (2 * g)
    let T : (L ⊗ (F.X ⊗ F.X)) ⊗ (W ⊗ F.X) ⟶ W ⊗ F.X :=
      (α_ L (F.X ⊗ F.X) (W ⊗ F.X)).hom ≫ L ◁ ((α_ (F.X ⊗ F.X) W F.X).inv ≫
        (β_ (F.X ⊗ F.X) W).hom ▷ F.X ≫ (α_ W (F.X ⊗ F.X) F.X).hom ≫
          W ◁ ((α_ F.X F.X F.X).hom ≫ F.X ◁ B ≫ F.mul)) ≫
        (α_ L W F.X).inv ≫ iterAction a (2 * g) ▷ F.X
    have e : iterAction b (2 * (g + 1)) = (α_ L F.X F.X).hom ▷ (W ⊗ F.X) ≫ T := by
      change (α_ (L ⊗ F.X) F.X (W ⊗ F.X)).hom ≫ (L ⊗ F.X) ◁ b (2 * g + 1) ≫
        (α_ L F.X (W ⊗ F.X)).hom ≫ L ◁ b (2 * g) ≫ iterAction b (2 * g) = _
      rw [iterAction_extendRight F.X a b (2 * g) hold, eA, eB]
      simp only [T, braiding_tensor_left_hom]
      symm
      calc _ = 𝟙 _ ⊗≫ L ◁ F.X ◁ (β_ F.X W).hom ▷ F.X ⊗≫
            L ◁ ((β_ F.X W).hom ▷ (F.X ⊗ F.X) ≫ (W ⊗ F.X) ◁ B) ⊗≫
            L ◁ W ◁ F.mul ⊗≫ iterAction a (2 * g) ▷ F.X ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    have hbij := IsFaithfulAction.bijective hf Z
    have e' : (fun x : Z ⟶ GluingPattern.tensorPow F.X (2 * (g + 1)) =>
        x ▷ (W ⊗ F.X) ≫ iterAction b (2 * (g + 1))) =
        (fun y : Z ⟶ L ⊗ (F.X ⊗ F.X) => y ▷ (W ⊗ F.X) ≫ T) ∘
          fun x : Z ⟶ (L ⊗ F.X) ⊗ F.X => x ≫ (α_ L F.X F.X).hom := by
      funext x
      simp only [e]
      exact (comp_whiskerRight_assoc x (α_ L F.X F.X).hom (W ⊗ F.X) T).symm
    refine e' ▸ hbij.comp ⟨fun x y h => (Iso.cancel_iso_hom_right x y _).1 h,
      fun y => ⟨y ≫ (α_ L F.X F.X).inv, ?_⟩⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (y ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id y))
  · obtain ⟨A, A', hA, hprod⟩ := hφ.commutator V
    have := (isActionFamily_regular F).isIso V
    have := hΨa.isIso V
    let e : End (V ⊗ W) →* End (V ⊗ (W ⊗ F.X)) :=
      { toFun := fun h => extendRight F.X h
        map_one' := by simp [extendRight, End.one_def]
        map_mul' := fun h h' => by simp [extendRight, End.mul_def] }
    let c : End (V ⊗ F.X) →* End (V ⊗ (W ⊗ F.X)) :=
      { toFun := fun h => conjLeft W h
        map_one' := conjLeft_id W
        map_mul' := fun h h' => conjLeft_comp W h' h }
    let R : (End (V ⊗ F.X))ˣ := ⟨regular F V, inv (regular F V), by simp [End.mul_def, End.one_def],
      by simp [End.mul_def, End.one_def]⟩
    let P : (End (V ⊗ F.X))ˣ := ⟨Ψ V, inv (Ψ V), by simp [End.mul_def, End.one_def],
      by simp [End.mul_def, End.one_def]⟩
    refine ⟨Fin.lastCases (Units.map c R) fun i => Units.map e (A i),
      Fin.lastCases (Units.map c P) fun i => Units.map e (A' i), fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.lastCases_last, Fin.val_last, h₁, h₂]
        exact ⟨rfl, rfl⟩
      · simp only [Fin.lastCases_castSucc, Fin.val_castSucc, h₀ _ (show 2 * (i : ℕ) < 2 * g by
          omega), h₀ _ (show 2 * (i : ℕ) + 1 < 2 * g by omega)]
        exact ⟨congrArg e (hA i).1, congrArg e (hA i).2⟩
    · rw [List.finRange_succ_last, List.map_append, List.map_map, List.prod_append]
      have hold : ((List.finRange g).map ((fun i : Fin (g + 1) =>
            (Fin.lastCases (Units.map c R) (fun i => Units.map e (A i)) i) *
              (Fin.lastCases (Units.map c P) (fun i => Units.map e (A' i)) i)⁻¹ *
              (Fin.lastCases (Units.map c R) (fun i => Units.map e (A i)) i)⁻¹ *
              (Fin.lastCases (Units.map c P) (fun i => Units.map e (A' i)) i)) ∘
            Fin.castSucc)).prod =
          Units.map e ((List.finRange g).map fun i => A i * (A' i)⁻¹ * (A i)⁻¹ * A' i).prod := by
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, Fin.lastCases_castSucc, map_mul, map_inv]
      rw [hold]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Fin.lastCases_last, ← map_inv, ← map_mul, Units.val_mul, Units.coe_map, hprod]
      have hk := regular_commutator_loop F hΨ V (t V) (ht V)
      have hcom : (R : End (V ⊗ F.X)) * ↑P⁻¹ * ↑R⁻¹ * ↑P =
          t V ▷ F.X ≫ (β_ V F.X).hom ≫ (β_ F.X V).hom := by
        change Ψ V ≫ inv (regular F V) ≫ inv (Ψ V) ≫ regular F V = _
        rw [← hk]
        simp
      rw [hcom, End.mul_def]
      change conjLeft W (_ ≫ _ ≫ _) ≫ extendRight F.X (_ ≫ _) = _
      have hs : ∀ (s : V ⟶ V) {Y : C},
          ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ s ▷ Y = s ▷ Y ≫ (β_ V Y).hom ≫ (β_ Y V).hom :=
        fun s {Y} => by
          rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
      set s : V ⟶ V := End.asHom (End.of (t V) ^ g)
      have hcs : conjLeft W ((β_ V F.X).hom ≫ (β_ F.X V).hom) ≫ s ▷ (W ⊗ F.X) =
          s ▷ (W ⊗ F.X) ≫ conjLeft W ((β_ V F.X).hom ≫ (β_ F.X V).hom) := by
        rw [← conjLeft_whiskerRight W s (Q := F.X), ← conjLeft_comp, ← conjLeft_comp, hs]
      rw [pow_succ, End.mul_def, monodromy_tensor_right, conjLeft_comp, conjLeft_whiskerRight]
      simp only [extendRight, comp_whiskerRight, Category.assoc]
      rw [← associator_inv_naturality_left_assoc, reassoc_of% hcs]

end DefectTQFT
