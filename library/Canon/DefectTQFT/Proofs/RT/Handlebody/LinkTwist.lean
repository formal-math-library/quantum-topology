/-
The inverse twist element of the regular family against a linking leg.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Rows
import Canon.Lemmas.AGS.BoundaryAlgebra
import Canon.Lemmas.DefectTQFT.AGS.LoopElementNaturality
import Canon.Lemmas.DefectTQFT.AGS.SlotFamily
import Canon.Lemmas.TensorCat.RibbonDualClass

/-!
# Twisting a linking leg

Linking a leg of colour `Y` turns the coend into a right module structure on `Y`, so the inverse
twist element of the regular family, a product with the closed twisted Kirby colour, becomes on a
simple colour the twist, up to a Gauss sum. Simple colours of the linking legs suffice.

## Main results

* `DefectTQFT.HandlebodyModel.exists_sum_comp_linkLegs`
* `DefectTQFT.HandlebodyModel.linkLegs_twistElementInv`
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
  LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (F : CoendAlgebra C)

section Link

omit [RightRigidCategory C] in
/-- A strand linked with the first of two legs that are then closed. -/
def linkStrand (Y : C) {V : C} [HasRightDual V] : Y ⊗ ((Vᘁ : C) ⊗ V) ⟶ Y :=
  (α_ Y (Vᘁ : C) V).inv ≫ ((β_ Y (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) Y).hom) ▷ V ≫
    (α_ Y (Vᘁ : C) V).hom ≫ Y ◁ ε_ V (Vᘁ : C) ≫ (ρ_ Y).hom

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [RightRigidCategory C] in
/-- Linking is an operator of the coend on the strand. -/
theorem exists_linkOperator (Y : C) : ∃ R : Y ⊗ F.X ⟶ Y,
    ∀ (V : C) [HasRightDual V], Y ◁ F.ι V ≫ R = linkStrand Y (V := V) := by
  refine F.exists_desc_whiskerLeft Y (fun V _ => linkStrand Y (V := V)) fun V W _ _ f => ?_
  simp only [linkStrand]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right_assoc, braiding_naturality_left, ← Category.assoc (β_ Y _).hom,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc Y, rightAdjointMate_comp_evaluation,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc]

/-- Maps out of `(Y ⊗ F) ⊗ Z` are determined by the legs. -/
theorem whiskerLeftRight_hom_ext (Y Z : C) {M : C} {f g : (Y ⊗ F.X) ⊗ Z ⟶ M}
    (h : ∀ (V : C) [HasRightDual V], (Y ◁ F.ι V) ▷ Z ≫ f = (Y ◁ F.ι V) ▷ Z ≫ g) : f = g := by
  refine (tensorRightHomEquiv _ Z (Zᘁ : C) M).injective (F.whiskerLeft_hom_ext Y fun V _ => ?_)
  have e : ∀ q, (tensorRightHomEquiv _ Z (Zᘁ : C) M).symm
      (Y ◁ F.ι V ≫ tensorRightHomEquiv _ Z (Zᘁ : C) M q) = (Y ◁ F.ι V) ▷ Z ≫ q := fun q => by
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  exact (tensorRightHomEquiv _ Z (Zᘁ : C) M).symm.injective ((e f).trans ((h V).trans (e g).symm))

variable {F} {Y : C} {R : Y ⊗ F.X ⟶ Y}
  (hR : ∀ (V : C) [HasRightDual V], Y ◁ F.ι V ≫ R = linkStrand Y (V := V))

include hR in
/-- **Linking with a product is linking with the factors in turn.** -/
theorem linkOperator_mul : Y ◁ F.mul ≫ R = (α_ Y F.X F.X).inv ≫ R ▷ F.X ≫ R := by
  rw [← cancel_epi (α_ Y F.X F.X).hom, Iso.hom_inv_id_assoc]
  refine whiskerLeftRight_hom_ext F Y F.X fun V _ => ?_
  rw [← comp_whiskerRight_assoc, hR V, associator_naturality_middle_assoc,
    ← cancel_epi (α_ Y ((Vᘁ : C) ⊗ V) F.X).inv, Iso.inv_hom_id_assoc]
  refine _root_.AGS.whiskerLeft₂_hom_ext F Y ((Vᘁ : C) ⊗ V) fun X _ => ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.tensorHom_def', _root_.AGS.mul_tensorLeg,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, hR X]
  have hZ := @hR (V ⊗ X) hasRightDualTensor
  unfold _root_.AGS.tensorLeg
  erw [hZ]
  unfold linkStrand
  erw [ExactPairing.tensor_evaluation, monodromy_tensor_right]
  simp only [coendBraid, conjLeft]
  calc _ = 𝟙 _ ⊗≫ Y ◁ (β_ ((Vᘁ : C) ⊗ V) (Xᘁ : C)).hom ▷ X ⊗≫
        (β_ Y (Xᘁ : C)).hom ▷ (Vᘁ : C) ▷ V ▷ X ⊗≫
        (Xᘁ : C) ◁ ((β_ Y (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) Y).hom) ▷ V ▷ X ⊗≫
        (β_ Y (Xᘁ : C)).inv ▷ (Vᘁ : C) ▷ V ▷ X ⊗≫
        (((β_ Y (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) Y).hom) ▷ ((Vᘁ : C) ⊗ V) ≫
          (Y ⊗ (Xᘁ : C)) ◁ ε_ V (Vᘁ : C)) ▷ X ⊗≫ Y ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ ((Vᘁ : C) ⊗ V) (Xᘁ : C)).hom ▷ X ⊗≫
        (β_ Y (Xᘁ : C)).hom ▷ (Vᘁ : C) ▷ V ▷ X ⊗≫
        (Xᘁ : C) ◁ ((β_ Y (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) Y).hom) ▷ V ▷ X ⊗≫
        ((β_ Y (Xᘁ : C)).inv ▷ ((Vᘁ : C) ⊗ V) ≫ (Y ⊗ (Xᘁ : C)) ◁ ε_ V (Vᘁ : C)) ▷ X ⊗≫
        ((β_ Y (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) Y).hom) ▷ X ⊗≫ Y ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (Y ⊗ ((Vᘁ : C) ⊗ V)) (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ (linkStrand Y (V := V))) ▷ X ⊗≫ (β_ Y (Xᘁ : C)).inv ▷ X ⊗≫
        ((β_ Y (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) Y).hom) ▷ X ⊗≫ Y ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, linkStrand,
          braiding_tensor_left_hom Y ((Vᘁ : C) ⊗ V) (Xᘁ : C)]
        monoidal
    _ = 𝟙 _ ⊗≫ linkStrand Y (V := V) ▷ (Xᘁ : C) ▷ X ⊗≫
        ((β_ Y (Xᘁ : C)).hom ≫ (β_ Y (Xᘁ : C)).inv) ▷ X ⊗≫
        ((β_ Y (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) Y).hom) ▷ X ⊗≫ Y ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_left]; monoidal
    _ = _ := by rw [Iso.hom_inv_id, linkStrand]; monoidal

end Link

section Linear

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [IsAlgClosed k] [IsFusion k C] [Preadditive C] [Linear k C] in
/-- The cup of a ribbon twist is that of the pairing twisted by it. -/
theorem twistedCup_eq_coevaluation (hr : IsRibbon θ) (V : C) :
    twistedCup θ V = @ExactPairing.coevaluation C _ _ (Vᘁ : C) V (twistedPairing θ V) := by
  rw [twistedPairing, Pivotal.twistedSwap_coevaluation]
  have h := _root_.AGS.coevaluation_comp_twist_sq hr V
  have hgen : ∀ (t : V ≅ V), η_ V (Vᘁ : C) ≫ (t.hom ≫ t.hom) ▷ (Vᘁ : C) ≫
      (β_ V (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C) →
      η_ V (Vᘁ : C) ≫ t.hom ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom =
        (η_ V (Vᘁ : C) ≫ (β_ (Vᘁ : C) V).inv) ≫ (Vᘁ : C) ◁ t.inv := fun t h => by
    conv_rhs => rw [← h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
    rw [← braiding_naturality_left, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hgen (θ.app V) h

omit [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
include hθ in
/-- A closed leg linked with a simple strand is the loop of the dual colour. -/
theorem twistedCup_comp_linkStrand (a y : TensorCat.SimpleClass C) :
    (ρ_ y.out).inv ≫ y.out ◁ twistedCup θ a.out ≫ linkStrand y.out (V := a.out) =
      (sMatrix k θ y (SimpleClass.dual k a) / ribbonScalarDim k θ y.out) • 𝟙 y.out := by
  have := hθ.1.1
  obtain ⟨b, hb⟩ : ∃ b, b = SimpleClass.dual k a := ⟨_, rfl⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C)
  rw [← hb] at e
  let _ := twistedPairing θ a.out
  let _ := twistedPairing θ b.out
  have hcup := twistedCup_eq_coevaluation hθ.1.2 a.out
  obtain ⟨m₂, hm₂⟩ := _root_.AGS.exists_eq_smul_id (k := k) y
    (Pivotal.encircle (a.outᘁ : C) a.out y.out)
  have hs : (ρ_ y.out).inv ≫ y.out ◁ twistedCup θ a.out ≫ linkStrand y.out (V := a.out) =
      Pivotal.encircle (a.outᘁ : C) a.out y.out := by
    rw [hcup]
    simp only [Pivotal.encircle, Pivotal.rightPartialTrace, linkStrand, Pivotal.monodromy]
  have hunit : 𝟙 (𝟙_ C) ≠ (0 : 𝟙_ C ⟶ 𝟙_ C) := fun h =>
    have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
    id_nonzero (𝟙_ C) h
  have hd : Pivotal.rightTrace b.out (b.outᘁ : C) (𝟙 b.out) =
      ribbonScalarDim k θ b.out • 𝟙 (𝟙_ C) := by
    rw [← ribbonTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) _).symm
  have hd₂ : Pivotal.rightTrace (a.outᘁ : C) a.out (𝟙 (a.outᘁ : C)) =
      ribbonScalarDim k θ b.out • 𝟙 (𝟙_ C) := by
    rw [hb, ribbonScalarDim, hθ.1.2.ribbonDim_dual_out k]
    refine Eq.trans ?_ (endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) _).symm
    rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp, Pivotal.rightTrace,
      id_whiskerRight, Category.id_comp, ← hcup, twistedCup, Category.assoc, Category.assoc]
  have h := Pivotal.encircle_mul_rightDim_eq_of_iso (k := k) b.out (b.outᘁ : C)
    (a.outᘁ : C) a.out (fun f => _root_.AGS.exists_eq_smul_id b f) e hunit (id_nonzero y.out)
    (_root_.AGS.loopAround_simple (k := k) hθ.1.2.1 y b) hm₂ hd hd₂
  rw [hs, hm₂, mul_right_cancel₀ (ribbonScalarDim_ne_zero k θ b.out) h, hb]

variable {F} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [HasFiniteBiproducts C] in
include hθ in
/-- **The twisted element linked with a simple strand is its twist.** -/
theorem linkOperator_twistElementInv {y : TensorCat.SimpleClass C} {R : y.out ⊗ F.X ⟶ y.out}
    (hR : ∀ (V : C) [HasRightDual V], y.out ◁ F.ι V ≫ R = linkStrand y.out (V := V)) :
    y.out ◁ twistElementInv k θ (_root_.AGS.regular F) ≫ R =
      (gaussSum k θ (-1) * twistScalar k θ y.out) • R := by
  classical
  have hreg : twistElementInv k θ (_root_.AGS.regular F) =
      (λ_ F.X).inv ≫ twistKirbyElement k θ F (-1) ▷ F.X ≫ F.mul := by
    simp only [twistKirbyElement, twistElementInv, strandTrace, _root_.AGS.regular,
      sum_whiskerRight,
      MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
      Linear.smul_comp, Linear.comp_smul, comp_whiskerRight, Category.assoc,
      _root_.AGS.whiskerRight_comp_eq, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  have hd := ribbonScalarDim_ne_zero k θ y.out
  have hs : (ρ_ y.out).inv ≫ y.out ◁ twistKirbyElement k θ F (-1) ≫ R =
      (gaussSum k θ (-1) * twistScalar k θ y.out) • 𝟙 y.out := by
    simp only [twistKirbyElement, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hR, twistedCup_comp_linkStrand hθ,
      smul_smul, ← Finset.sum_smul, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    congr 1
    have h := hθ.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix y
    rw [← Equiv.sum_comp (SimpleClass.dual_involutive k (C := C)).toPerm]
    simp only [Function.Involutive.coe_toPerm, SimpleClass.dual_dual,
      hθ.1.2.twistScalar_dual_out k, hθ.1.2.ribbonScalarDim_dual_out k, ← mul_div_assoc,
      ← Finset.sum_div, div_eq_iff hd]
    calc _ = ∑ x : TensorCat.SimpleClass C,
          (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out * sMatrix k θ x y :=
        Finset.sum_congr rfl fun x _ => by rw [sMatrix_symm k θ y x]; ring
      _ = _ := by rw [h]; ring
  rw [hreg, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, linkOperator_mul hR, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc]
  have e : y.out ◁ (λ_ F.X).inv ≫ (α_ y.out (𝟙_ C) F.X).inv = (ρ_ y.out).inv ▷ F.X := by simp
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, hs, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp]

variable {w : F.X ⊗ F.X ⟶ 𝟙_ C} (hw : IsRightCoendPairing F.X (fun Z => F.ι Z) w)

include hw in
omit [IsAlgClosed k] [IsFusion k C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
/-- The pairing with a leg is linking with its strand. -/
theorem ι_comp_pairing {Y : C} {R : Y ⊗ F.X ⟶ Y}
    (hR : ∀ (V : C) [HasRightDual V], Y ◁ F.ι V ≫ R = linkStrand Y (V := V)) :
    F.ι Y ▷ F.X ≫ w = (α_ (Yᘁ : C) Y F.X).hom ≫ (Yᘁ : C) ◁ R ≫ ε_ Y (Yᘁ : C) := by
  refine F.whiskerLeft_hom_ext _ fun X iX => ?_
  have hι : @CoendAlgebra.ι C _ _ _ F X iX =
      @rightAdjointMate C _ _ X X (RightRigidCategory.rightDual X) iX (𝟙 X) ▷ X ≫
        @CoendAlgebra.ι C _ _ _ F X (RightRigidCategory.rightDual X) := by
    rw [@CoendAlgebra.dinatural C _ _ _ F X X (RightRigidCategory.rightDual X) iX (𝟙 X),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hι, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← MonoidalCategory.tensorHom_def'_assoc, hw.2 Y X, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [@hR X (RightRigidCategory.rightDual X)]
  unfold rightCoendPairingTangle linkStrand
  rw [MonoidalCategory.tensorHom_def']
  monoidal

omit [HasFiniteBiproducts C] in
include hθ hw in
/-- **The twisted regular loop of a hole twists the linking leg of that hole.** -/
theorem linkLegs_twistElementInv (X Y : ℕ → C) :
    ∀ (n j : ℕ), j < n → ∀ a : TensorCat.SimpleClass C, Y j = a.out →
    (linkLegs X Y (fun Z => F.ι Z) n ▷ GluingPattern.tensorPow F.X n) ≫
        (nestedPower F.X n ◁
          twistElementInv k θ (slotFamily F (_root_.AGS.regular F) n j)) ≫
            nestedPairing w n =
      (gaussSum k θ (-1) * twistScalar k θ a.out) •
        ((linkLegs X Y (fun Z => F.ι Z) n ▷ GluingPattern.tensorPow F.X n) ≫
          nestedPairing w n)
  | 0, j, h, _, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h, a, hY => by
    set c := gaussSum k θ (-1) * twistScalar k θ a.out
    set T := GluingPattern.tensorPow F.X n
    set l := linkLegs X Y (fun Z => F.ι Z) n with hl
    have key : ∀ {A L P : C} (i : A ⟶ F.X) (l : L ⟶ P) (τ : T ⟶ T) (σ : F.X ⟶ F.X)
        (np : P ⊗ T ⟶ 𝟙_ C), (i ⊗ₘ l) ▷ (T ⊗ F.X) ≫ (F.X ⊗ P) ◁ (τ ⊗ₘ σ) ≫
          (α_ F.X P (T ⊗ F.X)).hom ≫ F.X ◁ ((α_ P T F.X).inv ≫ np ▷ F.X ≫ (λ_ F.X).hom) ≫ w =
        (α_ A L (T ⊗ F.X)).hom ≫ A ◁ ((α_ L T F.X).inv ≫ (l ▷ T ≫ P ◁ τ ≫ np) ▷ F.X ≫
          (λ_ F.X).hom) ≫ (i ▷ F.X ≫ F.X ◁ σ ≫ w) := by
      intro A L P i l τ σ np
      calc _ = (α_ A L (T ⊗ F.X)).hom ≫ (i ⊗ₘ ((l ⊗ₘ (τ ⊗ₘ σ)) ≫ (α_ P T F.X).inv ≫
            np ▷ F.X ≫ (λ_ F.X).hom)) ≫ w := by
            rw [← tensorHom_id (i ⊗ₘ l), ← id_tensorHom (F.X ⊗ P), tensorHom_comp_tensorHom_assoc,
              Category.comp_id, Category.id_comp, associator_naturality_assoc, ← id_tensorHom F.X,
              tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = _ := by
            rw [associator_inv_naturality_assoc, MonoidalCategory.tensorHom_def (l ⊗ₘ τ) σ,
              Category.assoc, whisker_exchange_assoc, leftUnitor_naturality,
              ← comp_whiskerRight_assoc, MonoidalCategory.tensorHom_def l τ, Category.assoc,
              MonoidalCategory.tensorHom_def' i]
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
            rw [whisker_exchange_assoc]
    change (F.ι (Y n) ⊗ₘ l) ▷ (T ⊗ F.X) ≫ (F.X ⊗ nestedPower F.X n) ◁
        twistElementInv k θ (slotFamily F (_root_.AGS.regular F) (n + 1) j) ≫
          ((α_ F.X (nestedPower F.X n) (T ⊗ F.X)).hom ≫
            F.X ◁ ((α_ (nestedPower F.X n) T F.X).inv ≫ nestedPairing w n ▷ F.X ≫
              (λ_ F.X).hom) ≫ w) =
      c • ((F.ι (Y n) ⊗ₘ l) ▷ (T ⊗ F.X) ≫ ((α_ F.X (nestedPower F.X n) (T ⊗ F.X)).hom ≫
        F.X ◁ ((α_ (nestedPower F.X n) T F.X).inv ≫ nestedPairing w n ▷ F.X ≫
          (λ_ F.X).hom) ≫ w))
    have key₁ := key (F.ι (Y n)) l (𝟙 T) (𝟙 F.X) (nestedPairing w n)
    rw [id_tensorHom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp] at key₁
    rcases Nat.lt_or_ge j n with hj | hj
    · have hs : slotFamily F (_root_.AGS.regular F) (n + 1) j =
          fun V => _root_.AGS.extendRight F.X (slotFamily F (_root_.AGS.regular F) n j V) :=
        funext fun V => by simp [slotFamily, hj]; rfl
      erw [hs, twistElementInv_extendRight]
      rw [← tensorHom_id (twistElementInv k θ _), key, hl,
        linkLegs_twistElementInv X Y n j hj a hY]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        MonoidalLinear.whiskerLeft_smul, ← hl, key₁, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      rfl
    · obtain rfl : j = n := by omega
      have hs : slotFamily F (_root_.AGS.regular F) (j + 1) j =
          fun V => conjLeft T (_root_.AGS.regular F V) :=
        funext fun V => by simp [slotFamily]; rfl
      erw [hs, twistElementInv_conjLeft]
      obtain ⟨R, hR⟩ := exists_linkOperator F a.out
      have hσ : F.ι (Y j) ▷ F.X ≫ F.X ◁ twistElementInv k θ (_root_.AGS.regular F) ≫ w =
          c • (F.ι (Y j) ▷ F.X ≫ w) := by
        rw [hY, ← whisker_exchange_assoc, ι_comp_pairing hw hR, associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, linkOperator_twistElementInv hθ hR,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      rw [← id_tensorHom T (twistElementInv k θ _), key, hσ]
      simp only [Linear.comp_smul, key₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [MonoidalLinear k C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
variable (k) (F) in
include k in
/-- Simple colours of the linking legs split the opposite power. -/
theorem exists_sum_comp_linkLegs_of_extension (X : ℕ → C) : ∀ (n : ℕ)
    (Ext : (Fin n → TensorCat.SimpleClass C) → ℕ → C),
    (∀ col i (h : i < n), Ext col i = (col ⟨i, h⟩).out) →
    ∃ t : ∀ col : Fin n → TensorCat.SimpleClass C,
        nestedPower F.X n ⟶ labelObj (footColour X (Ext col)) (linkRow n),
      ∑ col, t col ≫ linkLegs X (Ext col) (fun Z => F.ι Z) n = 𝟙 (nestedPower F.X n)
  | 0, Ext, _ => ⟨fun _ => 𝟙 (𝟙_ C), by
      rw [Fintype.sum_unique]
      exact Category.id_comp _⟩
  | n + 1, Ext, hExt => by
    classical
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) => TensorCat.SimpleClass C)
    obtain ⟨f, hf⟩ := _root_.AGS.exists_biproduct_iso_coend k F
    have hu : ∀ a : TensorCat.SimpleClass C, ∃ u : ∀ col : Fin n → TensorCat.SimpleClass C,
        nestedPower F.X n ⟶ labelObj (footColour X (Ext (e (a, col)))) (linkRow n),
        ∑ col, u col ≫ linkLegs X (Ext (e (a, col))) (fun Z => F.ι Z) n =
          𝟙 (nestedPower F.X n) := fun a =>
      exists_sum_comp_linkLegs_of_extension X n (fun col => Ext (e (a, col))) fun col i h => by
        rw [hExt _ i (by omega)]
        congr 1
        exact Fin.snoc_castSucc (α := fun _ => TensorCat.SimpleClass C) a col ⟨i, h⟩
    choose u hu using hu
    have hv : ∀ p : TensorCat.SimpleClass C × (Fin n → TensorCat.SimpleClass C),
        ∃ v : F.X ⟶ ((Ext (e p) n)ᘁ : C) ⊗ Ext (e p) n,
          v ≫ F.ι (Ext (e p) n) = f.inv ≫ biproduct.π _ p.1 ≫ F.ι p.1.out := fun p => by
      have h : Ext (e p) n = p.1.out := by
        rw [hExt _ n (Nat.lt_succ_self n)]
        congr 1
        exact Fin.snoc_last (α := fun _ => TensorCat.SimpleClass C) p.1 p.2
      revert h
      generalize Ext (e p) n = Z
      rintro rfl
      exact ⟨f.inv ≫ biproduct.π _ p.1, Category.assoc _ _ _⟩
    choose v hv using hv
    refine ⟨Equiv.piCongrLeft (fun col => nestedPower F.X (n + 1) ⟶
      labelObj (footColour X (Ext col)) (linkRow (n + 1))) e fun p => v p ⊗ₘ u p.1 p.2, ?_⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ a col, (v (a, col) ⊗ₘ u a col) ≫
        linkLegs X (Ext (e (a, col))) (fun Z => F.ι Z) (n + 1) =
        (f.inv ≫ biproduct.π _ a ≫ F.ι a.out) ⊗ₘ
          (u a col ≫ linkLegs X (Ext (e (a, col))) (fun Z => F.ι Z) n) := fun a col =>
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (by rw [← hv (a, col)])
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun col _ =>
      (congrArg (fun q => q ≫ linkLegs X (Ext (e (a, col))) (fun Z => F.ι Z) (n + 1))
        (Equiv.piCongrLeft_apply_apply (fun col => nestedPower F.X (n + 1) ⟶
          labelObj (footColour X (Ext col)) (linkRow (n + 1))) e (fun p => v p ⊗ₘ u p.1 p.2)
          (a, col))).trans (hterm a col)) ?_
    have hf' : ∑ a : TensorCat.SimpleClass C, biproduct.π
        (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a ≫ F.ι a.out = f.hom := by
      refine biproduct.hom_ext' _ _ fun a => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single a
        (fun b _ hb => by rw [biproduct.ι_π_ne_assoc _ (Ne.symm hb), zero_comp])
        fun h => absurd (Finset.mem_univ a) h, biproduct.ι_π_self_assoc]
      exact (hf a).symm
    have hgen : ∀ {A P : C} (g : TensorCat.SimpleClass C → (A ⟶ A))
        (h : TensorCat.SimpleClass C → (Fin n → TensorCat.SimpleClass C) → (P ⟶ P)),
        (∀ a, ∑ col, h a col = 𝟙 P) → ∑ a, g a = 𝟙 A → ∑ a, ∑ col, (g a ⊗ₘ h a col) = 𝟙 (A ⊗ P) :=
      fun g h hh hg => by
        simp only [MonoidalCategory.tensorHom_def, ← Preadditive.comp_sum, ← whiskerLeft_sum, hh,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, ← sum_whiskerRight, hg,
          id_whiskerRight]
    exact hgen _ _ hu (by rw [← Preadditive.comp_sum, hf', f.inv_hom_id])

omit [MonoidalLinear k C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
variable (k) (F) in
include k in
/-- **Simple colours of the linking legs split the opposite power.** -/
theorem exists_sum_comp_linkLegs (n : ℕ) :
    ∃ t : ∀ col : Fin n → TensorCat.SimpleClass C, nestedPower F.X n ⟶
        labelObj (footColour (fun _ => 𝟙_ C) fun i => if h : i < n then (col ⟨i, h⟩).out else 𝟙_ C)
          (linkRow n),
      ∑ col, t col ≫ linkLegs (fun _ => 𝟙_ C)
          (fun i => if h : i < n then (col ⟨i, h⟩).out else 𝟙_ C) (fun Z => F.ι Z) n =
        𝟙 (nestedPower F.X n) :=
  exists_sum_comp_linkLegs_of_extension F k _ n _ fun _ _ h => dif_pos h

end Linear

end DefectTQFT.HandlebodyModel

end
