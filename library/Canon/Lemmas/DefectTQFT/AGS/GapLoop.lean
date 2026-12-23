import Canon.Lemmas.DefectTQFT.AGS.HandleImplementation
import Canon.Lemmas.DefectTQFT.AGS.SlotFamily

/-!
# The loop over a gap

The implementer of the turn of a handle carries the first loop of the handle to the product of the
double braiding with the coend and the inverse second loop: on the component `Xᘁ ⊗ X` this is the
loop round the foot `Xᘁ`. So it carries the loop joining two neighbouring handles to the loop
round the two feet at the gap between them.

## Main definitions

* `DefectTQFT.footFamily`: the loop round the first foot.
* `DefectTQFT.gapImplementer`: the implementer of the turn of a handle.

## Main results

* `DefectTQFT.whiskerLeft_ι_comp_footFamily`
* `DefectTQFT.conjFamily_gapImplementer_chain`: the loop over the gap.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
  _root_.AGS

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (F : CoendAlgebra C)

omit [RightRigidCategory C] in
/-- A composite of families goes to the composite on each factor. -/
theorem slotFamily_comp (a b : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X) :
    ∀ (n i : ℕ) (V : C), slotFamily F (fun V => a V ≫ b V) n i V =
      slotFamily F a n i V ≫ slotFamily F b n i V
  | 0, _, _ => (Category.comp_id _).symm
  | n + 1, i, V => by
    by_cases h : i < n
    · have e : ∀ x y : V ⊗ GluingPattern.tensorPow F.X n ⟶ V ⊗ GluingPattern.tensorPow F.X n,
          extendRight F.X (x ≫ y) = extendRight F.X x ≫ extendRight F.X y := fun x y => by
        simp [extendRight]
      simp only [slotFamily, slotFamily_comp a b n i V]
      exact (if_pos h).trans
        ((e _ _).trans (congrArg₂ (· ≫ ·) (if_pos h).symm (if_pos h).symm))
    · simp [slotFamily, h, conjLeft_comp]
      rfl

omit [RightRigidCategory C] in
/-- A map of the strand alone goes to itself on each factor. -/
theorem slotFamily_whiskerRight (t : ∀ V : C, V ⟶ V) :
    ∀ (n i : ℕ) (V : C), i < n →
      slotFamily F (fun V => t V ▷ F.X) n i V = t V ▷ GluingPattern.tensorPow F.X n
  | 0, i, _, h => absurd h (Nat.not_lt_zero i)
  | n + 1, i, V, _ => by
    by_cases h : i < n
    · simp [slotFamily, h, slotFamily_whiskerRight t n i V h, extendRight, GluingPattern.tensorPow]
    · simp [slotFamily, h, conjLeft_whiskerRight, GluingPattern.tensorPow]

/-- The loop round the first foot of a factor: the inverse second loop and the double braiding
with the coend. -/
def footFamily {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X} (hΨa : IsActionFamily Ψ) (V : C) :
    V ⊗ F.X ⟶ V ⊗ F.X :=
  (familyAut hΨa V).inv ≫ (β_ V F.X).hom ≫ (β_ F.X V).hom

variable {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X} (hΨa : IsActionFamily Ψ)
  (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
    conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X)

include hΨ in
/-- On a component it is the loop round the first leg. -/
theorem whiskerLeft_ι_comp_footFamily (V X : C) [HasRightDual X] :
    V ◁ F.ι X ≫ footFamily F hΨa V =
      extendRight X ((β_ V (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) V).hom) ≫ V ◁ F.ι X := by
  have hi : V ◁ F.ι X ≫ (familyAut hΨa V).inv =
      conjLeft (Xᘁ : C) ((β_ X V).inv ≫ (β_ V X).inv) ≫ V ◁ F.ι X := by
    have := hΨa.isIso V
    rw [show (familyAut hΨa V).inv = inv (Ψ V) from
        IsIso.eq_inv_of_hom_inv_id (familyAut hΨa V).hom_inv_id,
      IsIso.comp_inv_eq, Category.assoc, hΨ, ← conjLeft_comp_assoc]
    simp
  rw [footFamily, reassoc_of% hi, braiding_naturality_right_assoc, braiding_naturality_left,
    reassoc_of% (monodromy_tensor_right (V := V) (Xᘁ : C) (Q := X)), ← conjLeft_comp_assoc]
  simp [extendRight]

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include hΨ in
/-- The relation of the two loops of a factor with the loop round the first foot. -/
theorem regular_comp_footFamily (htw : ∀ V : C, η_ V (Vᘁ : C) ≫
      (θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
        (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) (V : C) :
    Ψ V ≫ regular F V ≫ (θ.hom.app V ≫ θ.hom.app V) ▷ F.X ≫ footFamily F hΨa V =
      regular F V := by
  have := hΨa.isIso V
  have h := regular_commutator_loop F hΨ V (θ.hom.app V ≫ θ.hom.app V) (htw V)
  rw [← cancel_epi (inv (Ψ V)), IsIso.inv_hom_id_assoc, ← h]
  refine congrArg (regular F V ≫ ·) ?_
  have e : (familyAut hΨa V).inv = inv (Ψ V) :=
    IsIso.eq_inv_of_hom_inv_id (familyAut hΨa V).hom_inv_id
  rw [footFamily, e]
  have hn : ∀ t : V ⟶ V, t ▷ F.X ≫ inv (Ψ V) = inv (Ψ V) ≫ t ▷ F.X := fun t => by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (hΨa.natural _).symm
  exact (reassoc_of% (hn (θ.hom.app V ≫ θ.hom.app V))) _

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] (hθ : IsModular k θ) {n : ℕ}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) n (loopSlotFamily F Ψ n))

/-- The implementer of the turn of the handle `i`. -/
def gapImplementer (i : Fin n) : Aut (GluingPattern.tensorPow F.X n) :=
  twistAut hθ F (hφ.action (2 * i) (by omega)) *
    twistAut hθ F (hφ.action (2 * i + 1) (by omega)) *
      twistAut hθ F (hφ.action (2 * i) (by omega))

include hΨ in
/-- The implementer carries the first loop of the handle to the loop round its first foot. -/
theorem conjFamily_gapImplementer_first (htw : ∀ V : C, η_ V (Vᘁ : C) ≫
      (θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
        (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) (i : Fin n) (V : C) :
    conjFamily (gapImplementer F hθ hφ i) (loopSlotFamily F Ψ n (2 * i)) V =
      slotFamily F (footFamily F hΨa) n i V := by
  set hA := hφ.action (2 * i) (by omega)
  set hB := hφ.action (2 * i + 1) (by omega)
  have hs := twistAut_self hθ F hA
  have hl := twistAut_linked_first hθ F hA hB (exchange_sameHandle hφ i)
  have hl' := twistAut_linked_second' (F := F) hθ hB hA (exchange_sameHandle hφ i)
  have hTA := commute_strandTwist_familyAut θ hA
  have hTB := commute_strandTwist_familyAut θ hB
  set T := strandTwist θ (GluingPattern.tensorPow F.X n)
  set A := familyAut hA
  set B := familyAut hB
  set la := operatorLift _ (twistAut hθ F hA) with hla
  set lb := operatorLift _ (twistAut hθ F hB) with hlb
  have h₁ : la * A * la⁻¹ = A := by rw [hs.eq, mul_inv_cancel_right]
  have h₂ : la * B * la⁻¹ = T * (A * B) := by rw [hl, mul_inv_cancel_right]
  have h₃ : lb * A * lb⁻¹ = T⁻¹ * (A * B⁻¹) := by rw [hl', mul_inv_cancel_right]
  have hTla : la * T * la⁻¹ = T := by
    rw [(commute_operatorLift_strandTwist θ _).eq, mul_inv_cancel_right]
  have key : operatorLift _ (gapImplementer F hθ hφ i) * A *
      (operatorLift _ (gapImplementer F hθ hφ i))⁻¹ = A * B⁻¹ * A⁻¹ * T⁻¹ * T⁻¹ := by
    rw [gapImplementer, _root_.map_mul, _root_.map_mul]
    show (la * lb * la) * A * (la * lb * la)⁻¹ = _
    calc (la * lb * la) * A * (la * lb * la)⁻¹ = la * (lb * (la * A * la⁻¹) * lb⁻¹) * la⁻¹ := by
          group
      _ = la * (T⁻¹ * (A * B⁻¹)) * la⁻¹ := by rw [h₁, h₃]
      _ = (la * T * la⁻¹)⁻¹ * ((la * A * la⁻¹) * (la * B * la⁻¹)⁻¹) := by group
      _ = T⁻¹ * (A * (T * (A * B))⁻¹) := by rw [hTla, h₁, h₂]
      _ = (T⁻¹ * (A * B⁻¹ * A⁻¹)) * T⁻¹ := by group
      _ = _ := by rw [((hTA.mul_right hTB.inv_right).mul_right hTA.inv_right).inv_left.eq]
  have hV := congrArg Iso.hom (congrFun key V)
  refine Eq.trans hV ?_
  have hR : slotFamily F (fun V => Ψ V ≫ regular F V ≫
      (θ.hom.app V ≫ θ.hom.app V) ▷ F.X ≫ footFamily F hΨa V) n i V =
      slotFamily F (regular F) n i V :=
    congrArg (fun φ => slotFamily F φ n i V) (funext (regular_comp_footFamily F hΨa hΨ htw))
  rw [slotFamily_comp, slotFamily_comp, slotFamily_comp, slotFamily_whiskerRight F _ n i V i.isLt]
    at hR
  have eA : (A V).hom = slotFamily F (regular F) n i V := by
    rw [familyAut_hom]
    simp [loopSlotFamily]
  have eB : (B V).hom = slotFamily F Ψ n i V := by
    rw [familyAut_hom]
    simp [loopSlotFamily, show (2 * (i : ℕ) + 1) / 2 = i by omega]
  rw [← eA, ← eB] at hR
  have hT : (θ.hom.app V ≫ θ.hom.app V) ▷ GluingPattern.tensorPow F.X n =
      (T V).hom ≫ (T V).hom := comp_whiskerRight _ _ _
  rw [hT] at hR
  have hgen : ∀ {W : C} (a b τ : W ≅ W) (p : W ⟶ W),
      b.hom ≫ a.hom ≫ (τ.hom ≫ τ.hom) ≫ p = a.hom →
        τ.inv ≫ τ.inv ≫ a.inv ≫ b.inv ≫ a.hom = p := fun a b τ p h => by
    rw [← h]
    simp
  exact hgen (A V) (B V) (T V) _ hR

include hΨ in
/-- **The loop over a gap.**  The implementer of the turn of the second handle carries the loop
joining two neighbouring handles to the loop round their feet at the gap. -/
theorem conjFamily_gapImplementer_chain (htw : ∀ V : C, η_ V (Vᘁ : C) ≫
      (θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
        (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) {i i' : Fin n} (h : (i : ℕ) < i') :
    conjFamily (gapImplementer F hθ hφ i')
        (productFamily (loopSlotFamily F Ψ n (2 * i + 1)) (loopSlotFamily F Ψ n (2 * i'))) =
      productFamily (slotFamily F Ψ n i) (slotFamily F (footFamily F hΨa) n i') := by
  funext V
  set K := gapImplementer F hθ hφ i' with hK
  have hB : conjFamily K (loopSlotFamily F Ψ n (2 * i + 1)) V = slotFamily F Ψ n i V := by
    have hc : Commute (operatorLift _ K) (familyAut (hφ.action (2 * i + 1) (by omega))) := by
      rw [hK, gapImplementer, _root_.map_mul, _root_.map_mul]
      refine ((twistAut_otherHandle hφ hθ ?_ ?_ ?_).mul_left
        (twistAut_otherHandle hφ hθ ?_ ?_ ?_)).mul_left (twistAut_otherHandle hφ hθ ?_ ?_ ?_)
      all_goals omega
    refine (congrArg Iso.hom (congrFun (show operatorLift _ K * _ * (operatorLift _ K)⁻¹ =
      familyAut (hφ.action (2 * i + 1) (by omega)) by rw [hc.eq, mul_inv_cancel_right]) V)).trans ?_
    rw [familyAut_hom]
    simp [loopSlotFamily, show (2 * (i : ℕ) + 1) / 2 = i by omega]
  rw [productFamily, ← hB, ← conjFamily_gapImplementer_first F hΨa hΨ hθ hφ htw i', ← hK]
  have hgen : ∀ {W : C} (K : W ≅ W) (x y : V ⊗ W ⟶ V ⊗ W),
      (V ◁ K.inv ≫ x ≫ V ◁ K.hom) ≫ (V ◁ K.inv ≫ y ≫ V ◁ K.hom) =
        V ◁ K.inv ≫ (x ≫ y) ≫ V ◁ K.hom := fun K x y => by simp
  exact (hgen K _ _).symm

end DefectTQFT

end
