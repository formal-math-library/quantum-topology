/-
Resolution of two strands through the simple objects.
-/
import Canon.Lemmas.Bimod.ShiftTwist
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkPairing
import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.TensorCat.Modular

/-!
# Resolution of two strands through the simple objects

A morphism `U ⊗ V ⟶ A` with `V` bent up is one `U ⟶ A ⊗ V'`, and one `U' ⊗ V' ⟶ A` with `U'` and
the ribbon of `A` bent is one `V' ⊗ A ⟶ U`.  The pairing through the two copairings is the trace
of their composite through the crossing of `A` and `V'`, so dual bases over all simple `U`,
weighted by the dimensions, give the crossing back.

## Main definitions

* `DefectTQFT.leftBend`, `DefectTQFT.rightBend`: the bends.
* `DefectTQFT.crossBack`: the crossing.

## Main results

* `DefectTQFT.copairedValue_eq_ribbonTrace`: the pairing as a trace.
* `DefectTQFT.sum_rightBend_comp_leftBend`: the resolution of the crossing.
-/

universe w' w v u

open CategoryTheory MonoidalCategory ComonObj BraidedCategory CategoryTheory.Semisimple

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace through the inverse braiding and the inverse twist. -/
theorem ribbonTrace_eq_braiding_inv (hθ : TensorCat.IsRibbon θ) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) : TensorCat.ribbonTrace θ f =
      η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ (θ.inv.app X ≫ f) ≫ ε_ X X' := by
  have hmate : η_ X X' ≫ X ◁ θ.hom.app X' = η_ X X' ≫ θ.hom.app X ▷ X' := by
    rw [← hθ.rightMate_app X X']
    exact Pivotal.coevaluation_rightMate X X' X X' (θ.hom.app X)
  have hη : η_ X X' = η_ X X' ≫ θ.hom.app (X ⊗ X') := by
    have h := θ.hom.naturality (η_ X X')
    dsimp at h
    rw [h, hθ.1.app_tensorUnit]
    simp
  have key : η_ X X' = η_ X X' ≫ θ.hom.app X ▷ X' ≫ θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫
      (β_ X' X).hom := by
    conv_lhs => rw [hη, hθ.1 X X']
    calc _ = η_ X X' ≫ (θ.hom.app X ⊗ₘ θ.hom.app X') ≫ (β_ X X').hom ≫ (β_ X' X).hom := by
          congr 1
          exact ((BraidedCategory.braiding_naturality_assoc _ _ _).trans
            (congrArg _ (BraidedCategory.braiding_naturality _ _))).symm
      _ = η_ X X' ≫ X ◁ θ.hom.app X' ≫ θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫
            (β_ X' X).hom := by
          simp [MonoidalCategory.tensorHom_def']
      _ = _ := by rw [reassoc_of% hmate]
  have h2 : η_ X X' ≫ (β_ X' X).inv =
      η_ X X' ≫ θ.hom.app X ▷ X' ≫ θ.hom.app X ▷ X' ≫ (β_ X X').hom := by
    conv_lhs => rw [key]
    simp
  have hf : (θ.hom.app X ≫ θ.hom.app X) ≫ θ.inv.app X ≫ f = f ≫ θ.hom.app X := by
    rw [Category.assoc, Iso.hom_inv_id_app_assoc]
    exact (θ.hom.naturality f).symm
  rw [TensorCat.ribbonTrace_eq_of_exactPairing θ X X' f, reassoc_of% h2,
    ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, hf]

section Bend

variable (A : C) {U V V' : C} [ExactPairing V V']

/-- A morphism out of `U ⊗ V` with `V` bent up. -/
def leftBend (f : U ⊗ V ⟶ A) : U ⟶ A ⊗ V' :=
  (ρ_ U).inv ≫ U ◁ η_ V V' ≫ (α_ U V V').inv ≫ f ▷ V'

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Bending `V` up is bijective. -/
theorem leftBend_eq (f : U ⊗ V ⟶ A) :
    leftBend A f = tensorRightHomLinearEquiv (k := k) U V V' A f :=
  rfl

end Bend

variable {A : C} [FrobeniusObj A]

/-- The symmetric pairing is invariant under the inverse twist and the inverse braiding. -/
theorem inv_twist_braiding_inv_pairing (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    θ.inv.app A ▷ A ≫ (β_ A A).inv ≫ FrobeniusNetwork.pairing A =
      FrobeniusNetwork.pairing A := by
  have h := FrobeniusNetwork.pairing_braiding_twist A hθ hs
  erw [BraidedCategory.braiding_naturality_left_assoc] at h
  have h' : (β_ A A).inv ≫ FrobeniusNetwork.pairing A =
      θ.hom.app A ▷ A ≫ FrobeniusNetwork.pairing A := by
    rw [hθ.app_whiskerRight_comp_pairing, Iso.inv_comp_eq]
    exact h.symm
  rw [h', ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
  simp

variable (A) {U U' V V' : C} [ExactPairing U U'] [ExactPairing V V']

/-- A morphism out of `U' ⊗ V'` with `U'` and the ribbon of `A` bent. -/
def rightBend (g : U' ⊗ V' ⟶ A) : V' ⊗ A ⟶ U :=
  (λ_ _).inv ≫ η_ U U' ▷ (V' ⊗ A) ≫ (α_ U U' (V' ⊗ A)).hom ≫
    U ◁ ((α_ U' V' A).inv ≫ g ▷ A ≫ FrobeniusNetwork.pairing A) ≫ (ρ_ U).hom

omit [BraidedCategory C] [RightRigidCategory C] in
theorem whiskerLeft_rightBend_evaluation (g : U' ⊗ V' ⟶ A) :
    U' ◁ rightBend A (U := U) g ≫ ε_ U U' =
      (α_ U' V' A).inv ≫ g ▷ A ≫ FrobeniusNetwork.pairing A := by
  set r := (α_ U' V' A).inv ≫ g ▷ A ≫ FrobeniusNetwork.pairing A
  calc _ = 𝟙 _ ⊗≫ U' ◁ η_ U U' ▷ (V' ⊗ A) ⊗≫
        ((U' ⊗ U) ◁ r ≫ ε_ U U' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [rightBend, r]
        monoidal
    _ = 𝟙 _ ⊗≫ (U' ◁ η_ U U' ≫ (α_ U' U U').inv ≫ ε_ U U' ▷ U') ▷ (V' ⊗ A) ⊗≫ r := by
        rw [whisker_exchange]
        monoidal
    _ = r := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal

variable (θ) in
/-- The crossing of `V'` and `A` which the resolution gives. -/
def crossBack (V' : C) : V' ⊗ A ≅ A ⊗ V' :=
  (β_ A V').symm ≪≫ whiskerLeftIso A (θ.app V').symm

/-- **The pairing through the two copairings is a trace.** -/
theorem copairedValue_eq_ribbonTrace (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (f : U ⊗ V ⟶ A) (g : U' ⊗ V' ⟶ A) :
    copairedValue f g =
      TensorCat.ribbonTrace θ (leftBend A f ≫ (crossBack θ A V').inv ≫ rightBend A g) := by
  have hW : θ.inv.app (A ⊗ V') ≫ (crossBack θ A V').inv =
      θ.inv.app A ▷ V' ≫ (β_ V' A).inv := by
    rw [← cancel_epi (θ.hom.app (A ⊗ V')), Iso.hom_inv_id_app_assoc, hθ.1 A V',
      MonoidalCategory.tensorHom_def']
    simp only [crossBack, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, whiskerLeftIso_inv,
      Category.assoc,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, Functor.id_obj, id_whiskerRight,
      Category.id_comp]
    simp only [BraidedCategory.braiding_inv_naturality_right,
      Iso.hom_inv_id_assoc, ← BraidedCategory.braiding_naturality_right]
  have hnat := θ.inv.naturality (leftBend A (V' := V') f)
  dsimp at hnat
  rw [ribbonTrace_eq_braiding_inv hθ U U', ← Category.assoc (θ.inv.app U), ← hnat,
    Category.assoc, reassoc_of% hW]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_rightBend_evaluation]
  rw [← BraidedCategory.braiding_inv_naturality_left_assoc,
    ← BraidedCategory.braiding_inv_naturality_left_assoc]
  obtain ⟨a, ha⟩ : ∃ a : A ⟶ A, θ.inv.app A = a := ⟨_, rfl⟩
  simp only [ha]
  have hg : A ◁ g ≫ FrobeniusNetwork.pairing A = a ▷ (U' ⊗ V') ≫
      (β_ (U' ⊗ V') A).inv ≫ g ▷ A ≫ FrobeniusNetwork.pairing A := by
    conv_lhs => rw [← inv_twist_braiding_inv_pairing hθ hs, ha]
    dsimp only [Functor.id_obj]
    rw [whisker_exchange_assoc, BraidedCategory.braiding_inv_naturality_right_assoc]
  rw [copairedValue, fieldCopairing_eq]
  calc _ = η_ U U' ⊗≫ U ◁ η_ V V' ▷ U' ⊗≫
        ((U ⊗ V) ◁ (β_ U' V').inv ≫ f ▷ (U' ⊗ V')) ⊗≫ A ◁ g ≫ FrobeniusNetwork.pairing A := by
        simp only [FrobeniusNetwork.pairing, MonoidalCategory.tensorHom_def]
        monoidal
    _ = η_ U U' ≫ (leftBend A f : U ⟶ A ⊗ V') ▷ U' ⊗≫ A ◁ (β_ U' V').inv ⊗≫
          (A ◁ g ≫ FrobeniusNetwork.pairing A) := by
        rw [whisker_exchange]
        simp only [leftBend]
        monoidal
    _ = η_ U U' ≫ (leftBend A f : U ⟶ A ⊗ V') ▷ U' ⊗≫ (A ◁ (β_ U' V').inv ≫ a ▷ (U' ⊗ V')) ⊗≫
          (β_ (U' ⊗ V') A).inv ≫ g ▷ A ≫ FrobeniusNetwork.pairing A := by
        rw [hg]
        monoidal
    _ = _ := by
        rw [whisker_exchange, braiding_tensor_left_inv, braiding_tensor_right_inv]
        monoidal

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The resolution of the crossing.** -/
theorem sum_rightBend_comp_leftBend (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {I : Type w'} [Fintype I] {X X' : I → C}
    [∀ i, ExactPairing (X i) (X' i)] (D : Decomposition X (A ⊗ V')) (o : HomOrthogonal X)
    (hscal : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hone : Function.Injective fun a : k => a • 𝟙 (𝟙_ C)) {d : I → k} (hd : ∀ i, d i ≠ 0)
    (hdim : ∀ i, TensorCat.ribbonDim θ (X i) = d i • 𝟙 (𝟙_ C)) {r : I → k} (hr : ∀ i, r i ≠ 0)
    (P : ∀ i, (X i ⊗ V ⟶ A) →ₗ[k] (X' i ⊗ V' ⟶ A) →ₗ[k] k)
    (hP : ∀ i f g, copairedValue f g = (r i * P i f g) • 𝟙 (𝟙_ C))
    {T : I → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (b : ∀ i, Module.Basis (T i) k (X i ⊗ V ⟶ A)) (b' : ∀ i, T i → (X' i ⊗ V' ⟶ A))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : T i → k) a') :
    ∑ i, (d i / r i) • ∑ a, rightBend A (b' i a) ≫ leftBend A (b i a) =
      (crossBack θ A V').hom := by
  classical
  have hpq : ∀ i a a', leftBend A (b i a) ≫
      ((d i / r i) • ((crossBack θ A V').inv ≫ rightBend A (b' i a'))) =
        if a = a' then 𝟙 (X i) else 0 := by
    intro i a a'
    obtain ⟨t, ht⟩ :=
      hscal i (leftBend A (b i a) ≫ (crossBack θ A V').inv ≫ rightBend A (b' i a'))
    have htr := copairedValue_eq_ribbonTrace A hθ hs (b i a) (b' i a')
    have hlin : TensorCat.ribbonTrace θ (t • 𝟙 (X i)) =
        t • TensorCat.ribbonDim θ (X i) := by
      rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_of_exactPairing θ (X i) (X' i),
        TensorCat.ribbonTrace_eq_of_exactPairing θ (X i) (X' i)]
      simp
    rw [hP, ht, hlin, hdim, smul_smul, hb] at htr
    have h := hone htr
    rw [Linear.comp_smul, ht, smul_smul]
    by_cases hne : a = a'
    · subst hne
      rw [Pi.single_eq_same, _root_.mul_one] at h
      rw [if_pos rfl, h, div_mul_eq_mul_div, mul_comm (d i) t, div_self
        (mul_ne_zero (fun h0 => hr i (by rw [h, h0, zero_mul])) (hd i)), one_smul]
    · rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero] at h
      rw [if_neg hne, (mul_eq_zero.1 h.symm).resolve_right (hd i), mul_zero, zero_smul]
  have hid := D.sum_comp_eq_id (k := k) o (fun i a => leftBend A (b i a))
    (fun i a => (d i / r i) • ((crossBack θ A V').inv ≫ rightBend A (b' i a))) hpq (fun i x => by
      refine ⟨fun a => (b i).repr
        ((tensorRightHomLinearEquiv (k := k) (X i) V V' A).symm x) a, ?_⟩
      set L := tensorRightHomLinearEquiv (k := k) (X i) V V' A
      calc x = L (∑ a, (b i).repr (L.symm x) a • b i a) := by
            rw [(b i).sum_repr, LinearEquiv.apply_symm_apply]
        _ = ∑ a, (b i).repr (L.symm x) a • L (b i a) := by simp only [map_sum, map_smul]
        _ = _ := Finset.sum_congr rfl fun a _ => by rw [leftBend_eq (k := k)])
  refine Eq.trans ?_ ((congrArg ((crossBack θ A V').hom ≫ ·) hid).trans (Category.comp_id _))
  simp [Preadditive.comp_sum, Finset.smul_sum]

end Linear

end DefectTQFT

end
