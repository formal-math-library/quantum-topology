import Canon.Lemmas.AGS.GenusFamilies
import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Lemmas.DefectTQFT.AGS.LoopTwist

/-!
# The handle twists are implemented

On a module with the operators of the loops of the standard graph the twists about the loops of
the handles and about the loops joining neighbouring handles are implemented by twist elements,
and conjugation by the word around the cilium by the twist of the module, all with the framing
of the curve monodromies.

## Main definitions

* `DefectTQFT.handleLoopHom`: the operators of the elements of the free group.

## Main results

* `DefectTQFT.implements_twistA`, `DefectTQFT.implements_twistB`,
  `DefectTQFT.implements_twistChain`: the twists.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
  _root_.AGS

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

/-- The operators of the elements of the free group of the standard graph. -/
noncomputable def handleLoopHom : FreeGroup (Fin (2 * g)) →* OperatorGroup W :=
  loopHom (φ := fun m : Fin (2 * g) => φ m) fun m => hφ.action m m.isLt

/-- The operators of a loop. -/
theorem handleLoopHom_of (m : Fin (2 * g)) :
    handleLoopHom hφ (.of m) = familyAut (hφ.action m m.isLt) := by
  rw [handleLoopHom, loopHom, FreeGroup.lift_apply_of]

include hφ in
/-- The exchange of loops of one handle. -/
theorem exchange_sameHandle (i : Fin g) :
    OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) (φ (2 * i)) (φ (2 * i + 1)) := by
  have h := hφ.exchange (2 * i) (2 * i + 1) (by omega) (by omega)
  simpa [show (2 * (i : ℕ) + 1) / 2 = i by omega] using h

include hφ in
/-- The exchange of loops of different handles. -/
theorem exchange_otherHandle {m m' : ℕ} (h : m < m') (h' : m / 2 ≠ m' / 2) (hm : m' < 2 * g) :
    OperatorExchange (fun U V => 𝟙 (U ⊗ V)) (φ m) (φ m') := by
  simpa [h'] using hφ.exchange m m' h hm

include hφ in
/-- The loop of the joining curve is multiplicative. -/
theorem isActionFamily_chain {i i' : Fin g} (h : (i : ℕ) < i') :
    IsActionFamily (productFamily (φ (2 * i + 1)) (φ (2 * i'))) :=
  isActionFamily_productFamily (hφ.action _ (by omega)) (hφ.action _ (by omega))
    (exchange_otherHandle hφ (by omega) (by omega) (by omega))

/-- The operators of the joining curve. -/
theorem handleLoopHom_chain {i i' : Fin g} (h : (i : ℕ) < i') :
    handleLoopHom hφ (handleChain i i') = familyAut (isActionFamily_chain hφ h) := by
  rw [handleChain, _root_.map_mul, handleLoopHom_of, handleLoopHom_of]
  exact funext fun V => Iso.ext rfl

/-- The double braiding with `W` as an operator. -/
def monodromyAut (W : C) : OperatorGroup W := fun V => β_ V W ≪≫ β_ W V

/-- The word around the cilium acts by the double braiding, corrected by the twist. -/
theorem handleLoopHom_boundaryWord :
    handleLoopHom hφ (AGS.boundaryWord g) = monodromyAut W * strandTwist θ W ^ (2 * g) := by
  refine funext fun V => Iso.ext ?_
  obtain ⟨A, B, hAB, hprod⟩ := hφ.commutator V
  let e : (End (V ⊗ W))ˣ ≃* Aut (V ⊗ W) := Aut.unitsEndEquivAut (V ⊗ W)
  have hA : ∀ i, e (A i) = handleLoopHom hφ (handleA i) V := fun i => by
    rw [handleLoopHom_of]; exact Iso.ext (hAB i).1
  have hB : ∀ i, e (B i) = handleLoopHom hφ (handleB i) V := fun i => by
    rw [handleLoopHom_of]; exact Iso.ext (hAB i).2
  have h₁ : handleLoopHom hφ (AGS.boundaryWord g) V =
      e ((List.finRange g).map fun i => A i * (B i)⁻¹ * (A i)⁻¹ * B i).prod := by
    rw [AGS.boundaryWord, map_list_prod, map_list_prod, Pi.list_prod_apply, List.map_map,
      List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, Pi.mul_apply, Pi.inv_apply,
      hA, hB]
  have hpow : ∀ n : ℕ, (strandTwist θ W V ^ n).hom =
      End.asHom (End.of (θ.hom.app V) ^ n) ▷ W := fun n => by
    induction n with
    | zero => exact (id_whiskerRight V W).symm
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change θ.hom.app V ▷ W ≫ (strandTwist θ W V ^ n).hom = _
      rw [ih, ← comp_whiskerRight]
      rfl
  rw [h₁]
  change ((List.finRange g).map fun i => A i * (B i)⁻¹ * (A i)⁻¹ * B i).prod.1 =
    (strandTwist θ W V ^ (2 * g)).hom ≫ (β_ V W).hom ≫ (β_ W V).hom
  rw [hprod, hpow, pow_mul, sq]
  rfl

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] (hθ : IsModular k θ)

include hθ in
/-- A loop of another handle commutes with a twist element. -/
theorem twistAut_otherHandle {m m' : ℕ} (hm : m < 2 * g) (hm' : m' < 2 * g)
    (h : m / 2 ≠ m' / 2) :
    Commute (operatorLift W (twistAut hθ F (hφ.action m hm))) (familyAut (hφ.action m' hm')) := by
  rcases Nat.lt_or_gt_of_ne (show m ≠ m' by omega) with hlt | hlt
  · exact twistAut_unlinked_first hθ F _ _ (exchange_otherHandle hφ hlt h hm')
  · exact twistAut_unlinked_second hθ F _ _ (exchange_otherHandle hφ hlt h.symm hm)

include hθ in
/-- A loop that crosses the twisted one once, earlier at the base point, in the solved form. -/
theorem twistAut_linked_second' {χ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hψ : IsActionFamily ψ)
    (hχ : IsActionFamily χ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) χ ψ) :
    operatorLift W (twistAut hθ F hψ) * familyAut hχ =
      (strandTwist θ W)⁻¹ * (familyAut hχ * (familyAut hψ)⁻¹) *
        operatorLift W (twistAut hθ F hψ) := by
  have e := twistAut_linked_second hθ F hχ hψ h
  have hs := twistAut_self hθ F hψ
  have hc := commute_operatorLift_strandTwist θ (twistAut hθ F hψ)
  generalize operatorLift W (twistAut hθ F hψ) = K at e hs hc ⊢
  rw [← mul_assoc K, hc.eq, ← mul_assoc, mul_assoc (strandTwist θ W) K, mul_assoc] at e
  rw [mul_assoc (strandTwist θ W)⁻¹, mul_assoc (familyAut hχ), ← hs.inv_right.eq,
    ← mul_assoc (familyAut hχ), ← e]
  simp [mul_assoc]

include hθ in
/-- **The twist about a first loop.** -/
theorem implements_twistA (hg : 1 ≤ g) (i : Fin g) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) (twistA i)
      (twistAut hθ F (hφ.action (2 * i) (by omega))) := by
  refine Implements.of_generators framingExponent_of
    (framingExponent_map_mul hg _ (twistA_boundaryWord i))
    (commute_strandTwist_loopHom θ _) fun m => ?_
  rw [mul_inv_eq_iff_eq_mul]
  rcases exists_indexA_or_indexB m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(twistA_apply i j).1, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
    by_cases hj : j = i
    · subst hj; exact (twistAut_self hθ F _).eq
    · exact (twistAut_otherHandle hφ hθ (show 2 * (i : ℕ) < 2 * g by omega)
        (indexA j).isLt (by simp [Fin.val_ne_iff.2 (Ne.symm hj)])).eq
  · rw [(twistA_apply i j).2]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, (framingExponent_twist_images j).1, neg_neg, zpow_one, _root_.map_mul,
        handleLoopHom_of, handleLoopHom_of]
      exact twistAut_linked_first hθ F _ _ (exchange_sameHandle hφ j)
    · rw [if_neg hj, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
      refine (twistAut_otherHandle hφ hθ (show 2 * (i : ℕ) < 2 * g by omega)
        (indexB j).isLt ?_).eq
      have := Fin.val_ne_iff.2 hj
      simp only
      omega

include hθ in
/-- **The twist about a second loop.** -/
theorem implements_twistB (hg : 1 ≤ g) (i : Fin g) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) (twistB i)
      (twistAut hθ F (hφ.action (2 * i + 1) (by omega))) := by
  refine Implements.of_generators framingExponent_of
    (framingExponent_map_mul hg _ (twistB_boundaryWord i))
    (commute_strandTwist_loopHom θ _) fun m => ?_
  rw [mul_inv_eq_iff_eq_mul]
  rcases exists_indexA_or_indexB m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(twistB_apply i j).1]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, (framingExponent_twist_images j).2, zpow_neg_one, _root_.map_mul,
        _root_.map_inv, handleLoopHom_of, handleLoopHom_of]
      exact twistAut_linked_second' hθ _ _ (exchange_sameHandle hφ j)
    · rw [if_neg hj, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
      refine (twistAut_otherHandle hφ hθ (show 2 * (i : ℕ) + 1 < 2 * g by omega)
        (indexA j).isLt ?_).eq
      have := Fin.val_ne_iff.2 hj
      simp only
      omega
  · rw [(twistB_apply i j).2, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
    by_cases hj : j = i
    · subst hj; exact (twistAut_self hθ F _).eq
    · refine (twistAut_otherHandle hφ hθ (show 2 * (i : ℕ) + 1 < 2 * g by omega)
        (indexB j).isLt ?_).eq
      have := Fin.val_ne_iff.2 hj
      simp only
      omega

include hθ in
/-- A loop outside two neighbouring handles commutes with the twist of their joining loop. -/
theorem twistAut_chain_other {i i' : Fin g} (h : (i' : ℕ) = i + 1) {m : ℕ} (hm : m < 2 * g)
    (h₁ : m / 2 ≠ i) (h₂ : m / 2 ≠ i') :
    Commute
      (operatorLift W (twistAut hθ F (isActionFamily_chain hφ (i := i) (i' := i') (by omega))))
      (familyAut (hφ.action m hm)) := by
  rcases Nat.lt_or_ge m (2 * i) with hlt | hge
  · exact twistAut_unlinked_second hθ F _ _ (operatorExchange_productFamily_left
      (exchange_otherHandle hφ (by omega) (by omega) (by omega))
      (exchange_otherHandle hφ (by omega) (by omega) (by omega)))
  · exact twistAut_unlinked_first hθ F _ _ (operatorExchange_productFamily_right
      (exchange_otherHandle hφ (by omega) (by omega) hm)
      (exchange_otherHandle hφ (by omega) (by omega) hm))

include hθ in
/-- **The twist about the loop that joins neighbouring handles.** -/
theorem implements_twistChain {n : ℕ}
    {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) (n + 1) φ) (k : Fin n)
    (hk : k.castSucc ≠ k.succ) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep (n + 1))) (operatorLift W)
      (twistChain hk)
      (twistAut hθ F (isActionFamily_chain hφ (i := k.castSucc) (i' := k.succ) (by simp))) := by
  refine Implements.of_generators framingExponent_of
    (framingExponent_map_mul (by omega) _ (twistChain_boundaryWord k hk))
    (commute_strandTwist_loopHom θ _) fun m => ?_
  rw [mul_inv_eq_iff_eq_mul]
  have hval : (k.succ : ℕ) = (k.castSucc : Fin (n + 1)) + 1 := by simp
  obtain ⟨N₁, N₂, N₃, N₄⟩ := framingExponent_twistChain_images hval
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := twistChain_apply hk
  have hexch := exchange_otherHandle hφ (m := 2 * (k.castSucc : Fin (n + 1)) + 1)
    (m' := 2 * (k.succ : Fin (n + 1))) (by omega) (by omega) (by omega)
  rcases exists_indexA_or_indexB m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · by_cases hj : j = k.castSucc
    · subst hj
      rw [e₁, N₁, zpow_neg_one, _root_.map_mul, _root_.map_inv, handleLoopHom_chain hφ (by simp),
        handleLoopHom_of]
      exact twistAut_linked_second' hθ _ _ (operatorExchange_productFamily_left
        (exchange_sameHandle hφ _) (exchange_otherHandle hφ
        (by simp; try omega) (by simp; try omega) (by omega)))
    by_cases hj' : j = k.succ
    · subst hj'
      rw [e₃, N₃, neg_zero, zpow_zero, one_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv,
        handleLoopHom_chain hφ (by simp), handleLoopHom_of]
      exact twistAut_product_second hθ F (hφ.action _ (by omega)) (hφ.action _ (by omega)) hexch
    rw [(e₅ j hj hj').1, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
    refine (twistAut_chain_other hφ hθ hval (indexA j).isLt ?_ ?_).eq
    · have := Fin.val_ne_iff.2 hj; simp only; omega
    · have := Fin.val_ne_iff.2 hj'; simp only; omega
  · by_cases hj : j = k.castSucc
    · subst hj
      rw [e₂, N₂, neg_zero, zpow_zero, one_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv,
        handleLoopHom_chain hφ (by simp), handleLoopHom_of]
      exact twistAut_product_first hθ F (hφ.action _ (by omega)) (hφ.action _ (by omega)) hexch
    by_cases hj' : j = k.succ
    · subst hj'
      rw [e₄, N₄, neg_neg, zpow_one, _root_.map_mul, handleLoopHom_chain hφ (by simp),
        handleLoopHom_of]
      exact twistAut_linked_first hθ F _ _ (operatorExchange_productFamily_right
        (exchange_otherHandle hφ
        (by simp; try omega) (by simp; try omega) (by omega)) (exchange_sameHandle hφ _))
    rw [(e₅ j hj hj').2, framingExponent_of, neg_zero, zpow_zero, one_mul, handleLoopHom_of]
    refine (twistAut_chain_other hφ hθ hval (indexB j).isLt ?_ ?_).eq
    · have := Fin.val_ne_iff.2 hj; simp only; omega
    · have := Fin.val_ne_iff.2 hj'; simp only; omega

end DefectTQFT
