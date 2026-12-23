import Canon.Lemmas.DefectTQFT.AGS.LoopReversal
import Canon.Lemmas.DefectTQFT.AGS.LoopOperators
import Canon.Lemmas.DefectTQFT.AGS.TwistInverse
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The twist element does not see the orientation of the loop

The classes of the duals permute the simple classes and keep dimensions and twists, so the twist
elements of a loop and of its inverse operators agree.

## Main results

* `DefectTQFT.twistElementInv_reversed`: the inverse twist element of the reversed loop.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

universe w v u

namespace DefectTQFT

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {W : C}

/-- The closed strands of isomorphic objects agree on a natural family. -/
theorem strandTrace_eq_of_iso {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : ∀ {V V' : C} (f : V ⟶ V'), f ▷ W ≫ φ V' = φ V ≫ f ▷ W) {X Y : C} (e : X ≅ Y) :
    strandTrace θ Y (φ Y) = strandTrace θ X (φ X) := by
  let p : ExactPairing Y (Xᘁ : C) := exactPairingCongrLeft e.symm
  have hη : @ExactPairing.coevaluation C _ _ Y (Xᘁ : C) p =
      η_ X (Xᘁ : C) ≫ e.hom ▷ (Xᘁ : C) := rfl
  have hε : @ExactPairing.evaluation C _ _ Y (Xᘁ : C) p =
      (Xᘁ : C) ◁ e.inv ≫ ε_ X (Xᘁ : C) := rfl
  obtain ⟨t, ht⟩ : ∃ t : X ⟶ X, t = θ.hom.app X := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : Y ⟶ Y, t' = θ.hom.app Y := ⟨_, rfl⟩
  have hn : e.hom ≫ t' = t ≫ e.hom := by subst ht ht'; exact θ.hom.naturality e.hom
  rw [@strandTrace_eq_of_pairing C _ _ _ _ θ W Y (Xᘁ : C) p, hη, hε]
  suffices key : (λ_ W).inv ≫ ((η_ X (Xᘁ : C) ≫ e.hom ▷ (Xᘁ : C)) ≫ t' ▷ (Xᘁ : C) ≫
      (β_ Y (Xᘁ : C)).hom) ▷ W ≫ (α_ (Xᘁ : C) Y W).hom ≫ (Xᘁ : C) ◁ φ Y ≫
        (α_ (Xᘁ : C) Y W).inv ≫ ((Xᘁ : C) ◁ e.inv ≫ ε_ X (Xᘁ : C)) ▷ W ≫ (λ_ W).hom =
      (λ_ W).inv ≫ (η_ X (Xᘁ : C) ≫ t ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ▷ W ≫
        (α_ (Xᘁ : C) X W).hom ≫ dualEval X (φ X) by
    subst ht ht'
    exact key
  rw [dualEval_eq]
  simp only [Category.assoc, ← comp_whiskerRight_assoc e.hom, hn]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (e.hom ▷ (Xᘁ : C)), braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hφ e.hom, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc ((Xᘁ : C) ◁ e.hom),
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id]
  simp

end

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The closed strand of the dual class is the closed strand of the inverse operators. -/
theorem strandTrace_dual_out (hθ : IsRibbon θ) (hφ : IsActionFamily φ)
    (a : TensorCat.SimpleClass C) :
    strandTrace θ (SimpleClass.dual k a).out (φ (SimpleClass.dual k a).out) =
      strandTrace θ a.out (familyAut hφ a.out).inv := by
  have := hφ.isIso a.out
  obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
  rw [strandTrace_eq_of_iso hφ.natural
    (rightDualIso (RightRigidCategory.rightDual a.out).exact q),
    strandTrace_rightDual hθ hφ]
  congr 1

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A combination of closed strands with coefficients invariant under duality is unchanged when
the loop is reversed. -/
theorem sum_strandTrace_reversed (hθ : IsRibbon θ) (hφ : IsActionFamily φ)
    (f : TensorCat.SimpleClass C → k) (hf : ∀ a, f (SimpleClass.dual k a) = f a) :
    ∑ a : TensorCat.SimpleClass C, f a • strandTrace θ a.out (familyAut hφ a.out).inv =
      ∑ a : TensorCat.SimpleClass C, f a • strandTrace θ a.out (φ a.out) :=
  Fintype.sum_equiv (Function.Involutive.toPerm _ (SimpleClass.dual_involutive k)) _ _ fun a => by
    rw [Function.Involutive.coe_toPerm, hf, strandTrace_dual_out hθ hφ]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The inverse twist element of the reversed loop.** -/
theorem twistElementInv_reversed (hθ : IsRibbon θ) (hφ : IsActionFamily φ) :
    twistElementInv k θ (fun V => (familyAut hφ V).inv) = twistElementInv k θ φ :=
  sum_strandTrace_reversed hθ hφ _ fun a => by
    rw [hθ.ribbonScalarDim_dual_out k a, hθ.twistScalar_dual_out k a]

end DefectTQFT
