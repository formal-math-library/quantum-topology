/-
The inversely twisted Kirby colour round an object.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Algebra
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Modular.HandleLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance

/-!
# The inversely twisted Kirby colour round an object

When simple objects have scalar endomorphisms, the loop in the colour `∑ θ(U)⁻¹ dim U • U` round
an object of a modular category is the Gauss sum of the inverse twists times the twist.  The trace
of the inverse twist of a product of two simple objects gives this without an algebraically closed
field.

## Main results

* `SkeinStructure.GraphBasis.hopfLinkScalar_rightDual_eq`: the loop round a strand backwards.
* `SkeinStructure.GraphBasis.sum_inv_twist_qdim_smul_monodromyTrace`: the loop in the colour.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

section Fusion

variable [IsFusionCategory k C]

/-- The trace of a loop round a strand backwards is the Hopf link with the dual. -/
theorem hopfLinkScalar_rightDual_eq (s : SimpleClass C) (a : C) :
    endScalar k (catTrace ((β_ a s.rep).inv ≫ (β_ s.rep a).inv)) =
      hopfLinkScalar k (s.repᘁ : C) a := by
  have : HasScalarEnd_o k (s.repᘁ : C) := hasScalarEnd_rightDual k s.rep
  have hε : ε_ s.rep (s.repᘁ : C) ≠ 0 := fun h0 => id_nonzero s.rep <| by
    have h := ExactPairing.evaluation_coevaluation s.rep (s.repᘁ : C)
    rw [h0] at h
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h
    rw [← cancel_epi (λ_ s.rep).hom, ← cancel_mono (ρ_ s.rep).inv]
    simpa using h.symm
  set c := endScalar k (rightPartialTrace a ((β_ a s.rep).inv ≫ (β_ s.rep a).inv))
  have hc : rightPartialTrace a ((β_ a s.rep).inv ≫ (β_ s.rep a).inv) = c • 𝟙 s.rep :=
    (endScalar_smul_id _).symm
  have h := rightPartialTrace_inv_monodromy_comp a (ε_ s.rep (s.repᘁ : C))
  rw [hc, rightPartialTrace_monodromy k, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, whiskerLeft_id, id_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp] at h
  rw [catTrace_tensor_eq, hc, catTrace_eq_smul_qdim, hopfLinkScalar_eq_loopScalar_mul,
    smul_left_injective k hε h, qdim_rightDual]

omit [Abelian C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [RibbonCategory C]
  [Linear k C] [BraidedCategory C] in
/-- The inverse of a natural automorphism commutes with all morphisms. -/
theorem twistInv_naturality [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ (RibbonCategory.twist Y).inv = (RibbonCategory.twist X).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (RibbonCategory.twist_naturality f).symm

section Sum

variable [Finite (SimpleClass C)]

/-- The inversely twisted dimensions against a column of the S-matrix. -/
theorem sum_inv_twist_mul_qdim_mul_sMatrix (Y : SimpleClass C) :
    ∑ X : SimpleClass C, (twistScalar k X.rep)⁻¹ * qdim k X.rep * sMatrix k C Y X =
      gaussSumInv k C * (twistScalar k Y.rep * qdim k Y.rep) := by
  classical
  obtain ⟨t, ht⟩ := exists_dualPermutation k C
  have hinv : ∀ X : SimpleClass C,
      (RibbonCategory.twist X.rep).inv = (twistScalar k X.rep)⁻¹ • 𝟙 X.rep := fun X => by
    rw [← cancel_mono (RibbonCategory.twist X.rep).hom, Iso.inv_hom_id,
      twist_eq_smul (k := k) X.rep, Linear.smul_comp, Category.id_comp, smul_smul,
      inv_mul_cancel₀ (twistScalar_ne_zero _), one_smul]
  have htr : ∀ X : SimpleClass C,
      (twistScalar k X.rep)⁻¹ * (twistScalar k Y.rep)⁻¹ * hopfLinkScalar k (X.repᘁ : C) Y.rep =
        ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) *
          ((twistScalar k i.rep)⁻¹ * qdim k i.rep) := fun X => by
    obtain ⟨π, q, htot, hdual⟩ := (isSplittingFamily_simpleRep k).exists_total
      (X.rep ⊗ Y.rep)
      Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
    have htensor : (RibbonCategory.twist (X.rep ⊗ Y.rep)).inv =
        ((twistScalar k X.rep)⁻¹ * (twistScalar k Y.rep)⁻¹) •
          ((β_ Y.rep X.rep).inv ≫ (β_ X.rep Y.rep).inv) := by
      rw [← cancel_mono (RibbonCategory.twist (X.rep ⊗ Y.rep)).hom, Iso.inv_hom_id,
        RibbonCategory.twist_tensor, twist_eq_smul (k := k) X.rep, twist_eq_smul (k := k) Y.rep]
      simp [tensorHom_def, smul_smul]
      field_simp [twistScalar_ne_zero]
      simp
    calc (twistScalar k X.rep)⁻¹ * (twistScalar k Y.rep)⁻¹ * hopfLinkScalar k (X.repᘁ : C) Y.rep
        = endScalar k (catTrace (RibbonCategory.twist (X.rep ⊗ Y.rep)).inv) := by
          rw [htensor, catTrace_smul, endScalar_smul, hopfLinkScalar_rightDual_eq]
      _ = ∑ p : Σ i : (Finset.univ : Finset (SimpleClass C)),
            Fin (Module.finrank k (i.1.rep ⟶ X.rep ⊗ Y.rep)),
            endScalar k (catTrace (RibbonCategory.twist p.1.1.rep).inv) := by
          conv_lhs => rw [← Category.id_comp (RibbonCategory.twist (X.rep ⊗ Y.rep)).inv, ← htot]
          rw [Preadditive.sum_comp, catTrace_sum, endScalar_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Category.assoc, catTrace_comp_comm, Category.assoc, ← twistInv_naturality,
            ← Category.assoc, show q p ≫ π p = 𝟙 _ by
              obtain ⟨i, b⟩ := p; simpa using hdual i b b, Category.id_comp]
      _ = _ := by
          rw [Fintype.sum_sigma]
          simp only [hinv, catTrace_eq_smul_qdim, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          exact Finset.sum_coe_sort Finset.univ fun i : SimpleClass C =>
            (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) *
              ((twistScalar k i.rep)⁻¹ * qdim k i.rep)
  have hmain : (∑ X : SimpleClass C,
      (twistScalar k X.rep)⁻¹ * qdim k X.rep * hopfLinkScalar k (X.repᘁ : C) Y.rep) *
        (twistScalar k Y.rep)⁻¹ = qdim k Y.rep * gaussSumInv k C :=
    calc _ = ∑ X : SimpleClass C, qdim k X.rep *
          ((twistScalar k X.rep)⁻¹ * (twistScalar k Y.rep)⁻¹ *
            hopfLinkScalar k (X.repᘁ : C) Y.rep) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun X _ => by ring
      _ = ∑ i : SimpleClass C, (twistScalar k i.rep)⁻¹ * qdim k i.rep *
            ∑ X : SimpleClass C, qdim k X.rep *
              (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) := by
          simp only [htr, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => by ring
      _ = _ := by
          simp only [sum_qdim_mul_finrank]
          rw [gaussSumInv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hperm : ∀ X : SimpleClass C,
      (twistScalar k X.rep)⁻¹ * qdim k X.rep * hopfLinkScalar k (X.repᘁ : C) Y.rep =
        (twistScalar k (t X).rep)⁻¹ * qdim k (t X).rep * sMatrix k C Y (t X) := fun X => by
    have := hasScalarEnd_rightDual k X.rep (C := C)
    obtain ⟨e⟩ := ht X
    rw [twistScalar_congr (k := k) e, twistScalar_rightDual, qdim_congr e, qdim_rightDual,
      sMatrix_comm Y, sMatrix, Matrix.of_apply, hopfLinkScalar_congr e (Iso.refl Y.rep)]
  rw [← Equiv.sum_comp t, ← Finset.sum_congr rfl fun X _ => hperm X]
  have hθ := twistScalar_ne_zero (k := k) Y.rep
  field_simp at hmain ⊢
  linear_combination hmain

end Sum

end Fusion

/-- **The loop in the inversely twisted Kirby colour** is the Gauss sum of the inverse twists times
the twist. -/
theorem sum_inv_twist_qdim_smul_monodromyTrace [IsModularCategory k C]
    [Fintype (SimpleClass C)] (S : C) :
    ∑ s : SimpleClass C, ((twistScalar k s.rep)⁻¹ * qdim k s.rep) •
        rightPartialTrace s.rep ((β_ S s.rep).hom ≫ (β_ s.rep S).hom) =
      gaussSumInv k C • (RibbonCategory.twist S).hom := by
  refine RibbonValue.sum_smul_monodromyTrace_eq _
    (fun U => gaussSumInv k C • (RibbonCategory.twist U).hom)
    (fun f => ?_) (fun t => gaussSumInv k C * twistScalar k t.rep) (fun t => ?_) (fun t => ?_) S
  · simp only [Linear.comp_smul, Linear.smul_comp, RibbonCategory.twist_naturality f]
  · simp only [twist_eq_smul (k := k) t.rep, smul_smul]
  · rw [mul_assoc, ← sum_inv_twist_mul_qdim_mul_sMatrix t]
    exact Finset.sum_congr (by ext; simp) fun s _ => rfl

end SkeinStructure.GraphBasis

end
