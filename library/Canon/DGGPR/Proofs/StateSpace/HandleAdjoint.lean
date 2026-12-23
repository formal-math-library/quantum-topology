/-
The transposes of Lyubashenko's twists for the pairing of the coend.
-/
import Canon.BraidRep.AtFactor
import Canon.Lyubashenko.HandleOperators
import Canon.Lyubashenko.Proofs.MappingClass.Lifts
import Canon.Lyubashenko.Proofs.MappingClass.STwist
import Canon.Lyubashenko.Proofs.SurgeryAlgebra
import Canon.TensorCat.CoendComul

/-!
# The conjugate of the twist by `S` is the transpose of the twist

For the pairing `w` of the coend of a factorizable finite ribbon category, the conjugate
`A = S⁻¹ ∘ T ∘ S` of the twist `T` of the coend by Lyubashenko's `S` is the transpose of `T` on
both sides, and its inverse that of `T⁻¹`.  So when forms on a tensor power of the coend come
from vectors through `w` slot by slot, `T` in one slot of a vector is `A` in that slot of the
form.

## Main results

* `DGGPR.handleConj_whiskerRight_pairing`: `w(A x, y) = w(x, T y)`.
* `DGGPR.whiskerLeft_handleConj_pairing`: `w(x, A y) = w(T x, y)`.
* `DGGPR.inv_whiskerRight_pairing`: transposes have transposed inverses.
* `DGGPR.atFactor_whiskerRight_pairing`: the same in one slot of a tensor power.
* `DGGPR.form_comp_eq`: the consumer form, on the forms of vectors.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace DGGPR

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverses of transposed automorphisms are transposes of each other. -/
theorem inv_whiskerRight_pairing {X Y Z : C} {A : X ≅ X} {B : Y ≅ Y} {w : X ⊗ Y ⟶ Z}
    (h : A.hom ▷ Y ≫ w = X ◁ B.hom ≫ w) : A.inv ▷ Y ≫ w = X ◁ B.inv ≫ w := by
  have h' := congrArg (fun q => A.inv ▷ Y ≫ X ◁ B.inv ≫ q) h
  rw [← MonoidalCategory.whiskerLeft_comp_assoc X B.inv B.hom, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, whisker_exchange_assoc A.hom B.inv,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'
  exact h'.symm

/-- When `A` is a transpose of `B`, the form of a vector moved by `B` is the form of the vector
after `A`. -/
theorem form_comp_eq {X Y Z : C} {A : X ⟶ X} {B : Y ⟶ Y} {p : X ⊗ Y ⟶ Z}
    (h : A ▷ Y ≫ p = X ◁ B ≫ p) (x : 𝟙_ C ⟶ Y) :
    (ρ_ X).inv ≫ X ◁ (x ≫ B) ≫ p = A ≫ (ρ_ X).inv ≫ X ◁ x ≫ p := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

variable [BraidedCategory C]

/-- **A transpose in one slot.** If a pairing of tensor powers pairs the slots one by one through
`w`, and `A` is a transpose of `B` for `w`, then `A` in one slot is the transpose of `B` in the
same slot. -/
theorem atFactor_whiskerRight_pairing {X : C} {A B : X ≅ X} {w : X ⊗ X ⟶ 𝟙_ C}
    {p : ∀ n, BraidRep.tensorPow X n ⊗ BraidRep.tensorPow X n ⟶ 𝟙_ C}
    (hp : ∀ n, p (n + 1) =
      tensorμ X (BraidRep.tensorPow X n) X (BraidRep.tensorPow X n) ≫ (w ⊗ₘ p n) ≫ (λ_ _).hom)
    (h : A.hom ▷ X ≫ w = X ◁ B.hom ≫ w) :
    ∀ (n : ℕ) (j : Fin n),
      (BraidRep.atFactor A n j).hom ▷ BraidRep.tensorPow X n ≫ p n =
        BraidRep.tensorPow X n ◁ (BraidRep.atFactor B n j).hom ≫ p n
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · show (A.hom ▷ BraidRep.tensorPow X n) ▷ (X ⊗ BraidRep.tensorPow X n) ≫ p (n + 1) =
        (X ⊗ BraidRep.tensorPow X n) ◁ (B.hom ▷ BraidRep.tensorPow X n) ≫ p (n + 1)
      rw [hp, ← tensorHom_id A.hom, ← tensorHom_id B.hom, tensorμ_natural_left_assoc,
        tensorμ_natural_right_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, h]
      simp
    · show (X ◁ (BraidRep.atFactor A n l).hom) ▷ (X ⊗ BraidRep.tensorPow X n) ≫ p (n + 1) =
        (X ⊗ BraidRep.tensorPow X n) ◁ (X ◁ (BraidRep.atFactor B n l).hom) ≫ p (n + 1)
      have ih := atFactor_whiskerRight_pairing hp h n l
      rw [hp, ← id_tensorHom X (BraidRep.atFactor A n l).hom,
        ← id_tensorHom X (BraidRep.atFactor B n l).hom, tensorμ_natural_left_assoc,
        tensorμ_natural_right_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, ih]
      simp

end Transpose

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C}
  {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F} {TL SL : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}
  (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  (hθ : TensorCat.IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i)
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
  (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
  (hΔ : IsCoendComul (𝟭 C) F i Δ) (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ)
  (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ TL SL J)

include hC h1 hθ hF hw hnd hm hε hΔ hΛ0 hΛ hop in
/-- The conjugate of the twist by `S` is the transpose of the twist on both sides. -/
theorem handleConj_pairing :
    (SL ≪≫ TL ≪≫ SL.symm).hom ▷ F ≫ w = F ◁ TL.hom ≫ w ∧
      F ◁ (SL ≪≫ TL ≪≫ SL.symm).hom ≫ w = TL.hom ▷ F ≫ w := by
  have hTL := hop.comp_T
  have hSL := hop.S_hom
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have hΔ' : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hΔ.2 X
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  obtain rfl : TL = N := Iso.ext (hF.hom_ext fun X => (hTL X).trans (hN X).symm)
  obtain ⟨dp, hdp⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ TL.hom ≫ ε)
  obtain ⟨dm, hdm⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ TL.inv ≫ ε)
  have hp : dp ≠ 0 := fun h => hF.integral_comp_twist_ne_zero hθ hw.2 hnd hγ hm he hΛ.2 hΛ0
    (g := TL.hom ≫ ε) (fun X => by rw [reassoc_of% hN X, he]) (by rw [hdp, h, zero_smul])
  have hq : dm ≠ 0 := fun h => hF.integral_comp_inv_twist_ne_zero hθ hw.2 hnd hm he hΛ.2 hΛ0
    (g := TL.inv ≫ ε) (fun X => by rw [reassoc_of% hN' X, he]) (by rw [hdm, h, zero_smul])
  have hΛ' : IsTwoSidedIntegral m ε (dm⁻¹ • Λ) :=
    ⟨by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hΛ.1,
        Linear.comp_smul],
      by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hΛ.2,
        Linear.comp_smul]⟩
  have hd' : (dm⁻¹ • Λ) ≫ TL.inv ≫ ε = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdm, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hdp' : (dm⁻¹ • Λ) ≫ TL.hom ≫ ε = (dm⁻¹ * dp) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdp, smul_smul]
  have H := Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend hF θ
  obtain ⟨M, hM, hSM, hMs, hMN⟩ := Lyubashenko.MappingClass.exists_loopIso H hθ hw.2 hm.isLegMul
    hN hN' he hΛ' hd' k hΔ' hγ.2 hnd (mul_ne_zero (inv_ne_zero hq) hp) hdp'
  have hS := Lyubashenko.MappingClass.leftContract_eq k hnd hSM hMs
  have hSJ : SL.hom = dp • (TL.inv ≫ M.inv ≫ TL.inv) := by
    rw [Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul] at hS
    have h := congrArg (dm • ·) hS
    simp only [smul_smul, mul_inv_cancel₀ hq, one_smul, ← mul_assoc, one_mul] at h
    rw [hSL, h]
  have hA : (SL ≪≫ TL ≪≫ SL.symm).hom = M.hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, hSJ,
      Linear.comp_smul, hMN, Linear.smul_comp]
  rw [hA, hM]
  exact ⟨Lyubashenko.MappingClass.insert_whiskerRight_pairing hF.isLegFamily hθ hw.2 hm.isLegMul hN
      hN' he hΛ' hd' hΔ',
    Lyubashenko.MappingClass.whiskerLeft_insert_pairing hθ hw.2 hm.isLegMul hN hN' he hΛ' hd' H⟩

include hC h1 hθ hF hw hnd hm hε hΔ hΛ0 hΛ hop in
/-- **The first transpose**: `w(A x, y) = w(x, T y)` for the conjugate `A` of `T` by `S`. -/
theorem handleConj_whiskerRight_pairing :
    (SL ≪≫ TL ≪≫ SL.symm).hom ▷ F ≫ w = F ◁ TL.hom ≫ w :=
  (handleConj_pairing hC h1 hθ hF hw hnd hm hε hΔ hΛ0 hΛ hop).1

include hC h1 hθ hF hw hnd hm hε hΔ hΛ0 hΛ hop in
/-- **The second transpose**: `w(x, A y) = w(T x, y)` for the conjugate `A` of `T` by `S`. -/
theorem whiskerLeft_handleConj_pairing :
    F ◁ (SL ≪≫ TL ≪≫ SL.symm).hom ≫ w = TL.hom ▷ F ≫ w :=
  (handleConj_pairing hC h1 hθ hF hw hnd hm hε hΔ hΛ0 hΛ hop).2

end DGGPR

end
