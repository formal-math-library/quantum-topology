/-
The operator of the twist about a rim on the fillings by the handlebody.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing
import Canon.DefectTQFT.Proofs.RT.Handlebody.Dimension
import Canon.DefectTQFT.Proofs.RT.Handlebody.LinkTwist
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.TurnedClosing
import Canon.DefectTQFT.Proofs.RT.Handlebody.TurnElements
import Canon.DefectTQFT.Proofs.RT.Handlebody.Vectors
import Canon.Lemmas.DefectTQFT.AGS.LoopTwist

/-!
# The twist about a rim

A form on the power of the coend is the sum, over simple colours of the linking loops, of the
forms of cofillings by such loops. The twist about a rim twists the linking loop of its hole by a
scalar, and on that colour the inverse twist element of the regular family is the same scalar up
to the Gauss sum. So the operator of the twist is, against every form, the inverse of the twist
element of the core loop, up to one scalar.

## Main results

* `DefectTQFT.HandlebodyModel.exists_rimTwist`: the operator.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open DGGPR DGGPR.Spanning DefectTQFT.HandlebodyModel RibbonGraphB
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open FactorizationHomology

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ) (F : CoendAlgebra C) {D : ℂ}
  (hD : D ^ 2 = premodularDim ℂ θ) (Z : RTTheory ℂ θ D) (g : ℕ)

omit [IsFusion ℂ C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] in
/-- An endomorphism of the power moves into the pairing past an invariant of the opposite power. -/
theorem comp_invariant_pairing {P T : C} (x : 𝟙_ C ⟶ P) (τ : T ⟶ T) (np : P ⊗ T ⟶ 𝟙_ C) :
    τ ≫ (λ_ T).inv ≫ x ▷ T ≫ np = (λ_ T).inv ≫ x ▷ T ≫ P ◁ τ ≫ np := by
  rw [← whisker_exchange_assoc]
  simp

open scoped Manifold ContDiff in
include hθ hD in
/-- **The twist about a rim** is, against every form, the inverse twist element of the core loop,
up to one scalar. -/
theorem exists_rimTwist
    (hh : Surface.IsOfType (handleSurface (C := C) g).surface.carrier (g + 1) 0 0)
    (j : Fin (g + 1))
    (hr : _root_.AGS.IsActionFamily (slotFamily F (_root_.AGS.regular F) (g + 1) j))
    {t : Surface.Mod (handleSurface (C := C) g).surface.orientation
      (∅ : Set (handleSurface (C := C) g).surface.carrier)}
    (ht : Surface.IsDehnTwist (handleSurface (C := C) g).surface.orientation ∅
      (Canon.StandardSurface.rimCircle (g + 1) j) t) :
    ∃ (f : Surface.diffeoGroup (handleSurface (C := C) g).surface.orientation
          (∅ : Set (handleSurface (C := C) g).surface.carrier))
      (f' : (handleSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (handleSurface (C := C) g).surface.carrier)
      (A : Z.obj (handleSurface g) ⟶ Z.obj (handleSurface g)) (c : ℂ),
      QuotientGroup.mk f = t ∧ f'.toHomeomorph = (f : _ ≃ₜ _) ∧
      IsCylinderOperator Z.map f' A ∧ c ≠ 0 ∧
      ∀ (X : Fin (g + 1) → C) (φ₀ : 𝟙_ C ⟶ rowObj (footRow g X))
        (ψ : GluingPattern.tensorPow F.X (g + 1) ⟶ 𝟙_ C) (Λ : Z.obj (handleSurface g) →ₗ[ℂ] ℂ),
        (∀ (Y : Fin (g + 1) → C) (φ₁ : 𝟙_ C ⟶ rowObj (footRow g Y)),
          Λ (fillingVector Z.map Z.unit (handleFilling g Y φ₁)) • 𝟙 (𝟙_ C) =
            φ₁ ≫ powLegs F (g + 1) Y ≫ ψ) →
        Λ (A.hom (fillingVector Z.map Z.unit (handleFilling g X φ₀))) • 𝟙 (𝟙_ C) =
          c • (φ₀ ≫ powLegs F (g + 1) X ≫ (twistAut hθ F hr).inv ≫ ψ) := by
  classical
  obtain ⟨w, hw, hnd⟩ := exists_coendPairing hθ F
  obtain ⟨c₁, hc₁, hform⟩ := exists_cofillingForm hθ F hD Z g hw
  obtain ⟨f, f', A, c₂, hf, hf', hA, hc₂, htw⟩ := exists_rimTwistCofilling hθ hD Z j ht
  have hK := (hθ.isUnit_premodularDim ℂ).ne_zero
  have hG := gaussSum_neg_one_ne_zero hθ
  refine ⟨f, f', A, c₂ * (premodularDim ℂ θ / gaussSum ℂ θ (-1)), hf, hf', hA,
    mul_ne_zero hc₂ (div_ne_zero hK hG), fun X φ₀ ψ Λ hΛ => ?_⟩
  obtain ⟨x, hx⟩ := exists_nestedPairing_eq hnd (g + 1) (𝟙_ C)
    ((λ_ (GluingPattern.tensorPow F.X (g + 1))).hom ≫ ψ)
  obtain ⟨s, hs⟩ := exists_sum_comp_linkLegs F ℂ (g + 1)
  have hp : ∀ (Y : Fin (g + 1) → C) (v : GluingPattern.tensorPow F.X (g + 1) ⟶ 𝟙_ C),
      powLegs F (g + 1) Y ≫ v =
        pairLegs F (g + 1) Y ≫ eqToHom (tensorPow_eq_rec F (g + 1)).symm ≫ v :=
    fun Y v => Category.assoc _ _ _
  let col' (col : Fin (g + 1) → TensorCat.SimpleClass C) : ℕ → C := fun i =>
    if h : i < (g + 1) then (col ⟨i, h⟩).out else 𝟙_ C
  let ψc (col : Fin (g + 1) → TensorCat.SimpleClass C) :
      GluingPattern.tensorPow F.X (g + 1) ⟶ 𝟙_ C :=
    (λ_ (GluingPattern.tensorPow F.X (g + 1))).inv ≫
      (((x ≫ s col) ≫ linkLegs (fun _ => 𝟙_ C) (col' col) (fun Z => F.ι Z) (g + 1)) ▷
        GluingPattern.tensorPow F.X (g + 1)) ≫
      nestedPairing w (g + 1)
  choose E hE Γ hΓ hΓ' using fun col =>
    exists_linkingDiagram (fun _ => 𝟙_ C) (col' col) g hθ.1.2 (x ≫ s col)
  let μ (col : Fin (g + 1) → TensorCat.SimpleClass C) : Z.obj (handleSurface g) →ₗ[ℂ] ℂ :=
    Z.unit.inv.hom.comp (Z.map (cofilling g (hE col) (Γ col) (hΓ' col))).hom
  have hμ : ∀ col (Y : Fin (g + 1) → C) (φ₁ : 𝟙_ C ⟶ rowObj (footRow g Y)),
      μ col (fillingVector Z.map Z.unit (handleFilling g Y φ₁)) • 𝟙 (𝟙_ C) =
        c₁ • (φ₁ ≫ powLegs F (g + 1) Y ≫ ψc col) := by
    intro col Y φ₁
    refine (hform (x ≫ s col) (hE col) (Γ col) (hΓ' col) (hΓ col) (tensorPow_eq_rec F (g + 1))
      (eqToHom (tensorPow_eq_rec F (g + 1)).symm ≫ ψc col) ?_ Y φ₁).trans ?_
    · rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (Iso.hom_inv_id_assoc _ _).symm
    · exact congrArg (fun v : rowObj (footRow g Y) ⟶ 𝟙_ C => c₁ • (φ₁ ≫ v)) (hp Y (ψc col)).symm
  have hsum : ∑ col, ψc col = ψ := by
    simp only [ψc, ← Preadditive.comp_sum, Category.assoc, ← Preadditive.sum_comp,
      ← sum_whiskerRight]
    rw [hs, Category.comp_id, hx, Iso.inv_hom_id_assoc]
  -- the fillings span, so the form determines the functional
  have hΛ' : Λ = ∑ col, c₁⁻¹ • μ col := by
    obtain ⟨L, hL⟩ := exists_handleVectors F Z g (exists_closing hθ F hD Z g)
      (finrank_obj_le hθ hD Z _ rfl hh)
    have h : Λ ∘ₗ L.toLinearMap = (∑ col, c₁⁻¹ • μ col) ∘ₗ L.toLinearMap :=
      linearMap_ext_pairLegs (n := g + 1) F fun Y φ₁ => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        erw [hL]
        refine (IsFusion.unit_end (k := ℂ) (C := C)).1 ?_
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        show _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
        rw [LinearMap.sum_apply, Finset.sum_smul]
        refine (hΛ Y φ₁).trans ?_
        refine Eq.trans ?_ (Finset.sum_congr rfl fun col _ =>
          (show φ₁ ≫ powLegs F (g + 1) Y ≫ ψc col =
              (c₁⁻¹ • μ col) (fillingVector Z.map Z.unit (handleFilling g Y φ₁)) • 𝟙 (𝟙_ C) by
            rw [LinearMap.smul_apply, smul_eq_mul, mul_smul]
            exact ((congrArg (c₁⁻¹ • ·) (hμ col Y φ₁)).trans
              (inv_smul_smul₀ hc₁ _)).symm))
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, hsum]
        rfl
    exact LinearMap.ext fun v => by simpa using LinearMap.congr_fun h (L.symm v)
  have htwist : ∀ col, (twistAut hθ F hr).inv ≫ ψc col =
      ((premodularDim ℂ θ)⁻¹ * (gaussSum ℂ θ (-1) * twistScalar ℂ θ (col j).out)) • ψc col := by
    intro col
    refine Eq.trans (congrArg (· ≫ ψc col) (show (twistAut hθ F hr).inv =
      (premodularDim ℂ θ)⁻¹ • twistElementInv ℂ θ _ from rfl)) ?_
    rw [Linear.smul_comp, mul_smul]
    congr 1
    simp only [ψc]
    rw [comp_invariant_pairing]
    simp only [comp_whiskerRight, Category.assoc]
    erw [linkLegs_twistElementInv hθ hw (fun _ => 𝟙_ C) (col' col) (g + 1) j j.2 (col j)
      (dif_pos j.2)]
    simp only [Linear.comp_smul]
  have hval : ∀ col, μ col (A.hom (fillingVector Z.map Z.unit (handleFilling g X φ₀))) =
      c₂ * twistScalar ℂ θ (col j).out *
        μ col (fillingVector Z.map Z.unit (handleFilling g X φ₀)) := by
    intro col
    refine htw (x ≫ s col) (hE col) (Γ col) (hΓ' col) (hΓ col) ?_ X φ₀
    rw [dif_pos j.2]
    exact (endScalar_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end ℂ (col j).out) (θ.hom.app (col j).out)).symm
  rw [hΛ', LinearMap.sum_apply, Finset.sum_smul, ← hsum]
  have key : ∀ {P : C} (u : 𝟙_ C ⟶ P) (v : P ⟶ GluingPattern.tensorPow F.X (g + 1)) (e : ℂ),
      e • (u ≫ v ≫ (twistAut hθ F hr).inv ≫ ∑ col, ψc col) =
        ∑ col, (e * ((premodularDim ℂ θ)⁻¹ *
          (gaussSum ℂ θ (-1) * twistScalar ℂ θ (col j).out))) • (u ≫ v ≫ ψc col) :=
    fun u v e => by
      simp only [Preadditive.comp_sum, Finset.smul_sum, htwist, Linear.comp_smul, smul_smul]
  refine Eq.trans (Finset.sum_congr rfl fun col _ => ?_) (key φ₀ (powLegs F (g + 1) X) _).symm
  rw [LinearMap.smul_apply, smul_eq_mul, hval, mul_smul, mul_smul]
  refine (congrArg (fun v => c₁⁻¹ • (c₂ * _) • v) (hμ col X φ₀)).trans ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

end DefectTQFT.HandlebodyModel

end
