import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.STransformIso
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.RenormalizedInvariant
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.FiniteTensorCategory

/-!
# The coproduct of the integral is a non-degenerate copairing

In a factorizable finite ribbon category the S-transformation `y ↦ ω(y, Λ₁) Λ₂` of the integral is
invertible, so every morphism into `T ⊗ F` is `z(·, Λ₁) ⊗ Λ₂` for some `z`.

## Main results

* `DGGPR.toRightCoendLeg_comp_comul`: the coproduct on the legs `Xᘁ ⊗ X`.
* `DGGPR.exists_integral_copairing`: the copairing.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- The isomorphism `ᘁ(Xᘁ) ≅ X` carries one coevaluation to the other. -/
theorem coevaluation_comp_leftDualOfRightDualIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (X : C) :
    η_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) ≫ (leftDualOfRightDualIso X).hom ▷ (Xᘁ : C) =
      η_ X (Xᘁ : C) := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ (Xᘁ : C) (Xᘁ : C)
    ⟨X⟩ ⟨(ᘁ(Xᘁ : C) : C)⟩ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- **The coproduct of the coend** on the legs `Xᘁ ⊗ X`. -/
theorem toRightCoendLeg_comp_comul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (X : C) :
    toRightCoendLeg i X ≫ Δ =
      (Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
        (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i X) := by
  have he := coevaluation_comp_leftDualOfRightDualIso X
  unfold toRightCoendLeg
  generalize leftDualOfRightDualIso X = e at he ⊢
  rw [Category.assoc, hΔ, ← he, ← tensorHom_comp_tensorHom]
  generalize i (Xᘁ : C) ⊗ₘ i (Xᘁ : C) = j
  calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁
          (𝟙_ C ◁ e.inv ≫ η_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) ▷ (ᘁ(Xᘁ : C) : C)) ⊗≫ j := by
        simp only [coendComulLeg]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) ▷ X) ⊗≫
          (Xᘁ : C) ◁ ((e.hom ≫ e.inv) ▷ ((Xᘁ : C) ⊗ X)) ⊗≫
          ((Xᘁ : C) ⊗ (ᘁ(Xᘁ : C) : C)) ◁ ((Xᘁ : C) ◁ e.inv) ≫ j := by
        rw [whisker_exchange, Iso.hom_inv_id]; monoidal
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def]; monoidal

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- **The coproduct of the integral is a non-degenerate copairing**: every morphism into `T ⊗ F` is
`z(·, Λ₁) ⊗ Λ₂`. -/
theorem exists_integral_copairing (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : IsDualCoend (𝟭 C) F i} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsLeftCoendPairing F i w)
    (hnd : IsNondegeneratePairing w) {Λ : 𝟙_ C ⟶ F} (hI : Lyubashenko.IsNonzeroIntegral hF Λ) :
    ∃ Δ : F ⟶ F ⊗ F,
      (∀ X : C, toRightCoendLeg i X ≫ Δ =
        (Xᘁ : C) ◁ ((λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom) ≫
          (α_ (Xᘁ : C) X ((Xᘁ : C) ⊗ X)).inv ≫ (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i X)) ∧
      ∀ {S T : C} (y : S ⟶ T ⊗ F), ∃ z : S ⊗ F ⟶ T,
        (ρ_ S).inv ≫ S ◁ (Λ ≫ Δ) ≫ (α_ S F F).inv ≫ z ▷ F = y := by
  obtain ⟨_, rfl⟩ := hC.2.abelian
  have := hC.2.finite_hom F F
  obtain ⟨hΛ0, m, ε, hm, hε, hΛ⟩ := hI
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨s, -, hs⟩ := (hF.isIso_contract_integral k hθ hw.2 hnd hm hΔ
    (fun X => by simpa using hε.2 X) hγ hΛ.2 hΛ0).out
  refine ⟨Δ, toRightCoendLeg_comp_comul hΔ, fun {S T} y =>
    ⟨(y ≫ T ◁ s) ▷ F ≫ (α_ T F F).hom ≫ T ◁ w ≫ (ρ_ T).hom, ?_⟩⟩
  calc _ = 𝟙 _ ⊗≫ (S ◁ (Λ ≫ Δ) ≫ (y ≫ T ◁ s) ▷ (F ⊗ F)) ⊗≫ T ◁ (w ▷ F) ⊗≫ 𝟙 _ := by monoidal
    _ = y ≫ T ◁ (s ≫ (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) := by
        rw [whisker_exchange]; monoidal
    _ = y := by rw [hs]; simp

end DGGPR
