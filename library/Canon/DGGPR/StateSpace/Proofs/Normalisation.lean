import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.Lemmas.CategoryTheory.BraidedLoop

/-!
# Two ways to normalise a trace

A trace on the projective objects of a factorizable category is normalised by its value on the
sections of the cover of the unit, or on the loops round that cover coloured by the integral.  The
two normalisations agree, since each such loop is a multiple of a section.

## Main results

* `StatementNotions.DGGPR.normalised_iff`
-/

open CategoryTheory MonoidalCategory

universe v

namespace StatementNotions.DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- The value one on the sections `p ≫ η` of the cover `p` of the unit for which `ω(Λ ⊗ -)` is `δ`
times the evaluation of `p ≫ η` is the value `δ` on the loops coloured by `Λ` round the cover. -/
theorem normalised_iff (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0)
    (hΛ : TensorCat.IsTwoSidedIntegral m ε Λ) {δ : k} (hδ : δ ≠ 0)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) :
    (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (η : 𝟙_ C ⟶ P),
        (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = δ • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
        t ⟨P, hp.projective⟩ (p ≫ η) = 1) ↔
      ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
        i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
        t ⟨P, hp.projective⟩ L = δ := by
  have key : ∀ {P : C} {p : P ⟶ 𝟙_ C} {η : 𝟙_ C ⟶ P},
      (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = δ • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
      i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = (δ • (p ≫ η)) ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P := fun hη => by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← hη,
      MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  refine ⟨fun h P p hp L hL => ?_, fun h P p hp η hη => ?_⟩
  · obtain ⟨t₀, ⟨ht₀, hN₀⟩, -⟩ :=
      _root_.DGGPR.exists_normalisedTrace hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ hδ
    obtain ⟨η, hη, -⟩ := _root_.DGGPR.exists_section_of_normalised hC h1 hu hF hw hnd hm hε hΛ0 hΛ
      ht₀ hδ hN₀ P p hp
    rw [RibbonCategory.whiskerRight_evaluation_injective (hL.symm.trans (key hη)), map_smul,
      h P p hp η hη, smul_eq_mul, mul_one]
  · have h' := h P p hp _ (key hη)
    rwa [map_smul, smul_eq_mul, mul_eq_left₀ hδ] at h'

end StatementNotions.DGGPR
