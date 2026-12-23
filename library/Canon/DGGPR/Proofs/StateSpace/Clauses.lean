/-
The algebraic clauses of the theorem on the state spaces of closed surfaces.
-/
import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.Lemmas.TensorCat.FactorizableIntegral
import Canon.Lyubashenko.Proofs.MappingClass.Lifts

/-!
# The algebra of the state spaces

A factorizable finite ribbon category is unimodular, Lyubashenko's operators on the powers of its
coend exist, the twist values are non-zero and exactly one trace is normalised. So only the
functor of the theorem on the state spaces remains, for the trace normalised on the loop.

## Main results

* `DGGPR.StateSpace.exists_joinOperator`: the twist of the inner strands of two factors.
* `DGGPR.StateSpace.existsUnique_normalised`: the normalisation read at the sections of the cover.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace DGGPR.StateSpace

open Lyubashenko.MappingClass in
/-- The twist of the second strand of a leg together with the first strand of the next is an
automorphism of `F ⊗ F`. -/
theorem exists_joinOperator {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (θ : 𝟭 C ≅ 𝟭 C)
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) :
    ∃ J : F ⊗ F ≅ F ⊗ F, ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J.hom =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
        (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
          ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
          (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
        (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) := by
  let H := hasStrandTwists_of_isDualCoend hF θ
  refine ⟨isoOfUnit (innerTwist H), fun X Y => ?_⟩
  have h : (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
      (i X ⊗ₘ i Y)) ≫ (isoOfUnit (innerTwist H)).hom =
      X ◁ ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) :=
    intertwines_innerTwist H X Y
  rw [← cancel_epi (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv,
    ← cancel_epi (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom)]
  simpa using h

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
  {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
  (hnd : TensorCat.IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
  (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0)
  (hΛ : TensorCat.IsTwoSidedIntegral m ε Λ) {δ : k} (hδ : δ ≠ 0)

include hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ hδ in
/-- Exactly one trace takes the value one on `p ≫ η` at the cover `p` of the unit whenever
`ω(Λ ⊗ -)` is `δ` times the evaluation of `p ≫ η`, and it is the normalised trace. -/
theorem existsUnique_normalised :
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      (ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
        (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (η : 𝟙_ C ⟶ P),
          (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = δ • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
          t ⟨P, hp.projective⟩ (p ≫ η) = 1) ∧
        ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
          i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
          t ⟨P, hp.projective⟩ L = δ) ∧
      ∀ t', ModifiedTrace.IsRightTrace θ (isProjective C) t' →
        (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (η : 𝟙_ C ⟶ P),
          (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = δ • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
          t' ⟨P, hp.projective⟩ (p ≫ η) = 1) → t' = t := by
  obtain ⟨t₀, ht₀0, ht₀, huniq⟩ := exists_projectiveTrace hC h1 hθ hu
  obtain ⟨t, ⟨ht, hN⟩, -⟩ := exists_normalisedTrace hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ hδ
  refine ⟨t, ⟨ht, fun P p hp η hη => ?_, hN⟩, fun t' ht' hN' => ?_⟩
  · have hL : i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = (δ • (p ≫ η)) ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P := by
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← hη,
        MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
    have h := hN P p hp _ hL
    rwa [map_smul, smul_eq_mul, mul_eq_left₀ hδ] at h
  · obtain ⟨P, p, hp, -⟩ := id hu
    obtain ⟨η, hη, hη1⟩ :=
      exists_section_of_normalised hC h1 hu hF hw hnd hm hε hΛ0 hΛ ht hδ hN P p hp
    have h' := hN' P p hp η hη
    have h0 : t' ≠ 0 := fun h => by simp [h] at h'
    obtain ⟨a, -, ha⟩ := huniq t (ht) (normalised_ne_zero hu hδ hN)
    obtain ⟨b, -, hb⟩ := huniq t' ht' h0
    subst ha hb
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hη1 h'
    rw [mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hη1) (h'.trans hη1.symm)]

end DGGPR.StateSpace
