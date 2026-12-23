/-
The dual of morphisms from a projective object modulo a doubled socle.
-/
import Canon.DGGPR.Proofs.CuttingAlgebra
import Canon.Lemmas.TensorCat.RadfordFourth.Invertible
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The algebra of the quotient that forgets a tether

Let `η : 𝟙 ⟶ P` be a non-zero morphism to a projective object of a finite tensor category with
simple unit.  The two maps `η ⊗ P` and `P ⊗ η` from `P` to `P ⊗ P` are equalised by `η` alone:
a morphism to `P` that equalises them factors through `η`.  When a non-zero modified trace makes
`Hom(P, X)` dual to `Hom(X, P)`, the forms on `Hom(P, X)` that do not see the precomposition with
the difference of the two maps are the morphisms `X ⟶ 𝟙`.

## Main results

* `DGGPR.comp_doubleUnit_eq`, `DGGPR.existsUnique_comp_eq`: the equaliser.
* `DGGPR.trace_comp_nondegenerate`: the pairing of `Hom(P, X)` with `Hom(X, P)`.
* `DGGPR.exists_dual_quotient_equiv`: the dual of the quotient.
-/

open CategoryTheory Limits MonoidalCategory TensorCat

noncomputable section

universe v

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C))

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] in
/-- A morphism through `η` equalises `η ⊗ P` and `P ⊗ η`. -/
theorem comp_doubleUnit_eq {P X : C} (η : 𝟙_ C ⟶ P) (x : X ⟶ 𝟙_ C) :
    (x ≫ η) ≫ (λ_ P).inv ≫ η ▷ P = (x ≫ η) ≫ (ρ_ P).inv ≫ P ◁ η := by
  rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, whisker_exchange, unitors_inv_equal]

omit [BraidedCategory C] in
include hC h1 in
/-- **The equaliser of the doubled unit.** A morphism to a projective `P` that equalises `η ⊗ P`
and `P ⊗ η`, for `η : 𝟙 ⟶ P` non-zero, factors uniquely through `η`. -/
theorem existsUnique_comp_eq {P : C} (hP : Projective P) {η : 𝟙_ C ⟶ P} (hη : η ≠ 0) {X : C}
    {b : X ⟶ P} (hb : b ≫ (λ_ P).inv ≫ η ▷ P = b ≫ (ρ_ P).inv ≫ P ◁ η) :
    ∃! x : X ⟶ 𝟙_ C, x ≫ η = b := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : Mono η := mono_of_nonzero_from_simple hη
  have : Injective P := CategoryTheory.IsFiniteTensorCategory.injective_of_projective k P
  have : Mono (η ▷ P) :=
    (CategoryTheory.IsFiniteTensorCategory.mono_epi_whiskerRight k η P).1 inferInstance
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 P) ((λ_ P).inv ≫ η ▷ P)
  have key : b ▷ P = (b ▷ P ≫ r ≫ (λ_ P).inv) ≫ η ▷ P := by
    calc b ▷ P = b ▷ P ≫ P ◁ (((λ_ P).inv ≫ η ▷ P) ≫ r) := by
          rw [hr, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = (b ≫ (ρ_ P).inv ≫ P ◁ η) ▷ P ≫ (α_ P P P).hom ≫ P ◁ r := by monoidal
      _ = (b ≫ (λ_ P).inv ≫ η ▷ P) ▷ P ≫ (α_ P P P).hom ≫ P ◁ r := by rw [hb]
      _ = b ▷ P ≫ (λ_ (P ⊗ P)).inv ≫ (η ▷ (P ⊗ P) ≫ P ◁ r) := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have hq : b ≫ cokernel.π η = 0 := by
    refine eq_zero_of_whiskerRight_eq_zero (D := P)
      (fun h => hη (h.eq_of_tgt η 0)) _ ?_
    rw [comp_whiskerRight, key, Category.assoc, ← comp_whiskerRight, cokernel.condition,
      MonoidalPreadditive.zero_whiskerRight, comp_zero]
  exact ⟨Abelian.monoLift η b hq, Abelian.monoLift_comp η b hq,
    fun x hx => (cancel_mono η).1 (hx.trans (Abelian.monoLift_comp η b hq).symm)⟩

variable {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)

include hC h1 hu ht ht0 in
/-- The pairing of `Hom(P, X)` with `Hom(X, P)` by the trace at a projective `P` is
non-degenerate. -/
theorem trace_comp_nondegenerate (P : (isProjective C).FullSubcategory) (X : C) :
    (∀ b : X ⟶ P.obj, (∀ f : P.obj ⟶ X, t P (f ≫ b) = 0) → b = 0) ∧
      ∀ f : P.obj ⟶ X, (∀ b : X ⟶ P.obj, t P (f ≫ b) = 0) → f = 0 := by
  refine ⟨fun b hb => ?_, fun f hf => ?_⟩
  · have hW : isProjective C (P.obj ⊗ (Xᘁ : C)) := (ht.2.1.2 P.obj (Xᘁ : C) P.property).1
    have h0 : η_ X (Xᘁ : C) ≫ b ▷ (Xᘁ : C) = 0 :=
      (trace_pairing_nondegenerate hC h1 hu ht ht0 ⟨P.obj ⊗ (Xᘁ : C), hW⟩).1 _ fun y => by
        rw [ht.2.2.2 P (Xᘁ : C) hW, ← Category.assoc,
          ModifiedTrace.rightPartialTrace_comp_whiskerRight]
        exact hb _
    calc b = (λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫
          (ρ_ X).hom ≫ b := by
          rw [ExactPairing.evaluation_coevaluation_assoc]
          simp
      _ = (λ_ X).inv ≫ (η_ X (Xᘁ : C) ≫ b ▷ (Xᘁ : C)) ▷ X ≫ (α_ P.obj (Xᘁ : C) X).hom ≫
          P.obj ◁ ε_ X (Xᘁ : C) ≫ (ρ_ P.obj).hom := by
          rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
            rightUnitor_naturality]
      _ = 0 := by rw [h0]; simp
  · have hW : isProjective C (P.obj ⊗ (ᘁX : C)) := (ht.2.1.2 P.obj (ᘁX : C) P.property).1
    have h0 : f ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = 0 :=
      (trace_pairing_nondegenerate hC h1 hu ht ht0 ⟨P.obj ⊗ (ᘁX : C), hW⟩).2 _ fun x => by
        rw [ht.2.2.2 P (ᘁX : C) hW, Category.assoc,
          ModifiedTrace.rightPartialTrace_whiskerRight_comp]
        exact hf _
    calc f = f ≫ (ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫
          ε_ (ᘁX : C) X ▷ X ≫ (λ_ X).hom := by
          rw [ExactPairing.coevaluation_evaluation_assoc]
          simp
      _ = (ρ_ P.obj).inv ≫ P.obj ◁ η_ (ᘁX : C) X ≫ (α_ P.obj (ᘁX : C) X).inv ≫
          (f ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ X ≫ (λ_ X).hom := by
          rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
            whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
      _ = 0 := by rw [h0]; simp

include hC h1 hu ht ht0 in
/-- **The dual of the quotient.** For a projective `P` and a non-zero `η : 𝟙 ⟶ P` the forms on
`Hom(P, X)` modulo the composites of `η ⊗ P - P ⊗ η` with morphisms `P ⊗ P ⟶ X` are the
morphisms `x : X ⟶ 𝟙`, through `f ↦ t_P (f ≫ x ≫ η)`. -/
theorem exists_dual_quotient_equiv (P : (isProjective C).FullSubcategory) {η : 𝟙_ C ⟶ P.obj}
    (hη : η ≠ 0) (X : C) :
    ∃ e : (X ⟶ 𝟙_ C) ≃ₗ[k] Module.Dual k ((P.obj ⟶ X) ⧸ LinearMap.range
        (Linear.leftComp k X ((λ_ P.obj).inv ≫ η ▷ P.obj - (ρ_ P.obj).inv ≫ P.obj ◁ η))),
      ∀ (x : X ⟶ 𝟙_ C) (f : P.obj ⟶ X),
        e x (Submodule.Quotient.mk f) = t P (f ≫ x ≫ η) := by
  set δ := (λ_ P.obj).inv ≫ η ▷ P.obj - (ρ_ P.obj).inv ≫ P.obj ◁ η with hδ
  have hPP : isProjective C (P.obj ⊗ P.obj) := (ht.2.1.2 P.obj P.obj P.property).1
  have hxδ : ∀ x : X ⟶ 𝟙_ C, (x ≫ η) ≫ δ = 0 := fun x => by
    rw [hδ, Preadditive.comp_sub, comp_doubleUnit_eq, sub_self]
  let B : (X ⟶ P.obj) →ₗ[k] Module.Dual k (P.obj ⟶ X) :=
    LinearMap.mk₂ k (fun b f => t P (f ≫ b))
      (fun b b' f => by rw [Preadditive.comp_add, map_add])
      (fun c b f => by rw [Linear.comp_smul, map_smul])
      (fun b f f' => by rw [Preadditive.add_comp, map_add])
      (fun c b f => by rw [Linear.smul_comp, map_smul])
  have hle : ∀ x : X ⟶ 𝟙_ C,
      LinearMap.range (Linear.leftComp k X δ) ≤ LinearMap.ker (B (x ≫ η)) := by
    rintro x _ ⟨g, rfl⟩
    show t P ((δ ≫ g) ≫ x ≫ η) = 0
    rw [Category.assoc, ht.2.2.1 P ⟨_, hPP⟩ δ (g ≫ x ≫ η), Category.assoc, hxδ, comp_zero,
      map_zero]
  let Φ : (X ⟶ 𝟙_ C) →ₗ[k] Module.Dual k ((P.obj ⟶ X) ⧸ LinearMap.range
      (Linear.leftComp k X δ)) :=
    { toFun := fun x => (LinearMap.range (Linear.leftComp k X δ)).liftQ (B (x ≫ η)) (hle x)
      map_add' := fun x x' => by
        ext f
        simp [B]
      map_smul' := fun c x => by
        ext f
        simp [B] }
  refine ⟨LinearEquiv.ofBijective Φ ⟨fun x x' h => ?_, fun φ => ?_⟩, fun x f => rfl⟩
  · have : Mono η := by
      obtain ⟨a, ha⟩ := hC.2.abelian
      subst ha
      exact mono_of_nonzero_from_simple hη
    refine (cancel_mono η).1 (sub_eq_zero.1 ?_)
    refine (trace_comp_nondegenerate hC h1 hu ht ht0 P X).1 _ fun f => ?_
    rw [Preadditive.comp_sub, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun h (Submodule.Quotient.mk f)
  have : FiniteDimensional k (P.obj ⟶ X) := by
    have := Lyubashenko.isTensor hC h1
    have := hC.2
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    have := isFiniteTensorCategory_of_isTensor k C
    exact IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  have hB : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
    obtain ⟨z, rfl⟩ := (Module.evalEquiv k (P.obj ⟶ X)).surjective ψ
    refine hψ0 ?_
    rw [(trace_comp_nondegenerate hC h1 hu ht ht0 P X).2 z
      fun b => LinearMap.mem_ker.1 (hψ (LinearMap.mem_range_self B b)), map_zero]
  obtain ⟨b, hb⟩ := hB (φ.comp (LinearMap.range (Linear.leftComp k X δ)).mkQ)
  have hbδ : b ≫ δ = 0 := by
    refine (trace_comp_nondegenerate hC h1 hu ht ht0 ⟨_, hPP⟩ X).1 _ fun g => ?_
    rw [← Category.assoc, ← ht.2.2.1 P ⟨_, hPP⟩ δ (g ≫ b), ← Category.assoc]
    refine (LinearMap.congr_fun hb (δ ≫ g)).trans ?_
    have h0 : (LinearMap.range (Linear.leftComp k X δ)).mkQ (δ ≫ g) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨g, rfl⟩
    rw [LinearMap.comp_apply, h0, map_zero]
  obtain ⟨x, hx, -⟩ := existsUnique_comp_eq hC h1 P.property hη (b := b)
    (sub_eq_zero.1 (by rw [← Preadditive.comp_sub]; exact hbδ))
  refine ⟨x, Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)⟩
  show t P (f ≫ x ≫ η) = _
  rw [hx]
  exact LinearMap.congr_fun hb f

end DGGPR

end
