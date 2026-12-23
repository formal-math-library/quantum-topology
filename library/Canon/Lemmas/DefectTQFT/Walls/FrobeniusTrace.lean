/-
The module trace on the right modules of a Δ-separable symmetric Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.Walls.TraceForm
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# The trace of right modules

* `DefectTQFT.Walls.exists_moduleTrace_rightMod`: for a Δ-separable symmetric Frobenius algebra of
  a spherical fusion category the left trace of the underlying morphism is a module trace.
* `DefectTQFT.Walls.rightMod_isModuleCategory`: the right modules of a separable algebra form a
  module category.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj ComonObj PivotalCategoryB
open TensorCat (RightMod ModuleTrace)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Frobenius

variable (A : C) [FrobeniusObj A]

/-- The comultiplication is multiplication with the copairing `η ≫ Δ` on the left. -/
theorem comulLeft_copairing : comulLeft A (η[A] ≫ Δ[A]) = Δ[A] := by
  rw [comulLeft, comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc]

/-- The comultiplication is multiplication with the copairing `η ≫ Δ` on the right. -/
theorem comulRight_copairing : comulRight A (η[A] ≫ Δ[A]) = Δ[A] := by
  rw [comulRight, MonoidalCategory.whiskerLeft_comp_assoc, ← FrobeniusObj.mul_comul',
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- The counit is a form with copairing `η ≫ Δ`. -/
theorem formCopairing_counit : FormCopairing A ε[A] (η[A] ≫ Δ[A]) where
  zigzag_right := by
    have h := congrArg (fun f => f ≫ ε[A] ▷ A ≫ (λ_ A).hom) (comulRight_copairing A)
    simp only [comulRight, Category.assoc, counit_comul_assoc, Iso.inv_hom_id] at h
    simpa using h
  zigzag_left := by
    have h := congrArg (fun f => f ≫ A ◁ ε[A] ≫ (ρ_ A).hom) (comulLeft_copairing A)
    simp only [comulLeft, Category.assoc, comul_counit_assoc, Iso.inv_hom_id] at h
    simpa using h

variable {A}

/-- The average of a morphism between underlying objects of right modules. -/
abbrev average {N N' : RightMod A} (h : N.X ⟶ N'.X) : N.X ⟶ N'.X :=
  (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A ≫ h ▷ A ≫ N'.act

/-- Acting and then carrying the comultiplication is carrying the copairing. -/
theorem act_comp_copairing (N : RightMod A) :
    N.act ≫ (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A =
      N.X ◁ Δ[A] ≫ (α_ N.X A A).inv ≫ N.act ▷ A := by
  calc _ = 𝟙 _ ⊗≫ (N.act ▷ 𝟙_ C ≫ N.X ◁ (η[A] ≫ Δ[A])) ⊗≫ N.act ▷ A := by monoidal
    _ = 𝟙 _ ⊗≫ (N.X ⊗ A) ◁ (η[A] ≫ Δ[A]) ⊗≫ (N.act ▷ A ≫ N.act) ▷ A := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (N.X ⊗ A) ◁ (η[A] ≫ Δ[A]) ⊗≫
        ((α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act) ▷ A := by
      rw [N.act_mul, Iso.hom_inv_id_assoc]
    _ = N.X ◁ comulRight A (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A := by
      simp only [comulRight]; monoidal
    _ = _ := by rw [comulRight_copairing]

/-- The average is a morphism of right modules. -/
theorem average_intertwine {N N' : RightMod A} (h : N.X ⟶ N'.X) :
    N.act ≫ average h = average h ▷ A ≫ N'.act := by
  calc N.act ≫ average h
      = (N.act ≫ (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A) ≫
          h ▷ A ≫ N'.act := by simp only [average, Category.assoc]
    _ = (N.X ◁ comulLeft A (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A) ≫
          h ▷ A ≫ N'.act := by rw [act_comp_copairing, comulLeft_copairing]
    _ = 𝟙 _ ⊗≫ N.X ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫
          ((N.X ⊗ A) ◁ μ[A] ≫ (N.act ≫ h) ▷ A) ⊗≫ N'.act := by
      simp only [comulLeft]; monoidal
    _ = 𝟙 _ ⊗≫ N.X ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫ (N.act ≫ h) ▷ (A ⊗ A) ⊗≫
          (N'.X ◁ μ[A] ≫ N'.act) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [N'.act_mul]; simp only [average]; monoidal

/-- Averaging commutes with composing a morphism of right modules before. -/
theorem comp_average {N N' N'' : RightMod A} (f : N ⟶ N') (h : N'.X ⟶ N''.X) :
    f.1 ≫ average h = average (f.1 ≫ h) := by
  calc f.1 ≫ average h
      = 𝟙 _ ⊗≫ (f.1 ▷ 𝟙_ C ≫ N'.X ◁ (η[A] ≫ Δ[A])) ⊗≫ (N'.act ≫ h) ▷ A ⊗≫ N''.act := by
        simp only [average]; monoidal
    _ = 𝟙 _ ⊗≫ N.X ◁ (η[A] ≫ Δ[A]) ⊗≫ ((f.1 ▷ A ≫ N'.act) ≫ h) ▷ A ⊗≫ N''.act := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← f.2]; simp only [average]; monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The partial trace of the comultiplication of a symmetric Frobenius algebra is the window. -/
theorem partialTrace_comulRight
    (hsym : FormSymmetric (μ[A] ≫ ε[A])) :
    (η_ A (Aᘁ : C) ≫ (comulRight A (η[A] ≫ Δ[A])) ▷ (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).hom ≫
        A ◁ evaluationPivotal A ≫ (ρ_ A).hom) = (η[A] ≫ Δ[A]) ≫ μ[A] := by
  let c := η[A] ≫ Δ[A]
  have hz := formCopairing_counit A
  calc _ = (c ≫ A ◁ formMapRight (μ[A] ≫ ε[A])) ≫ (comulRight A c) ▷ (Aᘁ : C) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom := by
        rw [copairing_comp_formMapRight hz.zigzag_left]
    _ = c ≫ (A ◁ formMapRight (μ[A] ≫ ε[A]) ≫ (comulRight A c) ▷ (Aᘁ : C)) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
    _ = c ≫ comulRight A c ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (A ◁ formMapPivotal (μ[A] ≫ ε[A]) ≫ evaluationPivotal A) ≫ (ρ_ A).hom := by
        rw [whisker_exchange, show formMapRight (μ[A] ≫ ε[A]) = formMapPivotal _ from hsym]
        monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ A ◁ (c ▷ A) ⊗≫ (μ[A] ▷ (A ⊗ A) ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
        rw [formMapPivotal_evaluation]
        simp only [comulRight]; monoidal
    _ = c ≫ A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ≫
          μ[A] := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz.zigzag_left, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Averaging preserves the left trace. -/
theorem leftTrace_average [IsSpherical C] (hA : TensorCat.IsDeltaSeparableSymmetric A)
    {N : RightMod A} (h : N.X ⟶ N.X) : leftTrace (average h) = leftTrace h := by
  let i : N.X ⟶ N.X ⊗ A :=
    (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A
  let _ := leftDualPairing A
  have hptr : Pivotal.rightPartialTrace A (Aᘁ : C) (N.X ◁ Δ[A] ≫ (α_ N.X A A).inv ≫ N.act ▷ A) =
      𝟙 N.X := by
    calc _ = (ρ_ N.X).inv ≫ N.X ◁ (η_ A (Aᘁ : C) ≫ (comulRight A (η[A] ≫ Δ[A])) ▷ (Aᘁ : C) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom) ≫ N.act := by
          rw [comulRight_copairing]
          simp only [Pivotal.rightPartialTrace]
          change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ N.X ◁ evaluationPivotal A ≫ _ = _
          calc _ = 𝟙 _ ⊗≫ N.X ◁ η_ A (Aᘁ : C) ⊗≫ N.X ◁ Δ[A] ▷ (Aᘁ : C) ⊗≫
                (N.act ▷ (A ⊗ (Aᘁ : C)) ≫ N.X ◁ evaluationPivotal A) ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 N.X := by
        rw [partialTrace_comulRight hA.symmetric, Category.assoc, hA.comul_mul, Category.comp_id,
          N.act_one, Iso.inv_hom_id]
  calc leftTrace (average h) = leftTrace (i ≫ h ▷ A ≫ N.act) := by
        simp only [average, i, Category.assoc]
    _ = leftTrace ((h ▷ A ≫ N.act) ≫ i) := leftTrace_comp_comm _ _
    _ = rightTrace (h ▷ A ≫ (N.X ◁ Δ[A] ≫ (α_ N.X A A).inv ≫ N.act ▷ A)) := by
        rw [IsSpherical.leftTrace_eq_rightTrace, Category.assoc]
        simp only [i]
        rw [act_comp_copairing]
    _ = rightTrace h := by rw [rightTrace_whiskerRight_comp, hptr, Category.comp_id]
    _ = leftTrace h := (IsSpherical.leftTrace_eq_rightTrace h).symm

end Frobenius

section Trace

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C]

include k in
/-- In a fusion category the pairing of morphisms by the left trace is nondegenerate. -/
theorem eq_zero_of_forall_leftTrace [TensorCat.IsFusion k C] {X Y : C} (f : X ⟶ Y)
    (h : ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) : f = 0 := by
  let _ := leftDualPairing X
  have hv : TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f = 0 := by
    by_contra hne
    have := TensorCat.IsFusion.simple_unit k C
    obtain ⟨ab, hab⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
    subst hab
    have : Mono (TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f) :=
      mono_of_nonzero_from_simple hne
    obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k
      (TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f)
    have hr' : (TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f) ≫ r = 𝟙 _ := by
      rw [← cancel_mono (TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f), Category.assoc, hr,
        Category.id_comp]
    obtain ⟨g, hg⟩ : ∃ g : Y ⟶ X, (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) = r := by
      refine ⟨(λ_ Y).inv ≫ η_ X (Xᘁ : C) ▷ Y ≫ (α_ X (Xᘁ : C) Y).hom ≫ X ◁ r ≫ (ρ_ X).hom, ?_⟩
      calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ Y ⊗≫
            (((Xᘁ : C) ⊗ X) ◁ r ≫ ε_ X (Xᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ▷ Y ⊗≫ r := by
          rw [whisker_exchange]; monoidal
        _ = r := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
    refine id_nonzero (𝟙_ C) (hr'.symm.trans ?_)
    rw [← hg, ← h g]
    simp only [leftTrace, TensorCat.coevaluationPivotal, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  calc f = 𝟙 _ ⊗≫ (X ◁ η_ (Xᘁ : C) X ⊗≫ ε_ (Xᘁ : C) X ▷ X) ⊗≫ f := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) X ⊗≫ (ε_ (Xᘁ : C) X ▷ X ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) X ≫ (Xᘁ : C) ◁ f) ⊗≫ ε_ (Xᘁ : C) X ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 0 := by
      change 𝟙 _ ⊗≫ X ◁ (TensorCat.coevaluationPivotal X ≫ (Xᘁ : C) ◁ f) ⊗≫ _ ⊗≫ 𝟙 _ = 0
      rw [hv]
      simp [monoidalComp]

variable [MonoidalLinear k C]

include k in
/-- The left trace of the underlying morphism is a module trace on the right modules of a
Δ-separable symmetric Frobenius algebra of a spherical fusion category. -/
theorem exists_moduleTrace_rightMod [TensorCat.IsSphericalFusion k C] {A : C} [FrobeniusObj A]
    (hA : TensorCat.IsDeltaSeparableSymmetric A) :
    ∃ Θ : ModuleTrace k C (RightMod A), ∀ (N : RightMod A) (f : N ⟶ N),
      Θ.tr N f • 𝟙 (𝟙_ C) = leftTrace f.1 := by
  have hu := TensorCat.IsFusion.unit_end (k := k) (C := C)
  have hval : ∀ {X : C} (f : X ⟶ X),
      TensorCat.endScalar k (leftTrace f) • 𝟙 (𝟙_ C) = leftTrace f :=
    fun f => TensorCat.endScalar_smul_self k (exists_smul_unit k (leftTrace f))
  let tr : ∀ N : RightMod A, (N ⟶ N) →ₗ[k] k := fun N =>
    { toFun := fun f => TensorCat.endScalar k (leftTrace f.1)
      map_add' := fun f g => by
        rw [show (f + g).1 = f.1 + g.1 from rfl, leftTrace_add]
        exact TensorCat.endScalar_add hu _ _
      map_smul' := fun r f => by
        rw [show (r • f).1 = r • f.1 from rfl, leftTrace_smul]
        exact TensorCat.endScalar_smul hu _ _ }
  refine ⟨{
    tr := tr
    tr_comm := fun f g => congrArg (TensorCat.endScalar k) (leftTrace_comp_comm f.1 g.1)
    nondegenerate := fun {N N'} f hf => TensorCat.RightMod.hom_ext ?_
    tr_action := fun X N f => congrArg (TensorCat.endScalar k) ?_ }, fun N f => hval f.1⟩
  · refine eq_zero_of_forall_leftTrace k f.1 fun g => ?_
    rw [← leftTrace_average hA (f.1 ≫ g), ← comp_average]
    have h := hf ⟨average g, average_intertwine g⟩
    change TensorCat.endScalar k (leftTrace (f.1 ≫ average g)) = 0 at h
    rw [← hval (f.1 ≫ average g), h, zero_smul]
  · refine (leftTrace_tensor f.1).trans (congrArg leftTrace ?_)
    simp only [Pivotal.leftPartialTrace]
    rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The category of right modules of a separable algebra is a module category. -/
theorem rightMod_isModuleCategory [TensorCat.IsFusion k C] {A : C} [MonObj A]
    (hA : TensorCat.IsSeparableAlgebra A) :
    TensorCat.IsModuleCategory k C (RightMod A) := by
  have := TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra k hA
  have := TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra k hA
  have := TensorCat.RightMod.actionLinear k A
  exact (TensorCat.isExactModuleCategory_of_isSemisimple k C (RightMod A)).toIsModuleCategory

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalLinear k C] in
/-- The right modules of a nonzero algebra include a nonzero one. -/
theorem exists_rightMod_not_isZero {A : C} [MonObj A] (h : ¬ IsZero A) :
    ∃ N : RightMod A, ¬ IsZero N := by
  refine ⟨TensorCat.RightMod.regular A, fun h0 => h ((IsZero.iff_id_eq_zero A).2 ?_)⟩
  exact congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h0)

end Trace

end DefectTQFT.Walls
