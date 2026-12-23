/-
The module trace of a separable algebra with a symmetric form.
-/
import Canon.Lemmas.DefectTQFT.Walls.ActElement
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusTrace
import Canon.Lemmas.DefectTQFT.Walls.FormWindow

/-!
# The module trace of a symmetric Frobenius algebra that is separable

For a separable symmetric Frobenius algebra `A` of a spherical fusion category, Δ-separability
not assumed, let `z` be the element with `∑ c' z c'' = 1` for the copairing `c = ∑ c' ⊗ c''`.
The left trace of `f ≫ (- · z)` is a module trace on the right modules.  So the window of `A`
need not be invertible for its module category to have a trace.

* `DefectTQFT.Walls.exists_moduleTrace_of_symmetric`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj ComonObj PivotalCategoryB
open TensorCat (RightMod ModuleTrace)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [FrobeniusObj A]

/-- Acting by an element commutes with morphisms of modules. -/
theorem comp_actElement (z : 𝟙_ C ⟶ A) {N N' : RightMod A} (f : N ⟶ N') :
    f.1 ≫ actElement z N' = actElement z N ≫ f.1 := by
  calc _ = 𝟙 _ ⊗≫ (f.1 ▷ 𝟙_ C ≫ N'.X ◁ z) ⊗≫ N'.act := by monoidal
    _ = 𝟙 _ ⊗≫ N.X ◁ z ⊗≫ (f.1 ▷ A ≫ N'.act) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← f.2]; monoidal

/-- Acting and then acting by an element is acting by a product. -/
theorem act_comp_actElement (z : 𝟙_ C ⟶ A) (N : RightMod A) :
    N.act ≫ actElement z N = N.X ◁ rightMul z ≫ N.act := by
  calc _ = 𝟙 _ ⊗≫ (N.act ▷ 𝟙_ C ≫ N.X ◁ z) ⊗≫ N.act := by monoidal
    _ = 𝟙 _ ⊗≫ (N.X ⊗ A) ◁ z ⊗≫ (N.act ▷ A ≫ N.act) := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [show N.act ▷ A ≫ N.act = (α_ _ _ _).hom ≫ N.X ◁ μ[A] ≫ N.act by
        rw [N.act_mul, Iso.hom_inv_id_assoc]]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The partial trace of an endomorphism followed by the comultiplication of a symmetric
Frobenius algebra is the window with the endomorphism inside. -/
theorem partialTrace_comp_comulRight (hsym : FormSymmetric (μ[A] ≫ ε[A])) (g : A ⟶ A) :
    (η_ A (Aᘁ : C) ≫ (g ≫ comulRight A (η[A] ≫ Δ[A])) ▷ (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).hom ≫
        A ◁ evaluationPivotal A ≫ (ρ_ A).hom) = (η[A] ≫ Δ[A]) ≫ g ▷ A ≫ μ[A] := by
  let c := η[A] ≫ Δ[A]
  have hz := formCopairing_counit A
  calc _ = (c ≫ A ◁ formMapRight (μ[A] ≫ ε[A])) ≫ (g ≫ comulRight A c) ▷ (Aᘁ : C) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom := by
        rw [copairing_comp_formMapRight hz.zigzag_left]
    _ = c ≫ (A ◁ formMapRight (μ[A] ≫ ε[A]) ≫ (g ≫ comulRight A c) ▷ (Aᘁ : C)) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
    _ = c ≫ (g ≫ comulRight A c) ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (A ◁ formMapPivotal (μ[A] ≫ ε[A]) ≫ evaluationPivotal A) ≫ (ρ_ A).hom := by
        rw [whisker_exchange, show formMapRight (μ[A] ≫ ε[A]) = formMapPivotal _ from hsym]
        monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ g ▷ A ⊗≫ A ◁ (c ▷ A) ⊗≫ (μ[A] ▷ (A ⊗ A) ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫
          𝟙 _ := by
        rw [formMapPivotal_evaluation]
        simp only [comulRight]; monoidal
    _ = c ≫ g ▷ A ≫ A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
          (ρ_ A).hom) ≫ μ[A] := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz.zigzag_left, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Averaging and acting by `z` preserves the left trace. -/
theorem leftTrace_average_actElement [IsSpherical C] (hsym : FormSymmetric (μ[A] ≫ ε[A]))
    {z : 𝟙_ C ⟶ A} (hz : (η[A] ≫ Δ[A]) ≫ rightMul z ▷ A ≫ μ[A] = η[A])
    {N : RightMod A} (h : N.X ⟶ N.X) :
    leftTrace (average h ≫ actElement z N) = leftTrace h := by
  let i : N.X ⟶ N.X ⊗ A :=
    (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A
  let _ := leftDualPairing A
  have hptr : Pivotal.rightPartialTrace A (Aᘁ : C)
      (N.X ◁ (rightMul z ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A) = 𝟙 N.X := by
    calc _ = (ρ_ N.X).inv ≫ N.X ◁ (η_ A (Aᘁ : C) ≫
          (rightMul z ≫ comulRight A (η[A] ≫ Δ[A])) ▷ (Aᘁ : C) ≫
          (α_ A A (Aᘁ : C)).hom ≫ A ◁ evaluationPivotal A ≫ (ρ_ A).hom) ≫ N.act := by
          rw [comulRight_copairing]
          simp only [Pivotal.rightPartialTrace]
          change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ N.X ◁ evaluationPivotal A ≫ _ = _
          calc _ = 𝟙 _ ⊗≫ N.X ◁ η_ A (Aᘁ : C) ⊗≫ N.X ◁ (rightMul z ≫ Δ[A]) ▷ (Aᘁ : C) ⊗≫
                (N.act ▷ (A ⊗ (Aᘁ : C)) ≫ N.X ◁ evaluationPivotal A) ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 N.X := by
        rw [partialTrace_comp_comulRight hsym, hz, N.act_one, Iso.inv_hom_id]
  calc leftTrace (average h ≫ actElement z N)
      = leftTrace (i ≫ (h ▷ A ≫ N.act ≫ actElement z N)) := by
        simp only [average, i, Category.assoc]
    _ = leftTrace ((h ▷ A ≫ N.act ≫ actElement z N) ≫ i) := leftTrace_comp_comm _ _
    _ = rightTrace (h ▷ A ≫
          (N.X ◁ (rightMul z ≫ Δ[A]) ≫ (α_ N.X A A).inv ≫ N.act ▷ A)) := by
        rw [IsSpherical.leftTrace_eq_rightTrace, act_comp_actElement]
        simp only [i, Category.assoc]
        rw [act_comp_copairing]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = rightTrace h := by rw [rightTrace_whiskerRight_comp, hptr, Category.comp_id]
    _ = leftTrace h := (IsSpherical.leftTrace_eq_rightTrace h).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

include k in
/-- The right modules of a separable symmetric Frobenius algebra of a spherical fusion category
have a module trace. -/
theorem exists_moduleTrace_of_symmetric [TensorCat.IsSphericalFusion k C]
    (hsym : FormSymmetric (μ[A] ≫ ε[A])) (hsep : TensorCat.IsSeparableAlgebra A) :
    Nonempty (ModuleTrace k C (RightMod A)) := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_separabilityElement hsep
  obtain ⟨z, hz'⟩ := (formCopairing_counit A).exists_rightMul_comp hσ2
  have hz : (η[A] ≫ Δ[A]) ≫ rightMul z ▷ A ≫ μ[A] = η[A] := by
    rw [← Category.assoc, hz', hσ1]
  have hu := TensorCat.IsFusion.unit_end (k := k) (C := C)
  have hval : ∀ {X : C} (f : X ⟶ X),
      TensorCat.endScalar k (leftTrace f) • 𝟙 (𝟙_ C) = leftTrace f :=
    fun f => TensorCat.endScalar_smul_self k (exists_smul_unit k (leftTrace f))
  let tr : ∀ N : RightMod A, (N ⟶ N) →ₗ[k] k := fun N =>
    { toFun := fun f => TensorCat.endScalar k (leftTrace (f.1 ≫ actElement z N))
      map_add' := fun f g => by
        rw [show (f + g).1 = f.1 + g.1 from rfl, Preadditive.add_comp, leftTrace_add]
        exact TensorCat.endScalar_add hu _ _
      map_smul' := fun r f => by
        rw [show (r • f).1 = r • f.1 from rfl, Linear.smul_comp, leftTrace_smul]
        exact TensorCat.endScalar_smul hu _ _ }
  refine ⟨{
    tr := tr
    tr_comm := fun {N N'} f g => congrArg (TensorCat.endScalar k) ?_
    nondegenerate := fun {N N'} f hf => TensorCat.RightMod.hom_ext ?_
    tr_action := fun X N f => congrArg (TensorCat.endScalar k) ?_ }⟩
  · change leftTrace ((f.1 ≫ g.1) ≫ actElement z N) = leftTrace ((g.1 ≫ f.1) ≫ actElement z N')
    rw [Category.assoc, comp_actElement, ← Category.assoc, leftTrace_comp_comm, ← Category.assoc]
  · refine eq_zero_of_forall_leftTrace k f.1 fun g => ?_
    rw [← leftTrace_average_actElement hsym hz (f.1 ≫ g), ← comp_average]
    have h := hf ⟨average g, average_intertwine g⟩
    change TensorCat.endScalar k (leftTrace ((f.1 ≫ average g) ≫ actElement z N)) = 0 at h
    rw [← hval ((f.1 ≫ average g) ≫ actElement z N), h, zero_smul]
  · let _ := leftDualPairing X
    have hX : actElement z (X ⊙ₗ N) = X ◁ actElement z N := by
      change (ρ_ (X ⊗ N.X)).inv ≫ (X ⊗ N.X) ◁ z ≫ (α_ X N.X A).hom ≫ X ◁ N.act = _
      monoidal
    rw [hX]
    refine (leftTrace_tensor _).trans (congrArg leftTrace ?_)
    exact Pivotal.leftPartialTrace_comp_right X (Xᘁ : C) f.1 (actElement z N)

end DefectTQFT.Walls
