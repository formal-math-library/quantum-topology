import Canon.Lemmas.DefectTQFT.AGS.TwistConjugation
import Canon.Lemmas.TensorCat.GaussSumPositive

/-!
# Twist elements are invertible

The closed twisted Kirby colours of the two signs are inverse to each other in the coend, up to
the dimension of the category: on every object their loops act on a simple summand `j` by
`τ⁺ θ_j⁻¹` and `τ⁻ θ_j`.

## Main results

* `DefectTQFT.twistKirbyElement_mul`: the product of the two elements.
* `DefectTQFT.twistElement_comp_inverse`: the twist element of a loop is invertible.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.Semisimple
  TensorCat AGS MonObj

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C]

/-- The closed simple colours weighted by their dimensions and the powers `ε` of their twists. -/
noncomputable def twistKirbyElement (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (F : CoendAlgebra C) (ε : ℤˣ) : 𝟙_ C ⟶ F.X :=
  ∑ a : TensorCat.SimpleClass C,
    (ribbonScalarDim k θ a.out * twistScalar k θ a.out ^ (ε : ℤ)) •
      (twistedCup θ a.out ≫ F.ι a.out)

/-- The element of the inverse Dehn twist about a loop. -/
noncomputable def twistElementInv (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) {W : C}
    (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : W ⟶ W :=
  ∑ a : TensorCat.SimpleClass C,
    (ribbonScalarDim k θ a.out * (twistScalar k θ a.out)⁻¹) • strandTrace θ a.out (φ a.out)

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) (F : CoendAlgebra C)

section loops

variable {loop : ∀ X : C, F.X ⊗ X ⟶ X}
  (hloop : ∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
    (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom))

omit [HasFiniteBiproducts C] in
include hθ hloop in
/-- The loop of a twisted Kirby element acts on a simple summand by a Gauss sum times the power
`-ε` of the twist. -/
theorem twistKirbyElement_loop (ε : ℤˣ) {X : C}
    (D : Decomposition (fun a : TensorCat.SimpleClass C => a.out) X) :
    invariantOperator (loop X) (twistKirbyElement k θ F ε) =
      ∑ j, (gaussSum k θ ε * twistScalar k θ (D.idx j).out ^ (-(ε : ℤ))) • (D.π j ≫ D.ι j) := by
  classical
  have ha : ∀ a : C, invariantOperator (loop X) (twistedCup θ a ≫ F.ι a) = loopAround θ a X :=
    fun a => (congrArg (invariantOperator (loop X))
      (quantumTrace_eq_twistedCup_comp θ (fun V => F.ι V) a).symm).trans
      (invariantOperator_quantumTrace θ (loop X) (fun V => F.ι V) a
        (matrixOperator_eq _ _ (hloop a X)))
  have hsum : invariantOperator (loop X) (twistKirbyElement k θ F ε) =
      ∑ a : TensorCat.SimpleClass C,
        (ribbonScalarDim k θ a.out * twistScalar k θ a.out ^ (ε : ℤ)) • loopAround θ a.out X := by
    simp only [invariantOperator, twistKirbyElement, sum_whiskerRight,
      MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
      Linear.smul_comp, Linear.comp_smul] at ha ⊢
    exact Finset.sum_congr rfl fun a _ => by rw [ha a.out]
  rw [hsum]
  simp only [loopAround_eq_sum (k := k) hθ.1.2.1 D, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hd := ribbonScalarDim_ne_zero k θ (D.idx j).out
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div, div_eq_iff hd]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h := hθ.1.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix (D.idx j)
    simp only [Units.val_one, zpow_one, zpow_neg]
    calc _ = ∑ a : TensorCat.SimpleClass C,
          twistScalar k θ a.out * ribbonScalarDim k θ a.out * sMatrix k θ a (D.idx j) :=
        Finset.sum_congr rfl fun a _ => by rw [sMatrix_symm k θ a]; ring
      _ = _ := by rw [h]; ring
  · have h := hθ.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix (D.idx j)
    simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_inv]
    calc _ = ∑ a : TensorCat.SimpleClass C,
          (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out * sMatrix k θ a (D.idx j) :=
        Finset.sum_congr rfl fun a _ => by rw [sMatrix_symm k θ a]; ring
      _ = _ := by rw [h]; ring

end loops

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include hθ in
/-- **The two twisted Kirby elements are inverse up to the dimension of the category.** -/
theorem twistKirbyElement_mul (ε : ℤˣ) :
    (λ_ (𝟙_ C)).inv ≫ (twistKirbyElement k θ F ε ⊗ₘ twistKirbyElement k θ F (-ε)) ≫ F.mul =
      premodularDim k θ • F.one := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨loop, -, hloop, -⟩ := exists_loopPairing F
  refine eq_of_loop_eq hθ F hloop fun X => ?_
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) X
  have hphi := isActionFamily_monodromy (C := C) X
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    hphi.one_comp fun V _ => hloop V X]
  let _ : MonObj F.X :=
    { one := F.one
      mul := F.mul
      one_mul := F.one_mul
      mul_one := F.mul_one
      mul_assoc := F.mul_assoc }
  have h := invariantOperator_invariantMul (loop X) (hphi.mul_comp fun V _ => hloop V X)
    (twistKirbyElement k θ F ε) (twistKirbyElement k θ F (-ε))
  rw [twistKirbyElement_loop hθ F hloop _ D, twistKirbyElement_loop hθ F hloop _ D,
    sum_smul_comp_sum_smul] at h
  have hscal : ∀ j, (gaussSum k θ (-ε) * twistScalar k θ (D.idx j).out ^ (-((-ε : ℤˣ) : ℤ))) *
      (gaussSum k θ ε * twistScalar k θ (D.idx j).out ^ (-(ε : ℤ))) = premodularDim k θ := by
    intro j
    have ht := twistScalar_out_ne_zero k θ (D.idx j)
    rw [_root_.mul_mul_mul_comm, ← zpow_add₀ ht]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [mul_comm (gaussSum k θ (-1)), hθ.gaussSum_mul_gaussSum k]
  simp only [hscal, ← Finset.smul_sum, D.total, invariantOperator, invariantMul] at h
  have h' := congrArg (fun m => (λ_ X).hom ≫ m) h
  simp only [Iso.hom_inv_id_assoc, Linear.comp_smul, Category.comp_id] at h'
  exact h'

variable {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

omit [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The inverse twist element is the action of the twisted Kirby element of sign `-1`. -/
theorem invariantOperator_twistKirbyElement_neg_one {act : F.X ⊗ W ⟶ W}
    (hact : ∀ (V : C) [HasRightDual V],
      F.ι V ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ V)) :
    invariantOperator act (twistKirbyElement k θ F (-1)) = twistElementInv k θ φ := by
  simp only [invariantOperator, twistKirbyElement, twistElementInv, strandTrace, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, comp_whiskerRight, Category.assoc, hact, Units.val_neg,
    Units.val_one, zpow_neg, zpow_one]

omit [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The twist element is the action of the twisted Kirby element of sign `1`. -/
theorem invariantOperator_twistKirbyElement_one {act : F.X ⊗ W ⟶ W}
    (hact : ∀ (V : C) [HasRightDual V],
      F.ι V ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ V)) :
    invariantOperator act (twistKirbyElement k θ F 1) = twistElement k θ φ := by
  have hθa : ∀ a : TensorCat.SimpleClass C,
      twistAt θ a.out = twistScalar k θ a.out • 𝟙 a.out := fun a =>
    (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  simp only [invariantOperator, twistKirbyElement, twistElement, kirbyTrace, strandTrace,
    twistFamily, hθa, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
    comp_whiskerRight, Category.assoc, Category.id_comp, hact, Units.val_one, zpow_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dualEval_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul]

include hθ F in
/-- **A twist element is invertible**, with inverse the inverse twist element over the dimension
of the category. -/
theorem twistElement_comp_inverse (hφ : IsActionFamily φ) :
    twistElement k θ φ ≫ twistElementInv k θ φ = premodularDim k θ • 𝟙 W ∧
      twistElementInv k θ φ ≫ twistElement k θ φ = premodularDim k θ • 𝟙 W := by
  obtain ⟨act, hact⟩ := exists_action_of_natural F φ hφ.natural
  let _ : MonObj F.X :=
    { one := F.one
      mul := F.mul
      one_mul := F.one_mul
      mul_one := F.mul_one
      mul_assoc := F.mul_assoc }
  have key : ∀ ε : ℤˣ, invariantOperator act (twistKirbyElement k θ F (-ε)) ≫
      invariantOperator act (twistKirbyElement k θ F ε) = premodularDim k θ • 𝟙 W := fun ε => by
    rw [← invariantOperator_invariantMul act (hφ.mul_comp hact)]
    have h := twistKirbyElement_mul hθ F ε
    simp only [invariantMul, invariantOperator]
    erw [h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hφ.one_comp hact,
      Linear.comp_smul, Iso.inv_hom_id]
  constructor
  · simpa only [neg_neg, invariantOperator_twistKirbyElement_one F hact,
      invariantOperator_twistKirbyElement_neg_one F hact] using key (-1)
  · simpa only [invariantOperator_twistKirbyElement_one F hact,
      invariantOperator_twistKirbyElement_neg_one F hact] using key 1

end DefectTQFT
