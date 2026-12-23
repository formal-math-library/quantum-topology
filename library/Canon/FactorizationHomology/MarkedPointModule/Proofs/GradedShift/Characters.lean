/-
The coend algebra of the graded vector spaces.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Graded
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.Evaluation
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendSpan

/-!
# The coend algebra of the graded vector spaces

The coend algebra of the graded vector spaces is the algebra of Laurent polynomials: it is spanned
by the matrix units of the lines, and these multiply as the integers add.

* `GradedShift.matrixUnit F n`: the matrix unit of the line in degree `n`.
* `GradedShift.mul_matrixUnit`: the product of two of them.
* `GradedShift.linearMap_ext_matrixUnit`: they span the coend algebra.
* `GradedShift.exists_character`: a map to an algebra whose vectors of degree `0` are the scalars
  is a character of the integers.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct FurtherNotions.ModuliAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] gradedBraided

/-- The line in degree `n`. -/
abbrev line (n : ℤ) : Graded :=
  inDegree n ℂ

instance (n : ℤ) : HasRightDual (line n) :=
  haveI : Module.Finite ℂ (line n).obj.V := inferInstanceAs (Module.Finite ℂ ℂ)
  standardDual (line n)

/-- The vector `1` of the line. -/
def lineVector (n : ℤ) : (line n).obj.V :=
  (1 : ℂ)

/-- The dual of the vector `1` of the line. -/
def lineForm (n : ℤ) : ((line n)ᘁ : Graded).obj.V :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

theorem lineForm_mem_weight (n : ℤ) : lineForm n ∈ ((line n)ᘁ : Graded).obj.weight (-n) :=
  fun _ hm _ hv => eq_zero_of_mem_weight_inDegree (fun h => hm (h.trans (neg_neg n).symm)) hv

/-- The evaluation, as a linear form. -/
def pairing (V : Graded) [HasRightDual V] : (Vᘁ : Graded).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] ℂ :=
  lin (ε_ V (Vᘁ))

theorem eq_smul_lineForm {n : ℤ} (ξ : ((line n)ᘁ : Graded).obj.V) :
    ξ = pairing (line n) (ξ ⊗ₜ[ℂ] lineVector n) • lineForm n :=
  LinearMap.ext_ring (mul_one (show ℂ from (show ℂ →ₗ[ℂ] ℂ from ξ) 1)).symm

variable (F : BraidedCategory.CoendAlgebra Graded)

/-- The matrix coefficients of an object, as a linear map. -/
def coefficients (V : Graded) [HasRightDual V] :
    (Vᘁ : Graded).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] F.X.obj.V :=
  lin (F.ι V)

/-- The matrix unit of the line in degree `n`, in the coend algebra. -/
def matrixUnit (n : ℤ) : F.X.obj.V :=
  coefficients F (line n) (lineForm n ⊗ₜ[ℂ] lineVector n)

/-- On a vector of degree `n`, the matrix coefficients are those of the line in degree `n`. -/
theorem coefficients_tmul (V : Graded) [HasRightDual V] {n : ℤ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight n) (ξ : (Vᘁ : Graded).obj.V) :
    coefficients F V (ξ ⊗ₜ[ℂ] v) = pairing V (ξ ⊗ₜ[ℂ] v) • matrixUnit F n := by
  let f : line n ⟶ V := outOfDegree (LinearMap.toSpanSingleton ℂ V.obj.V v)
    fun c => Submodule.smul_mem _ _ hv
  have hf : lin f (lineVector n) = v := one_smul ℂ v
  have h1 : coefficients F (line n) (lin (fᘁ) ξ ⊗ₜ[ℂ] lineVector n) =
      coefficients F V (ξ ⊗ₜ[ℂ] lin f (lineVector n)) :=
    LinearMap.congr_fun (congrArg lin (F.dinatural (line n) V f))
      (ξ ⊗ₜ[ℂ] lineVector n : (Vᘁ : Graded).obj.V ⊗[ℂ] (line n).obj.V)
  have h2 : pairing (line n) (lin (fᘁ) ξ ⊗ₜ[ℂ] lineVector n) =
      pairing V (ξ ⊗ₜ[ℂ] lin f (lineVector n)) :=
    LinearMap.congr_fun (congrArg lin (rightAdjointMate_comp_evaluation f))
      (ξ ⊗ₜ[ℂ] lineVector n : (Vᘁ : Graded).obj.V ⊗[ℂ] (line n).obj.V)
  rw [← hf, ← h1, ← h2]
  conv_lhs => rw [eq_smul_lineForm (lin (fᘁ) ξ), ← TensorProduct.smul_tmul', map_smul]
  rfl

/-- On an object in degree `n`, the matrix coefficients are those of the line in degree `n`. -/
theorem coefficients_apply (V : Graded) [HasRightDual V] {n : ℤ} (hV : V.obj.weight n = ⊤)
    (t : (Vᘁ : Graded).obj.V ⊗[ℂ] V.obj.V) :
    coefficients F V t = pairing V t • matrixUnit F n :=
  LinearMap.congr_fun (f := coefficients F V) (g := (pairing V).smulRight (matrixUnit F n))
    (TensorProduct.ext' fun ξ _ => coefficients_tmul F V (hV.ge Submodule.mem_top) ξ) t

theorem matrixUnit_zero : matrixUnit F 0 = lin F.one (1 : ℂ) := by
  have h1 : (λ_ (𝟙_ Graded)).inv ≫ ε_ (𝟙_ Graded) (𝟙_ Graded) = 𝟙 _ := by
    rw [show ε_ (𝟙_ Graded) (𝟙_ Graded) = (ρ_ _).hom from rfl, ← unitors_equal, Iso.inv_hom_id]
  have h2 : pairing (𝟙_ Graded) (lin (λ_ (𝟙_ Graded)).inv (1 : ℂ)) = 1 :=
    LinearMap.congr_fun (congrArg lin h1) (1 : ℂ)
  have h3 := coefficients_apply F (𝟙_ Graded) (singleDegree_self ℂ ℂ 0)
    (lin (λ_ (𝟙_ Graded)).inv (1 : ℂ))
  rw [h2, one_smul] at h3
  rw [← h3, F.one_eq]
  rfl

/-- The matrix units of the lines multiply as the integers add. -/
theorem mul_matrixUnit (m n : ℤ) :
    lin F.mul (matrixUnit F m ⊗ₜ[ℂ] matrixUnit F n) = matrixUnit F (m + n) := by
  let _ : HasRightDual (line m ⊗ line n) := hasRightDualTensor
  have hV : (line m ⊗ line n).obj.weight (m + n) = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    refine TensorProduct.induction_on (motive := fun t => t ∈ (line m ⊗ line n).obj.weight (m + n))
      t (Submodule.zero_mem _) (fun v w => ?_) fun v w hv hw => Submodule.add_mem _ hv hw
    exact Submodule.tmul_mem_tensorGrading (mem_weight_inDegree v) (mem_weight_inDegree w)
  let u : (((line m)ᘁ : Graded).obj.V ⊗[ℂ] (line m).obj.V) ⊗[ℂ]
      (((line n)ᘁ : Graded).obj.V ⊗[ℂ] (line n).obj.V) :=
    (lineForm m ⊗ₜ[ℂ] lineVector m) ⊗ₜ[ℂ] (lineForm n ⊗ₜ[ℂ] lineVector n)
  have h1 := LinearMap.congr_fun (congrArg lin (F.mul_ι (line m) (line n))) u
  have h2 := coefficients_apply F _ hV
    (lin (BraidedCategory.coendBraid (line m)ᘁ (line m) (line n)ᘁ (line n)) u)
  have h3 : pairing (line m ⊗ line n)
      (lin (BraidedCategory.coendBraid (line m)ᘁ (line m) (line n)ᘁ (line n)) u) = 1 :=
    (LinearMap.congr_fun (congrArg lin ((BraidedCategory.coendBraid_comp _).trans
      (BraidedCategory.rightEvaluation_mul (line m) (line n)).symm)) u).trans (one_smul ℂ (1 : ℂ))
  rw [h3, one_smul] at h2
  exact h1.trans h2

variable {F} in
/-- Linear maps that agree on the matrix units of the lines are equal. -/
theorem linearMap_ext_matrixUnit {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : F.X.obj.V →ₗ[ℂ] M} (h : ∀ n, f (matrixUnit F n) = g (matrixUnit F n)) : f = g := by
  refine linearMap_ext_legs fun V _ t => LinearMap.congr_fun (f := f ∘ₗ coefficients F V)
    (g := g ∘ₗ coefficients F V) (TensorProduct.ext (LinearMap.ext fun ξ =>
      V.obj.linearMap_ext fun n v hv => ?_)) t
  change f (coefficients F V (ξ ⊗ₜ[ℂ] v)) = g (coefficients F V (ξ ⊗ₜ[ℂ] v))
  rw [coefficients_tmul F V hv, map_smul, map_smul, h]

theorem matrixUnit_mem_weight (n : ℤ) : matrixUnit F n ∈ F.X.obj.weight 0 := by
  refine (F.ι (line n)).hom.2.2 0 _ ?_
  have := Submodule.tmul_mem_tensorGrading (lineForm_mem_weight n)
    (mem_weight_inDegree (lineVector n))
  rwa [neg_add_cancel] at this

variable {F} in
/-- A map of algebras from the coend algebra to an algebra whose vectors of degree `0` are the
scalars is a character of the integers. -/
theorem exists_character {B : Mon Graded} (φ : F.toMon ⟶ B)
    (hB : ∀ b ∈ B.X.obj.weight 0, ∃ z : ℂ, b = z • (1 : Carrier B.X)) (h1 : (1 : Carrier B.X) ≠ 0) :
    ∃ χ : Multiplicative ℤ →* ℂ,
      ∀ n, lin φ.hom (matrixUnit F n) = χ (Multiplicative.ofAdd n) • (1 : Carrier B.X) := by
  choose χ hχ using fun n => hB _ (φ.hom.hom.2.2 0 _ (matrixUnit_mem_weight F n))
  have hinj : Function.Injective fun z : ℂ => z • (1 : Carrier B.X) := smul_left_injective ℂ h1
  refine ⟨⟨⟨fun n => χ n.toAdd, hinj ?_⟩, fun m n => hinj ?_⟩, hχ⟩
  · refine (hχ 0).symm.trans ?_
    rw [matrixUnit_zero]
    exact (LinearMap.congr_fun (congrArg lin (IsMonHom.one_hom φ.hom)) (1 : ℂ)).trans
      (one_smul ℂ _).symm
  · refine (hχ (m.toAdd + n.toAdd)).symm.trans ?_
    rw [← mul_matrixUnit]
    refine (LinearMap.congr_fun (congrArg lin (IsMonHom.mul_hom φ.hom))
      (matrixUnit F m.toAdd ⊗ₜ[ℂ] matrixUnit F n.toAdd : F.X.obj.V ⊗[ℂ] F.X.obj.V)).trans ?_
    have key : ∀ a b : Carrier B.X, a = χ m.toAdd • 1 → b = χ n.toAdd • 1 →
        a * b = (χ m.toAdd * χ n.toAdd) • 1 := by
      rintro _ _ rfl rfl
      rw [smul_mul_smul_comm, one_mul]
    exact key _ _ (hχ m.toAdd) (hχ n.toAdd)

end FactorizationHomology.GradedShift
