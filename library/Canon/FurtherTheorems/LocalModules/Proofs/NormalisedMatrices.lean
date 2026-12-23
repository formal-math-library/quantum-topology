import Canon.FurtherTheorems.LocalModules.Proofs.Intertwining
import Canon.FurtherTheorems.LocalModules.Proofs.ModularRelations

/-!
# The normalised modular data of a category and of its local modules

* `FurtherTheorems.Condensation.normalised_twistIso`: if the matrices `S / D` and `T / ζ` of a modular
  tensor category satisfy the relations of the modular group, then so do those of the category of
  local modules for `D / d(A)` and `ζ`, and the maps between the two Grothendieck rings commute with
  them.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherTheorems.Condensation

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)]
  [IsFusion k (LocalMod A)]

/-- **The maps between the Grothendieck rings commute with the normalised modular data.**  Let the
matrices `s = S / D` and `t = T / ζ` of a modular tensor category satisfy the relations of the
modular group.  Then so do those of the category of local modules for `D / d(A)` and `ζ`; and `s`
and `t` commute with `G`, the multiplicities of the simple objects in the simple local modules, and
with `F`, those of the simple local modules in the free modules. -/
theorem normalised_twistIso (hC : IsModularTensorCategory k θ) (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] {D ζ : k}
    {G : Matrix (SimpleClass C) (SimpleClass (LocalMod A)) k}
    {F : Matrix (SimpleClass (LocalMod A)) (SimpleClass C) k}
    (hG : ∀ V N, G V N = Module.finrank k (V.out ⟶ N.out.X))
    (hF : ∀ N V, F N V =
      Module.finrank k ((LocalMod.toRightMod A).obj N.out ⟶ RightMod.free A V.out))
    (h3 : ((D⁻¹ • dualSMatrix k θ) * (ζ⁻¹ • twistMatrix k θ)) ^ 3 = (D⁻¹ • dualSMatrix k θ) ^ 2)
    (h4 : (D⁻¹ • dualSMatrix k θ) ^ 4 = 1) :
    letI ϑ := LocalMod.twistIso (A := A) hC.1.2.1 hθA
    letI sA := (D / ribbonScalarDim k θ A)⁻¹ • dualSMatrix k ϑ
    letI tA := ζ⁻¹ • twistMatrix k ϑ
    ((sA * tA) ^ 3 = sA ^ 2 ∧ sA ^ 4 = 1) ∧
      (D⁻¹ • dualSMatrix k θ) * G = G * sA ∧ (ζ⁻¹ • twistMatrix k θ) * G = G * tA ∧
      F * (D⁻¹ • dualSMatrix k θ) = sA * F ∧ F * (ζ⁻¹ • twistMatrix k θ) = tA * F := by
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have hs : D⁻¹ • dualSMatrix k θ ≠ 0 := fun h => by simp [h] at h4
  have ht : ζ⁻¹ • twistMatrix k θ ≠ 0 := fun h => by
    rw [h, mul_zero, zero_pow three_ne_zero, eq_comm, sq] at h3
    simp [pow_succ, h3] at h4
  have hD : D ≠ 0 := fun h => hs (by simp [h])
  have hζ : ζ ≠ 0 := fun h => ht (by simp [h])
  refine ⟨(relations_twistIso_iff k hC hA hθA hD hζ).1 ⟨h3, h4⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, inv_div, smul_smul, dualSMatrix_mul_eq hC hA hθA hG]
    rw [div_eq_inv_mul]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, twistMatrix_mul_eq hC.1.2.1 hθA hG]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, inv_div, smul_smul, mul_dualSMatrix_eq hC hA hθA hF]
    rw [div_eq_inv_mul]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, mul_twistMatrix_eq hA hC.1.2.1 hθA hF]

end FurtherTheorems.Condensation
