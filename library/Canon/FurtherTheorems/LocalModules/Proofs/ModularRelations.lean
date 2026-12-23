import Canon.Lemmas.TensorCat.ModularRep
import Canon.FurtherTheorems.LocalModules.Proofs.ChargeLemmas

/-!
# The relations of the modular group for the category of local modules

Let `S'` be the matrix `TensorCat.dualSMatrix` and `T` the diagonal matrix of the twists of a
modular category.

* `FurtherTheorems.Condensation.relations_iff`: the matrices `S' / D` and `T / ζ` satisfy
  `(s t)³ = s²` and `s⁴ = 1` if and only if `D ζ³` is the Gauss sum and `D⁴` the square of the
  dimension of the category.
* `FurtherTheorems.Condensation.relations_twistIso_iff`: they hold for `D` and `ζ` if and only if they
  hold in the category of local modules over `A` for `D / d(A)` and `ζ`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherTheorems.Condensation

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The normalised modular data `S' / D` and `T / ζ` of a modular category satisfy the relations
of the modular group if and only if `D ζ³` is its Gauss sum and `D⁴` the square of its
dimension. -/
theorem relations_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {D ζ : k} (hD : D ≠ 0) (hζ : ζ ≠ 0) :
    ((D⁻¹ • dualSMatrix k θ) * (ζ⁻¹ • twistMatrix k θ)) ^ 3 = (D⁻¹ • dualSMatrix k θ) ^ 2 ∧
        (D⁻¹ • dualSMatrix k θ) ^ 4 = 1 ↔
      gaussSum k θ 1 = D * ζ ^ 3 ∧ premodularDim k θ ^ 2 = D ^ 4 := by
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have h2 : dualSMatrix k θ ^ 2 ≠ 0 := ((h.isUnit_dualSMatrix k).pow 2).ne_zero
  refine and_congr ?_ ?_
  · rw [smul_mul_smul_comm, smul_pow, smul_pow, h.dualSMatrix_mul_twistMatrix_pow_three k,
      smul_smul, smul_left_injective k h2 |>.eq_iff]
    field_simp
  · rw [smul_pow, h.dualSMatrix_pow_four k, smul_smul,
      ← one_smul k (1 : Matrix (SimpleClass C) (SimpleClass C) k), smul_smul, mul_one,
      smul_left_injective k (one_ne_zero (α := Matrix (SimpleClass C) (SimpleClass C) k)) |>.eq_iff]
    field_simp

variable [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {A : C} [MonObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)]

/-- The matrices `S' / D` and `T / ζ` of a modular tensor category satisfy the relations of the
modular group if and only if those of the category of local modules do for `D / d(A)` and `ζ`. -/
theorem relations_twistIso_iff (hC : IsModularTensorCategory k θ) (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] {D ζ : k}
    (hD : D ≠ 0) (hζ : ζ ≠ 0) :
    letI ϑ := LocalMod.twistIso (A := A) hC.1.2.1 hθA
    letI D' := D / ribbonScalarDim k θ A
    ((D⁻¹ • dualSMatrix k θ) * (ζ⁻¹ • twistMatrix k θ)) ^ 3 = (D⁻¹ • dualSMatrix k θ) ^ 2 ∧
        (D⁻¹ • dualSMatrix k θ) ^ 4 = 1 ↔
      ((D'⁻¹ • dualSMatrix k ϑ) * (ζ⁻¹ • twistMatrix k ϑ)) ^ 3 = (D'⁻¹ • dualSMatrix k ϑ) ^ 2 ∧
        (D'⁻¹ • dualSMatrix k ϑ) ^ 4 = 1 := by
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hd := hA.ribbonScalarDim_ne_zero (θ := θ) hθA
  rw [relations_iff k (hC.isModular k) hD hζ, relations_iff k
    ((LocalMod.isModularTensorCategory_twistIso k hM hA hC.1.2 hθA).isModular k)
    (div_ne_zero hD hd) hζ, LocalMod.gaussSum_twistIso k hM hA hC.1.2 (hC.isModular k) hθA,
    LocalMod.premodularDim_twistIso k hM hA hC.1.2 hθA]
  refine and_congr ?_ ?_ <;> field_simp

end FurtherTheorems.Condensation
