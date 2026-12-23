/-
The anomaly of a modular category is non-zero.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.GaussSum
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.RibbonFusion

/-!
# The Gauss sums and the anomaly of a modular category

For a modular category whose simple objects have only scalar endomorphisms, over any field, the
dimension is the product of the two Gauss sums and the anomaly `D / Δ` is non-zero.

## Main results

* `SkeinStructure.GraphBasis.gaussSum_neg_one_eq`
* `SkeinStructure.GraphBasis.premodularDim_eq_gaussSum_mul`
* `SkeinStructure.GraphBasis.anomaly_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Canon

namespace SkeinStructure.GraphBasis

universe w v u

section Other

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]

/-- The Gauss sum of the sign `-1` of the twist is that of the category. -/
theorem gaussSum_neg_one_eq [Fintype (Canon.SimpleClass C)] :
    TensorCat.gaussSum k (TensorCat.otherTwist C) (-1) = gaussSumInv k C := by
  classical
  let _ : Fintype (TensorCat.SimpleClass C) :=
    Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  rw [TensorCat.gaussSum, if_pos (TensorCat.isModular_of_otherModular k).1,
    TensorCat.gaussSumAux, finsum_eq_sum_of_fintype, ← ReshetikhinTuraev.gaussSumInv_eq_other
      (θ := TensorCat.otherTwist C) (V := fun a : TensorCat.SimpleClass C => a.out)
      (fun _ => rfl) (fun _ => rfl) TensorCat.otherSimpleClassEquiv.symm
      (fun _ => ⟨Iso.refl _⟩), ReshetikhinTuraev.braidClosureValue.gaussSumInv]
  simp

/-- The dimension of the twist is the product of the two Gauss sums. -/
theorem premodularDim_eq_gaussSum_mul [Fintype (Canon.SimpleClass C)] :
    TensorCat.premodularDim k (TensorCat.otherTwist C) = Canon.gaussSum k C * gaussSumInv k C := by
  have h := TensorCat.otherSphericalDim_eq k (TensorCat.isRibbon_otherTwist C)
    (TensorCat.isModular_of_otherModular k).1
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
  rw [gaussSum_mul_gaussSumInv IsModularCategory.isUnit_sMatrix]
  exact h.symm

end Other

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The anomaly `D / Δ` of a modular category is non-zero. -/
theorem anomaly_ne_zero (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    D / TensorCat.gaussSum k θ (-1) ≠ 0 := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  rw [← htw, premodularDim_eq_gaussSum_mul] at hD
  rw [← htw, gaussSum_neg_one_eq]
  have hp := Canon.gaussSum_ne_zero (k := k) (C := C) Canon.IsModularCategory.isUnit_sMatrix
  have hm := Canon.gaussSumInv_ne_zero (k := k) (C := C) Canon.IsModularCategory.isUnit_sMatrix
  refine div_ne_zero (fun h0 => mul_ne_zero hp hm ?_) hm
  rw [← hD, h0, sq, zero_mul]

end SkeinStructure.GraphBasis

end
