/-
The dimension of a modular category and the Verlinde formula.
-/
import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.PremodularData

/-!
# The dimension of a category in the Verlinde formula

Rowell and Wang define the categorical dimension `dim C` as the sum of the squares of the dimensions
of the simple objects, and divide by it in the Verlinde formula for the fusion multiplicities of a
modular category.  The formula holds for this scalar and for no other one:
`Checks.PremodularDim.eq_premodularDim_iff`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Checks.PremodularDim

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- A scalar `D` is the dimension of a modular category exactly when the fusion multiplicities are
given by the Verlinde formula `D N_{ab}^c = ∑ S_{ax} S_{bx} S_{c*x} / S_{0x}`. -/
theorem eq_premodularDim_iff (hC : IsModular k θ) (D : k) :
    D = premodularDim k θ ↔ ∀ a b c : SimpleClass C,
      D * fusionCoeff k a.out b.out c.out =
        ∑ x : SimpleClass C, sMatrix k θ a x * sMatrix k θ b x *
          sMatrix k θ (SimpleClass.dual k c) x / sMatrix k θ (SimpleClass.unit k C) x := by
  classical
  have h := hC.1.2.isPremodularData k
  have hV (a b c : SimpleClass C) : premodularDim k θ * fusionCoeff k a.out b.out c.out =
      ∑ x : SimpleClass C, sMatrix k θ a x * sMatrix k θ b x *
        sMatrix k θ (SimpleClass.dual k c) x / sMatrix k θ (SimpleClass.unit k C) x := by
    rw [hC.1.premodularDim_eq_sum k, ← ModularData.verlinde (hC.isUnit_det_sMatrix k) h.hdual h.hN1
      h.hfrob h.hcomm h.hS h.hsymm h.hone h.hSdual h.hd h.hddual h.hd1 a b c]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sMatrix_unit_left, h.hsymm x a, h.hsymm x b, h.hsymm x]
  refine ⟨fun hD => hD ▸ hV, fun hD => ?_⟩
  have h1 := (hD _ _ _).trans (hV (SimpleClass.unit k C)
    (SimpleClass.dual k (SimpleClass.unit k C)) (SimpleClass.unit k C)).symm
  rwa [h.hN1, Nat.cast_one, mul_one, mul_one] at h1

end Checks.PremodularDim
