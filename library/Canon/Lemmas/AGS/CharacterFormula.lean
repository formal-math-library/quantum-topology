import Canon.AGS.ModuliAlgebra
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry

/-!
# The projections of a monodromy as combinations of quantum characters

In a fusion category the projections of a monodromy `M` with the factors `κ` are the combinations
`χ^a = N d(a) ∑_b S_{a b} c^{b̄}` of its quantum characters `c^b = κ_b tr_q(M^b)`, where
`N² ∑ d² = 1` and `S = N s`.

## Main results

* `DefectTQFT.characterProjection_eq_sum_quantumCharacter`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat AGS

namespace DefectTQFT

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [IsFusion k C] {A : C}

/-- **The projections are `χ^a = N d(a) ∑_b S_{a b} c^{b̄}`**, with the quantum characters `c` of
the monodromy, `N² ∑ d² = 1` and `S = N s`. -/
theorem characterProjection_eq_sum_quantumCharacter [Fintype (TensorCat.SimpleClass C)]
    (κ : 𝟭 C ≅ 𝟭 C) (M : Monodromy A) {N : k}
    (hN : N ^ 2 * premodularDim k (κ ≪≫ κ).symm = 1) (a : TensorCat.SimpleClass C) :
    characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1 M) a =
      (N * ribbonScalarDim k (κ ≪≫ κ).symm a.out) • ∑ b : TensorCat.SimpleClass C,
        (N * sMatrix k (κ ≪≫ κ).symm a b) • quantumCharacter κ M (SimpleClass.dual k b).out := by
  have e (b : TensorCat.SimpleClass C) :
      endScalar k (sPairing (κ ≪≫ κ).symm a.out ((b.out)ᘁ : C)) =
        sMatrix k (κ ≪≫ κ).symm a (SimpleClass.dual k b) := by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso k b ((b.out)ᘁ : C)
    rw [sPairing_congr _ (Iso.refl _) j.symm]
    rfl
  rw [characterProjection, finsum_eq_sum_of_fintype, ← eq_inv_of_mul_eq_one_left hN,
    ← Equiv.sum_comp (Function.Involutive.toPerm _ (SimpleClass.dual_dual k))]
  simp only [e, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (_ * (_ * sMatrix k _ a (SimpleClass.dual k (SimpleClass.dual k b)))) •
    quantumCharacter κ M (SimpleClass.dual k b).out = _
  rw [SimpleClass.dual_dual]
  congr 1
  ring

end DefectTQFT
