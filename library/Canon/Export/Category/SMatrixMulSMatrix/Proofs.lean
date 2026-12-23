import Canon.Export.Category.SMatrixMulSMatrix.Statements
import Canon.Lemmas.Export.Category.SplitSMatrix
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# S-matrix columns and fusion rules: proof

Proof of `Export.sMatrix_mul_sMatrix`.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Products of two entries in a column of the S-matrix expand by the fusion rules, and a column
divided by a non-zero dimension extends to a ring homomorphism of the fusion ring.

Route: Bakalov–Kirillov, Theorem 3.1.12: the multiplicativity of the double-braiding trace with a
fixed simple object is `TensorCat.sPairing_tensor_comp_ribbonDim`, its additivity over the simple
classes is `Export.endScalar_sPairing_eq_sum_of_split`, the symmetry is `TensorCat.sMatrix_symm`;
the ring homomorphism is built from the multiplicity maps of the Grothendieck ring
(`Export.exists_grothendieckRingHom_column`). -/
theorem sMatrix_mul_sMatrix_proved (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → CategoryTheory.IsSimpleObject k X)
    (r s t : TensorCat.SimpleClass C) :
    TensorCat.sMatrix k θ r t * TensorCat.sMatrix k θ s t =
        TensorCat.ribbonScalarDim k θ t.out *
          ∑ᶠ i : TensorCat.SimpleClass C, (TensorCat.fusionCoeff k r.out s.out i.out : k) *
            TensorCat.sMatrix k θ i t ∧
      (TensorCat.ribbonScalarDim k θ t.out ≠ 0 →
        ∃ φ : TensorCat.GrothendieckRing C →+* k, ∀ i : TensorCat.SimpleClass C,
          φ (TensorCat.GrothendieckRing.mk i.out) =
            TensorCat.sMatrix k θ i t / TensorCat.ribbonScalarDim k θ t.out) := by
  have := hθ.1
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hs : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    ⟨_, (TensorCat.endScalar_smul_id_eq (hsplit X hX) f).symm⟩
  refine ⟨?_, fun ht => ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    exact sMatrix_mul_sMatrix_column k hθ.2.1 hs r s t
  · obtain ⟨φ, hφ⟩ := exists_grothendieckRingHom_column k hθ.2.1 hs t ht
    exact ⟨φ, fun i => by rw [hφ, TensorCat.sMatrix_symm k θ i t]; rfl⟩

end Export
