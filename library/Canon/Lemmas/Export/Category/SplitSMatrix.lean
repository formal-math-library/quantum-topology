import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Semisimple.SplitProj
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Algebra.BigOperators.Field

/-!
# Columns of the S-matrix over a field with split simple objects

Let `C` be a braided fusion category over a field `k` with a twist `θ`, and assume that every
endomorphism of a simple object is a scalar.  Then the products of two entries in one column of
the S-matrix expand by the fusion multiplicities, and a column divided by a non-zero dimension
takes the value one at the unit class and is multiplicative.

The field need not be algebraically closed.  This refines the results of
`Canon.Lemmas.TensorCat.Premodular`, which are stated over an algebraically closed field.

## Main results

* `Export.sMatrix_mul_sMatrix_column`: the product formula for a column.
* `Export.sMatrix_column_div_dim_unit`, `Export.sMatrix_column_div_dim_mul`: the normalised
  column is a character of the fusion rules.
* `Export.exists_grothendieckRingHom_column`: it extends to a ring homomorphism on the
  Grothendieck ring.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory TensorCat

universe w v u

namespace Export

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- When the simple objects are split, the trace of the double braiding is additive in the
second object over the classes of simple objects. -/
theorem endScalar_sPairing_eq_sum_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (V A : C) :
    endScalar k (sPairing θ V A) =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * endScalar k (sPairing θ V w.out) := by
  classical
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  let τ : ∀ A : C, (A ⟶ A) → k := fun A f =>
    endScalar k (ribbonTrace θ (((β_ V A).hom ≫ (β_ A V).hom) ≫ V ◁ f))
  have h := D.cyclic_id_eq_sum_finrank_smul SimpleClass.homOrthogonal_out
    (fun w f => hsplit w.out inferInstance f) (fun w => id_nonzero w.out) τ
    (fun B => by simp [τ, ribbonTrace_zero, endScalar_zero])
    (fun B f g => by
      simp only [τ, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, ribbonTrace_add,
        endScalar_add hU])
    (fun B B' f g => by
      have hn : ((β_ V B).hom ≫ (β_ B V).hom) ≫ V ◁ f =
          V ◁ f ≫ (β_ V B').hom ≫ (β_ B' V).hom := by
        rw [Category.assoc, ← BraidedCategory.braiding_naturality_left,
          ← BraidedCategory.braiding_naturality_right_assoc]
      simp only [τ, MonoidalCategory.whiskerLeft_comp]
      rw [← Category.assoc, hn, Category.assoc, ribbonTrace_comm]
      simp only [Category.assoc])
  simpa [τ, sPairing, nsmul_eq_mul] using h

/-- Products of two entries in one column of the S-matrix expand by the fusion multiplicities,
over any field over which the simple objects are split. -/
theorem sMatrix_mul_sMatrix_column (hθ : IsTwist θ)
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (r s t : SimpleClass C) :
    sMatrix k θ r t * sMatrix k θ s t = ribbonScalarDim k θ t.out *
      ∑ i : SimpleClass C, (fusionCoeff k r.out s.out i.out : k) * sMatrix k θ i t := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 := congrArg (endScalar k) (sPairing_tensor_comp_ribbonDim (k := k) hθ t.out
    (hsplit t.out inferInstance) r.out s.out)
  rw [endScalar_comp hU, endScalar_comp hU,
    endScalar_sPairing_eq_sum_of_split k hsplit t.out] at h1
  simp only [fun i => sMatrix_symm k θ i t]
  rw [mul_comm (ribbonScalarDim k θ t.out)]
  exact h1.symm

omit [Fintype (SimpleClass C)] in
/-- A column divided by its non-zero dimension takes the value one at the unit class. -/
theorem sMatrix_column_div_dim_unit (t : SimpleClass C) (ht : ribbonScalarDim k θ t.out ≠ 0) :
    sMatrix k θ (SimpleClass.unit k C) t / ribbonScalarDim k θ t.out = 1 := by
  rw [sMatrix_unit_left, div_self ht]

/-- A column divided by its non-zero dimension is multiplicative for the fusion rules. -/
theorem sMatrix_column_div_dim_mul (hθ : IsTwist θ)
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (r s t : SimpleClass C)
    (ht : ribbonScalarDim k θ t.out ≠ 0) :
    sMatrix k θ r t / ribbonScalarDim k θ t.out * (sMatrix k θ s t / ribbonScalarDim k θ t.out) =
      ∑ i : SimpleClass C,
        (fusionCoeff k r.out s.out i.out : k) * (sMatrix k θ i t / ribbonScalarDim k θ t.out) := by
  rw [div_mul_div_comm, sMatrix_mul_sMatrix_column k hθ hsplit, mul_div_mul_left _ _ ht,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

/-- A column divided by its non-zero dimension extends to a ring homomorphism from the
Grothendieck ring to the field, with value the normalised double-braiding trace on every
object. -/
theorem exists_grothendieckRingHom_column (hθ : IsTwist θ)
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (t : SimpleClass C)
    (ht : ribbonScalarDim k θ t.out ≠ 0) :
    ∃ φ : GrothendieckRing C →+* k, ∀ A : C, φ (GrothendieckRing.mk A) =
      endScalar k (sPairing θ t.out A) / ribbonScalarDim k θ t.out := by
  classical
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  choose m hm using fun w : SimpleClass C =>
    GrothendieckRing.exists_addMonoidHom_finrank_hom k w.out
  let F : GrothendieckRing C →+ k := ∑ w : SimpleClass C,
    (AddMonoidHom.mulRight (endScalar k (sPairing θ t.out w.out) / ribbonScalarDim k θ t.out)).comp
      ((Int.castAddHom k).comp (m w))
  have hF : ∀ A : C, F (GrothendieckRing.mk A) =
      endScalar k (sPairing θ t.out A) / ribbonScalarDim k θ t.out := fun A => by
    rw [endScalar_sPairing_eq_sum_of_split k hsplit t.out A, Finset.sum_div]
    simp [F, hm, mul_div_assoc]
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using GrothendieckRing.induction_on with
    | h_mk A =>
      induction y using GrothendieckRing.induction_on with
      | h_mk B =>
        have h1 := congrArg (endScalar k) (sPairing_tensor_comp_ribbonDim (k := k) hθ t.out
          (hsplit t.out inferInstance) A B)
        rw [endScalar_comp hU, endScalar_comp hU] at h1
        rw [← GrothendieckRing.mk_tensor, hF, hF, hF, div_mul_div_comm, ← h1]
        exact (mul_div_mul_right _ _ ht).symm
      | h_add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
      | h_neg y hy => rw [mul_neg, map_neg, map_neg, hy, mul_neg]
    | h_add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
    | h_neg x hx => rw [neg_mul, map_neg, map_neg, hx, neg_mul]
  have hone : F 1 = 1 := by
    have := IsFusion.simple_unit k C
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
    rw [← GrothendieckRing.mk_unit, GrothendieckRing.mk_eq_of_iso e.symm, hF,
      show SimpleClass.mk (𝟙_ C) = SimpleClass.unit k C from rfl,
      endScalar_sPairing_out_unit_out k θ t]
    exact div_self ht
  exact ⟨{ F with map_one' := hone, map_mul' := hmul }, hF⟩

end Export
