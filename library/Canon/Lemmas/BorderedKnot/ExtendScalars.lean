/-
Extension of scalars of a bigraded complex as a tensor product.
-/
import Canon.BorderedKnot.UVComplex
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Extension of scalars of bigraded complexes

The complex over `F[U, V] / (U V)` that `BorderedKnot.BigradedVComplex.extendScalars` makes of a
complex over `F[V]` is the tensor product with `F[U, V] / (U V)` over `F[V]`, with the base change
of the differential.

## Main result

* `BorderedKnot.BigradedVComplex.exists_baseChange_equiv_extendScalars`
-/

namespace BorderedKnot

open scoped TensorProduct

/-- **Extension of scalars is the tensor product.**  The module `F[U, V] / (U V) ⊗ C` over `F[V]`
is the free module beneath `C.extendScalars`, on the same basis, and the base change of the
differential of `C` is its differential. -/
theorem BigradedVComplex.exists_baseChange_equiv_extendScalars (C : BigradedVComplex 1)
    [Algebra (Polynomial (ZMod 2)) UVRing]
    (hV : algebraMap (Polynomial (ZMod 2)) UVRing = UVRing.ofV) :
    ∃ e : UVRing ⊗[Polynomial (ZMod 2)] (C.Gen →₀ Polynomial (ZMod 2)) ≃ₗ[UVRing]
        C.extendScalars.Gen →₀ UVRing,
      (∀ g : C.Gen, e (1 ⊗ₜ Finsupp.single g 1) = Finsupp.single g 1) ∧
      ∀ x, e ((Finsupp.linearCombination (Polynomial (ZMod 2)) fun g =>
          ∑ h : C.Gen, Finsupp.single h (C.coefficient g h)).baseChange UVRing x) =
        C.extendScalars.differential (e x) := by
  let b := (Finsupp.basisSingleOne (R := Polynomial (ZMod 2)) (ι := C.Gen)).baseChange UVRing
  let d : (C.Gen →₀ Polynomial (ZMod 2)) →ₗ[Polynomial (ZMod 2)] C.Gen →₀ Polynomial (ZMod 2) :=
    Finsupp.linearCombination _ fun g => ∑ h : C.Gen, Finsupp.single h (C.coefficient g h)
  have hb (g : C.Gen) : b g = 1 ⊗ₜ Finsupp.single g 1 := by simp [b]
  refine ⟨b.repr, fun g => by rw [← hb, b.repr_self], LinearMap.congr_fun (f :=
    b.repr.toLinearMap ∘ₗ d.baseChange UVRing) (g := C.extendScalars.differential ∘ₗ
      b.repr.toLinearMap) (b.ext fun g => ?_)⟩
  have hs (h : C.Gen) (a : Polynomial (ZMod 2)) :
      (1 : UVRing) ⊗ₜ[Polynomial (ZMod 2)] Finsupp.single h a = UVRing.ofV a • b h := by
    rw [hb, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Finsupp.smul_single_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, hV]
  have hd : d.baseChange UVRing (b g) = ∑ h : C.Gen, UVRing.ofV (C.coefficient g h) • b h := by
    rw [hb, LinearMap.baseChange_tmul, Finsupp.linearCombination_single, one_smul,
      TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun h _ => hs h _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, b.repr_self, hd, map_sum, map_smul]
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finset.sum_congr rfl fun h _ => Finsupp.smul_single_one h _

end BorderedKnot
