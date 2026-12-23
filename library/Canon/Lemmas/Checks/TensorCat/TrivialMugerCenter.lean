/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.CentralizerSum
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The Müger centre read off the S-matrix

In a pre-modular category of nonzero dimension a simple object `X` is transparent exactly when the
traces of its double braidings are `S(X, Y) = d(X) d(Y)` for all simple objects `Y` (Müger, *On the
structure of modular categories*, Remark 2.10.3).  So the category has trivial centre, in the sense
of `TensorCat.HasTrivialMugerCenter`, exactly when the unit object is the only simple object with
this property.

## Main results

* `Checks.mugerCenter_iff_sMatrix_eq`: the transparent simple objects in terms of the S-matrix.
* `Checks.hasTrivialMugerCenter_iff_sMatrix_eq`: the categories with trivial centre in terms of the
  S-matrix.
* `Checks.premodularDim_ne_zero`: in characteristic zero the hypothesis on the dimension holds.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Checks

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The dimension of a pre-modular category over an algebraically closed field of characteristic
zero is not zero. -/
theorem premodularDim_ne_zero [CharZero k] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) :
    premodularDim k θ ≠ 0 := fun h => by
  have := hC.1
  obtain ⟨r, hr, hr'⟩ := isTotallyPositive_globalDim k C 0
    (by rw [hC.2.globalDim_eq_premodularDim k, h, minpoly.zero, Polynomial.aeval_X])
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

/-- In a pre-modular category of nonzero dimension a simple object `X` is transparent exactly when
`S(X, Y) = d(X) d(Y)` for every simple object `Y`. -/
theorem mugerCenter_iff_sMatrix_eq {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    (hdim : premodularDim k θ ≠ 0) (a : SimpleClass C) :
    mugerCenter C a.out ↔
      ∀ b : SimpleClass C,
        sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out := by
  classical
  have := hC.1
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  refine ⟨fun h b => ?_, fun h => ?_⟩
  · rw [← hC.2.1.ribbonScalarDim_tensor k hU]
    change endScalar k (ribbonTrace θ ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)) = _
    rw [h b.out trivial]
    rfl
  · have hsum := hC.sum_ribbonScalarDim_mul_sMatrix_eq k
      (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) ⊤ (fun _ _ => trivial)
      Finset.univ (fun b => iff_of_true (Finset.mem_univ b) trivial) a
    by_contra hne
    rw [if_neg (show ¬ centralizer ⊤ a.out from hne)] at hsum
    have hD : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out ^ 2 ≠ 0 := by
      rwa [hC.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype] at hdim
    refine mul_ne_zero (ribbonScalarDim_ne_zero k θ a.out) hD ?_
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [h b]; ring

/-- A pre-modular category of nonzero dimension has trivial Müger centre exactly when the unit
object is the only simple object `X` with `S(X, Y) = d(X) d(Y)` for every simple object `Y`. -/
theorem hasTrivialMugerCenter_iff_sMatrix_eq {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    (hdim : premodularDim k θ ≠ 0) :
    HasTrivialMugerCenter C ↔
      ∀ a : SimpleClass C,
        (∀ b : SimpleClass C,
          sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out) →
        Nonempty (a.out ≅ 𝟙_ C) := by
  have := hC.1
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  rw [hasTrivialMugerCenter_iff_forall_simple k]
  refine ⟨fun h a ha => h a.out inferInstance ((mugerCenter_iff_sMatrix_eq k hC hdim a).2 ha),
    fun h X hX hX' => ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := h (SimpleClass.mk X)
    ((mugerCenter_iff_sMatrix_eq k hC hdim _).1 (centralizer_of_iso e.symm hX'))
  exact ⟨e.symm ≪≫ e'⟩

end Checks
