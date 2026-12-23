/-
Slices of the comultiplication of a Hopf algebra.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Slices of the comultiplication

Let `H` be a commutative Hopf algebra over a field `k`, so the functions on an affine group.  A
linear form `φ` on `H` gives an operator on `H`, which sends `x` to `∑ φ(x₁) x₂`.  For the value at
a point of the group this is a translation.  An ideal that is stable under all these operators is
`0` or `H`.

## Main definitions

* `ComplementaryLemmas.comulSlice`: the operator of a linear form.

## Main results

* `ComplementaryLemmas.comulSlice_mul`: the product of a slice with an element of `H`.
* `ComplementaryLemmas.eq_top_of_comulSlice_mem`: an ideal with a nonzero element that is stable under the
  operators is the whole algebra.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas

variable {k A H : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- The contraction of a tensor with a linear form in the first factor. -/
def contractFst (V : Type*) [AddCommGroup V] [Module k V] (φ : H →ₗ[k] k) : H ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ φ.rTensor V

/-- The contraction of a pure tensor. -/
@[simp]
theorem contractFst_tmul {V : Type*} [AddCommGroup V] [Module k V] (φ : H →ₗ[k] k) (x : H) (v : V) :
    contractFst V φ (x ⊗ₜ v) = φ x • v :=
  rfl

/-- The operator `x ↦ ∑ φ(x₁) x₂` of a linear form `φ`. -/
def comulSlice (φ : H →ₗ[k] k) : H →ₗ[k] H :=
  contractFst H φ ∘ₗ Coalgebra.comul

/-- The comultiplication in terms of a basis. -/
theorem comul_eq_sum_comulSlice {ι : Type*} (b : Module.Basis ι k H) (x : H) :
    ∃ s : Finset ι, Coalgebra.comul (R := k) x = ∑ i ∈ s, b i ⊗ₜ comulSlice (b.coord i) x := by
  classical
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b (Coalgebra.comul (R := k) x)
  refine ⟨c.support, hc.symm.trans (Finset.sum_congr rfl fun i hi => ?_)⟩
  have h : comulSlice (b.coord i) x = c i := by
    rw [comulSlice, LinearMap.comp_apply, ← hc, Finsupp.sum, map_sum,
      Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd hi h]
    · simp
    · simp [Finsupp.single_eq_of_ne hj.symm]
  rw [h]

/-- The comultiplication of a slice. -/
theorem comul_comulSlice (φ : H →ₗ[k] k) (x : H) :
    Coalgebra.comul (R := k) (comulSlice φ x) = (comulSlice φ).rTensor H (Coalgebra.comul x) := by
  have h1 : Coalgebra.comul (R := k) ∘ₗ contractFst H φ =
      contractFst (H ⊗[k] H) φ ∘ₗ Coalgebra.comul.lTensor H :=
    TensorProduct.ext' fun a b => by simp
  have h2 : contractFst (H ⊗[k] H) φ ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
      (contractFst H φ).rTensor H :=
    TensorProduct.ext_threefold fun a b c => by simp [smul_tmul']
  rw [comulSlice, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply, ← h2]
  exact congr($h1 (Coalgebra.comul x)).trans
    (congrArg (contractFst (H ⊗[k] H) φ) (Coalgebra.coassoc_apply x).symm)

/-- The value of a linear form is the value of the counit at the slice. -/
theorem counit_comulSlice (φ : H →ₗ[k] k) (x : H) :
    Coalgebra.counit (R := k) (comulSlice φ x) = φ x := by
  have h : Coalgebra.counit (R := k) ∘ₗ contractFst H φ =
      contractFst k φ ∘ₗ Coalgebra.counit.lTensor H :=
    TensorProduct.ext' fun a b => by simp
  refine congr($h (Coalgebra.comul x)).trans ?_
  rw [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, contractFst_tmul, smul_eq_mul, mul_one]

/-- A map of Hopf algebras commutes with slices. -/
theorem comulSlice_bialgHom (q : A →ₐc[k] H) (φ : H →ₗ[k] k) (a : A) :
    comulSlice φ (q a) = q (comulSlice (φ ∘ₗ (q : A →ₗ[k] H)) a) := by
  have h : contractFst H φ ∘ₗ TensorProduct.map (q : A →ₗ[k] H) (q : A →ₗ[k] H) =
      (q : A →ₗ[k] H) ∘ₗ contractFst A (φ ∘ₗ (q : A →ₗ[k] H)) :=
    TensorProduct.ext' fun a b => by simp
  exact (congrArg (contractFst H φ) (CoalgHomClass.map_comp_comul_apply q a).symm).trans
    congr($h (Coalgebra.comul a))

/-- The product of a slice with an element of the Hopf algebra. -/
theorem comulSlice_mul (φ : H →ₗ[k] k) (x v : H) {ι : Type*} (s : Finset ι) (y w : ι → H)
    (h : Coalgebra.comul (R := k) v = ∑ i ∈ s, y i ⊗ₜ w i) :
    comulSlice φ x * v =
      ∑ i ∈ s, comulSlice (φ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (y i))) (x * w i) := by
  have h1 : ∑ i ∈ s, (HopfAlgebra.antipode k (y i) ⊗ₜ 1) * Coalgebra.comul (R := k) (w i) =
      1 ⊗ₜ[k] v := by
    let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      TensorProduct.lift (LinearMap.mul k (H ⊗[k] H) ∘ₗ
        (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ
          HopfAlgebra.antipode k)
    have h2 : F ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
        (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H :=
      TensorProduct.ext_threefold fun a b c => by simp [F]
    have h3 : F (Coalgebra.comul.lTensor H (Coalgebra.comul (R := k) v)) = 1 ⊗ₜ v := by
      rw [← Coalgebra.coassoc_apply]
      refine congr($h2 (Coalgebra.comul.rTensor H (Coalgebra.comul v))).trans ?_
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.comp_assoc,
        HopfAlgebra.mul_antipode_rTensor_comul, LinearMap.rTensor_comp, LinearMap.comp_apply,
        Coalgebra.rTensor_counit_comul]
      simp
    rw [← h3, h, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [F]
  have h2 (z : H ⊗[k] H) : contractFst H φ z * v = contractFst H φ (z * (1 ⊗ₜ v)) := by
    induction z with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, add_mul, add_mul, map_add, ha, hb]
  have h3 (y : H) (z : H ⊗[k] H) : contractFst H φ (y ⊗ₜ 1 * z) =
      contractFst H (φ ∘ₗ LinearMap.mulLeft k y) z := by
    induction z with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  rw [comulSlice, LinearMap.comp_apply, h2, ← h1, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comulSlice, LinearMap.comp_apply, Bialgebra.comul_mul, ← h3, mul_left_comm]

/-- An ideal with a nonzero element that is stable under slices is the whole algebra. -/
theorem eq_top_of_comulSlice_mem {I : Ideal H}
    (h : ∀ (φ : H →ₗ[k] k), ∀ x ∈ I, comulSlice φ x ∈ I) {x : H} (hx : x ∈ I) (hx' : x ≠ 0) :
    I = ⊤ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : H →ₗ[k] k, φ x ≠ 0 := by
    by_contra! h1
    exact hx' ((Module.forall_dual_apply_eq_zero_iff k x).mp h1)
  have h1 := counit_comulSlice φ x
  obtain ⟨s, hs⟩ := comul_eq_sum_comulSlice (Module.Basis.ofVectorSpace k H) (comulSlice φ x)
  have h2 := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (comulSlice φ x)
  rw [h1, hs, map_sum, map_sum] at h2
  refine I.eq_top_of_isUnit_mem (x := algebraMap k H (φ x)) ?_ ((Ne.isUnit hφ).map _)
  rw [← h2]
  exact I.sum_mem fun i _ => I.mul_mem_left _ (h _ _ (h φ x hx))

end ComplementaryLemmas
