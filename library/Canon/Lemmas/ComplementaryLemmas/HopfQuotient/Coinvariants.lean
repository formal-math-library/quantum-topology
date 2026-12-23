/-
The functions on an affine group that are invariant under the kernel of a quotient map.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Slices
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Surjective

/-!
# Functions that are invariant under the kernel of a quotient map

Let `q : A → H` be an injective map of commutative Hopf algebras over a field, so a quotient map
from the group `P = Spec H` to the group `M = Spec A`, and let its kernel be `N`.  If `P` is
reduced, then the functions on `M` are the functions on `P` that are invariant under translation by
`N`.  So `M` is determined by `N`.

For the proof let `x` be an invariant function.  It is a quotient of functions on `M`, and so are
its slices.  The common denominators of the slices form an ideal of `A` that is stable under slices,
so it contains `1`.

## Main definitions

* `ComplementaryLemmas.restrictTranslates`: the restriction of a function to the translates of a closed
  subscheme.

## Main results

* `ComplementaryLemmas.mem_range_iff_restrictTranslates`: the functions on the target of a quotient map.
* `ComplementaryLemmas.exists_bialgEquiv_of_kernelIdeal_eq`: a quotient map is determined by its kernel.
-/

noncomputable section

namespace ComplementaryLemmas

open TensorProduct

variable {k A H : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

variable (k) in
/-- The restriction of a function on a group to the translates of a closed subscheme: it sends `x`
to `∑ x₁ ⊗ x₂`. -/
def restrictTranslates (I : Ideal H) : H →ₗ[k] H ⊗[k] (H ⧸ I) :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.lTensor H ∘ₗ Coalgebra.comul

/-- The restriction to the translates as product of two points. -/
theorem productPoint_id (q : A →ₐc[k] H) (x : H) :
    productPoint q (AlgHom.id k H) x = restrictTranslates k (kernelIdeal q) x := by
  have h : LinearMap.mul' k _ ∘ₗ
      TensorProduct.map (constPoint q (AlgHom.id k H)).toLinearMap (kernelPoint q H).toLinearMap =
        (Ideal.Quotient.mkₐ k (kernelIdeal q)).toLinearMap.lTensor H :=
    TensorProduct.ext' fun a b => by simp [constPoint, kernelPoint]
  exact congr($h (Coalgebra.comul x))

/-- A slice of an invariant function is invariant. -/
theorem restrictTranslates_comulSlice {I : Ideal H} {x : H} (h : restrictTranslates k I x = x ⊗ₜ 1)
    (φ : H →ₗ[k] k) : restrictTranslates k I (comulSlice φ x) = comulSlice φ x ⊗ₜ 1 := by
  rw [restrictTranslates, LinearMap.comp_apply, comul_comulSlice, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact congrArg ((comulSlice φ).rTensor _) h

/-- A function that is invariant under the kernel is a quotient of functions on the target. -/
theorem exists_mul_mem_range {S : Submonoid A} (hS : IsField (Localization S)) {q : A →ₐc[k] H}
    (hq : Function.Injective q) {x : H} (h : restrictTranslates k (kernelIdeal q) x = x ⊗ₜ 1) :
    ∃ s ∈ S, q s * x ∈ (q : A →ₐ[k] H).range := by
  let : Field (Localization S) := hS.toField
  let : Algebra A H := (q : A →+* H).toAlgebra
  have : IsScalarTower k A H := .of_algebraMap_eq fun c => (AlgHomClass.commutes q c).symm
  have : Module.Flat A (Localization S) := IsLocalization.flat _ S
  have : Nontrivial (Localization S ⊗[A] H) :=
    (Algebra.TensorProduct.includeLeft_injective (R := A) (S := A) (A := Localization S) (B := H)
      hq).nontrivial
  have h1 : (1 : H) ⊗ₜ[A] x = x ⊗ₜ[A] 1 :=
    (fibreEquivKernel q (fun _ => rfl) (AlgHom.id k H) fun _ => rfl).injective <| by
      have h2 := congr($(fibreToKernel_comp_rightPoint q (fun _ => rfl) (AlgHom.id k H)
        fun _ => rfl) x)
      have h3 := congr($(fibreToKernel_comp_leftPoint q (fun _ => rfl) (AlgHom.id k H)
        fun _ => rfl) x)
      exact h2.trans (((productPoint_id q x).trans h).trans h3.symm)
  obtain ⟨r, hr⟩ := (Algebra.linearMap (Localization S)
    (Localization S ⊗[A] H)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap (Localization S) (Localization S ⊗[A] H)).injective)
  let ρ : H →ₗ[A] Localization S := r.restrictScalars A ∘ₗ
    (Algebra.TensorProduct.includeRight : H →ₐ[A] Localization S ⊗[A] H).toLinearMap
  have hρ : ρ 1 = 1 := congr($hr 1)
  have h2 : (1 : Localization S) ⊗ₜ[A] x = ρ x ⊗ₜ 1 := by
    have h3 := congrArg (ρ.rTensor H) h1
    rwa [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hρ] at h3
  obtain ⟨⟨a, s⟩, h3⟩ := IsLocalization.surj S (ρ x)
  have h4 : (1 : Localization S) ⊗ₜ[A] ((s : A) • x - a • (1 : H)) = 0 := by
    rw [tmul_sub, tmul_smul, tmul_smul, h2, smul_tmul', smul_tmul', ← sub_tmul, Algebra.smul_def,
      Algebra.smul_def, mul_one, mul_comm, h3, sub_self, zero_tmul]
  have : IsLocalizedModule S (TensorProduct.mk A (Localization S) H 1) :=
    (isLocalizedModule_iff_isBaseChange S (Localization S) _).mpr (TensorProduct.isBaseChange A H _)
  obtain ⟨t, ht⟩ :=
    (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A (Localization S) H 1)).mp h4
  refine ⟨t * s, (t * s).2, t * a, ?_⟩
  have h5 : q t * (q s * x - q a * 1) = 0 := ht
  rw [mul_one, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, sub_eq_zero] at h5
  exact h5.symm

/-- A function that is invariant under the kernel is a function on the target. -/
theorem mem_range_of_restrictTranslates [IsReduced H] {q : A →ₐc[k] H} (hq : Function.Injective q)
    {x : H} (h : restrictTranslates k (kernelIdeal q) x = x ⊗ₜ 1) : x ∈ (q : A →ₐ[k] H).range := by
  have : IsReduced A := isReduced_of_injective q hq
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  obtain ⟨S, hS⟩ := exists_isField_localization A
  let b := Module.Basis.ofVectorSpace k H
  obtain ⟨s, hs⟩ := comul_eq_sum_comulSlice b x
  let I : Ideal A :=
    { carrier := {a | ∀ i ∈ s, q a * comulSlice (b.coord i) x ∈ (q : A →ₐ[k] H).range}
      add_mem' := fun h1 h2 i hi => by
        rw [map_add, add_mul]
        exact add_mem (h1 i hi) (h2 i hi)
      zero_mem' := fun i _ => by
        rw [map_zero, zero_mul]
        exact zero_mem _
      smul_mem' := fun c a h1 i hi => by
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem ⟨c, rfl⟩ (h1 i hi) }
  have h1 (φ : A →ₗ[k] k) (a : A) (ha : a ∈ I) : comulSlice φ a ∈ I := by
    intro j hj
    obtain ⟨r, hr⟩ := (q : A →ₗ[k] H).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hq)
    have h2 : q (comulSlice φ a) = comulSlice (φ ∘ₗ r) (q a) := by
      rw [comulSlice_bialgHom, LinearMap.comp_assoc, hr, LinearMap.comp_id]
    have h3 : Coalgebra.comul (R := k) (comulSlice (b.coord j) x) =
        ∑ i ∈ s, comulSlice (b.coord j) (b i) ⊗ₜ comulSlice (b.coord i) x := by
      rw [comul_comulSlice, hs, map_sum]
      rfl
    rw [h2, comulSlice_mul _ _ _ s _ _ h3]
    refine sum_mem fun i hi => ?_
    obtain ⟨c, hc⟩ := ha i hi
    rw [← hc]
    exact ⟨_, (comulSlice_bialgHom q _ c).symm⟩
  classical
  choose t ht using fun i =>
    exists_mul_mem_range hS hq (restrictTranslates_comulSlice h (b.coord i))
  have h2 : ∏ i ∈ s, t i ∈ I := by
    intro i hi
    rw [← Finset.prod_erase_mul s t hi, map_mul, mul_assoc]
    exact mul_mem ⟨_, rfl⟩ (ht i).2
  have h3 : ∏ i ∈ s, t i ≠ 0 := fun h4 => by
    have h5 : (0 : A) ∈ S := h4 ▸ prod_mem fun i _ => (ht i).1
    have := hS.nontrivial
    exact not_subsingleton (Localization S) (IsLocalization.subsingleton h5)
  have h4 : (1 : A) ∈ I := (Ideal.eq_top_iff_one I).mp (eq_top_of_comulSlice_mem h1 h2 h3)
  have h5 : x = ∑ i ∈ s, Coalgebra.counit (R := k) (b i) • comulSlice (b.coord i) x := by
    have h6 := congrArg (TensorProduct.lid k H) (Coalgebra.rTensor_counit_comul (R := k) x)
    rw [hs, map_sum, map_sum, TensorProduct.lid_tmul, one_smul] at h6
    exact h6.symm
  rw [h5]
  refine sum_mem fun i hi => Subalgebra.smul_mem _ ?_ _
  have h6 := h4 i hi
  rwa [map_one, one_mul] at h6

/-- Let `q` be a quotient map of affine groups with a reduced source.  The functions on the target
are the functions on the source that are invariant under translation by the kernel. -/
theorem mem_range_iff_restrictTranslates [IsReduced H] {q : A →ₐc[k] H}
    (hq : Function.Injective q) {x : H} :
    x ∈ (q : A →ₐ[k] H).range ↔ restrictTranslates k (kernelIdeal q) x = x ⊗ₜ 1 := by
  refine ⟨?_, mem_range_of_restrictTranslates hq⟩
  rintro ⟨a, rfl⟩
  let : Algebra A H := (q : A →+* H).toAlgebra
  exact (productPoint_id q _).symm.trans
    (productPoint_algebraMap q (fun _ => rfl) (AlgHom.id k H) (fun _ => rfl) a)

variable {A' : Type*} [CommRing A'] [HopfAlgebra k A']

/-- Quotient maps of a reduced affine group with the same kernel have the same functions. -/
theorem range_eq_of_kernelIdeal_eq [IsReduced H] {q : A →ₐc[k] H} {q' : A' →ₐc[k] H}
    (hq : Function.Injective q) (hq' : Function.Injective q') (h : kernelIdeal q = kernelIdeal q') :
    (q : A →ₐ[k] H).range = (q' : A' →ₐ[k] H).range := by
  ext x
  rw [mem_range_iff_restrictTranslates hq, mem_range_iff_restrictTranslates hq', h]

/-- A quotient map of a reduced affine group is determined by its kernel up to isomorphism. -/
theorem exists_bialgEquiv_of_kernelIdeal_eq [IsReduced H] {q : A →ₐc[k] H} {q' : A' →ₐc[k] H}
    (hq : Function.Injective q) (hq' : Function.Injective q') (h : kernelIdeal q = kernelIdeal q') :
    ∃! e : A ≃ₐc[k] A', ∀ a, q' (e a) = q a := by
  let e : A ≃ₐ[k] A' := (AlgEquiv.ofInjective (q : A →ₐ[k] H) hq).trans
    ((Subalgebra.equivOfEq _ _ (range_eq_of_kernelIdeal_eq hq hq' h)).trans
      (AlgEquiv.ofInjective (q' : A' →ₐ[k] H) hq').symm)
  have he (a : A) : q' (e a) = q a :=
    congrArg Subtype.val ((AlgEquiv.ofInjective (q' : A' →ₐ[k] H) hq').apply_symm_apply _)
  have h1 : Function.Injective (TensorProduct.map (q' : A' →ₗ[k] H) (q' : A' →ₗ[k] H)) :=
    TensorProduct.map_injective_of_flat_flat _ _ hq' hq'
  have h2 : TensorProduct.map (q' : A' →ₗ[k] H) (q' : A' →ₗ[k] H) ∘ₗ
      TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map (q : A →ₗ[k] H) (q : A →ₗ[k] H) :=
    TensorProduct.ext' fun a b => congrArg₂ (· ⊗ₜ ·) (he a) (he b)
  refine ⟨.ofAlgEquiv e (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => h1 ?_), he, fun e' he' =>
    BialgEquiv.ext fun a => hq' ((he' a).trans (he a).symm)⟩
  · exact (CoalgHomClass.counit_comp_apply q' (e a)).symm.trans <|
      (congrArg Coalgebra.counit (he a)).trans (CoalgHomClass.counit_comp_apply q a)
  · exact congr($h2 (Coalgebra.comul a)).trans <| (CoalgHomClass.map_comp_comul_apply q a).trans <|
      (congrArg Coalgebra.comul (he a).symm).trans
        (CoalgHomClass.map_comp_comul_apply q' (e a)).symm

end ComplementaryLemmas
