import Canon.Lemmas.AffineGroup.TorusTorsor.Characters
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Groups as torsors under diagonalisable subgroups

Let `π : H → k[Λ]` be the restriction of the functions on an affine group scheme to a diagonalisable
group.  This group acts on the functions by translation, so they are graded by the group `Λ` of its
characters.  If `π` is surjective, the grading is strong: for a function `a` of degree `χ` with the
value one at the unit, the products `a₁ * S a₂` add up to one, and the `a₁` have degree `χ`.  So the
group is a torsor over the scheme of the invariant functions.

## Main definitions and results

* `HopfAlgebra.subgroupCoaction`: the action on the functions by translation.
* `HopfAlgebra.subgroupWeightSpace`: the functions of one degree.
* `HopfAlgebra.isStronglyGraded_subgroupWeightSpace`: the grading is strong.
* `HopfAlgebra.exists_eq_lift`: the points that are trivial on the invariant functions.
* `HopfAlgebra.faithfullyFlat_of_subgroup`: faithful flatness over the invariant functions.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k H Λ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  (π : H →ₐc[k] AddMonoidAlgebra k Λ)

/-- The action of a diagonalisable subgroup on the functions by translation. -/
def subgroupCoaction : H →ₐ[k] AddMonoidAlgebra k Λ ⊗[k] H :=
  (Algebra.TensorProduct.map (π : H →ₐ[k] AddMonoidAlgebra k Λ) (AlgHom.id k H)).comp
    (Bialgebra.comulAlgHom k H)

/-- The component of a function on which the subgroup acts by the character `χ`. -/
def subgroupPart (χ : Λ) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ (FDComod.weightFunctional π χ).rTensor H ∘ₗ comul

variable (k H Λ) in
/-- Tensors with elements of a group algebra as families. -/
private def coeffs : AddMonoidAlgebra k Λ ⊗[k] H ≃ₗ[k] Λ →₀ H :=
  TensorProduct.comm k _ _ ≪≫ₗ FDComod.monoidAlgebraCoeffs H

omit [AddCommGroup Λ] in
private theorem coeffs_single_tmul (a : H) (χ : Λ) :
    coeffs k H Λ (AddMonoidAlgebra.single χ 1 ⊗ₜ[k] a) = Finsupp.single χ a :=
  FDComod.monoidAlgebraCoeffs_tmul_single a χ

private theorem coeffs_subgroupCoaction (a : H) (χ : Λ) :
    coeffs k H Λ (subgroupCoaction π a) χ = subgroupPart π χ a := by
  change coeffs k H Λ (TensorProduct.map (π : H →ₗ[k] AddMonoidAlgebra k Λ) LinearMap.id
    (comul (R := k) a)) χ = TensorProduct.lid k H ((FDComod.weightFunctional π χ).rTensor H
      (comul (R := k) a))
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h : coeffs k H Λ (π x ⊗ₜ y) χ = (π x).coeff χ • y := by
      simp [coeffs, FDComod.monoidAlgebraCoeffs]
    exact h
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- The components add up to the function. -/
private theorem sum_coeffs (a : H) :
    ((coeffs k H Λ (subgroupCoaction π a)).sum fun _ b ↦ b) = a := by
  have h : ∀ t : AddMonoidAlgebra k Λ ⊗[k] H, ((coeffs k H Λ t).sum fun _ b ↦ b) =
      TensorProduct.lid k H ((counit (R := k)).rTensor H t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, map_add, map_add]
    | tmul x b =>
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [add_tmul, map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy,
          map_add, map_add]
      | single χ c =>
        rw [show AddMonoidAlgebra.single χ c = c • AddMonoidAlgebra.single χ (1 : k) by simp,
          smul_tmul, coeffs_single_tmul]
        simp
  rw [h]
  refine Eq.trans ?_ ((congrArg _ (rTensor_counit_comul (R := k) a)).trans
    ((TensorProduct.lid_tmul _ _).trans (one_smul k a)))
  change TensorProduct.lid k H ((counit (R := k)).rTensor H (TensorProduct.map
    (π : H →ₗ[k] AddMonoidAlgebra k Λ) LinearMap.id (comul (R := k) a))) = _
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A linear form at a component is a convolution product. -/
theorem apply_subgroupPart (θ : H →ₗ[k] k) (χ : Λ) (a : H) :
    θ (subgroupPart π χ a) = (toConv (FDComod.weightFunctional π χ) * toConv θ).ofConv a := by
  rw [LinearMap.convMul_apply]
  simp only [subgroupPart, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The components are projections. -/
theorem subgroupPart_subgroupPart [DecidableEq Λ] (χ ψ : Λ) (a : H) :
    subgroupPart π ψ (subgroupPart π χ a) = if χ = ψ then subgroupPart π χ a else 0 := by
  have h : toConv (FDComod.weightFunctional π χ) * toConv (FDComod.weightFunctional π ψ) =
      if χ = ψ then toConv (FDComod.weightFunctional π χ) else 0 := by
    refine ofConv_injective ((FDComod.mul'_map_weightFunctional π χ ψ).trans ?_)
    split_ifs <;> rfl
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun θ ↦ ?_)
  have h1 := apply_subgroupPart π (toConv (FDComod.weightFunctional π ψ) * toConv θ).ofConv χ a
  rw [toConv_ofConv, ← mul_assoc, h] at h1
  rw [map_sub, sub_eq_zero, apply_subgroupPart]
  refine h1.trans ?_
  split_ifs with hχ
  · exact (apply_subgroupPart π θ χ a).symm
  · simp

/-- The subgroup acts on a component by its character. -/
theorem subgroupCoaction_subgroupPart (χ : Λ) (a : H) :
    subgroupCoaction π (subgroupPart π χ a) =
      AddMonoidAlgebra.single χ 1 ⊗ₜ subgroupPart π χ a := by
  classical
  refine (coeffs k H Λ).injective (Finsupp.ext fun ψ ↦ ?_)
  rw [coeffs_subgroupCoaction, subgroupPart_subgroupPart, coeffs_single_tmul, Finsupp.single_apply]

variable {R : Type*} [CommRing R] [Algebra R H]
  (hR : ∀ r, subgroupCoaction π (algebraMap R H r) = 1 ⊗ₜ algebraMap R H r)

/-- The functions on which the subgroup acts by the character `χ`, as a module over a ring of
invariant functions. -/
def subgroupWeightSpace (χ : Λ) : Submodule R H where
  carrier := {a | subgroupCoaction π a = AddMonoidAlgebra.single χ 1 ⊗ₜ a}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add, show subgroupCoaction π a = _ from ha,
      show subgroupCoaction π b = _ from hb, tmul_add]
  zero_mem' := by simp
  smul_mem' r a ha := by
    rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, hR, show subgroupCoaction π a = _ from ha,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Membership in a weight space. -/
theorem mem_subgroupWeightSpace {χ : Λ} {a : H} : a ∈ subgroupWeightSpace π hR χ ↔
    subgroupCoaction π a = AddMonoidAlgebra.single χ 1 ⊗ₜ a :=
  Iff.rfl

/-- The degrees of products. -/
instance : SetLike.GradedMonoid (subgroupWeightSpace π hR) where
  one_mem := by
    rw [mem_subgroupWeightSpace, map_one]
    rfl
  mul_mem χ ψ a b ha hb := by
    rw [mem_subgroupWeightSpace] at *
    rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      mul_one]

/-- The components of a function of one degree. -/
theorem subgroupPart_of_mem [DecidableEq Λ] {χ : Λ} {a : H} (ha : a ∈ subgroupWeightSpace π hR χ)
    (ψ : Λ) : subgroupPart π ψ a = if χ = ψ then a else 0 := by
  rw [← coeffs_subgroupCoaction, (mem_subgroupWeightSpace π hR).1 ha, coeffs_single_tmul,
    Finsupp.single_apply]

/-- The functions are the direct sum of the weight spaces. -/
theorem isInternal_subgroupWeightSpace [DecidableEq Λ] :
    DirectSum.IsInternal (subgroupWeightSpace π hR) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 χ hχ
    have h1 := congrArg (subgroupPart π χ) h0
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun ψ hψ ↦ subgroupPart_of_mem π hR (hv ψ hψ) χ,
      Finset.sum_ite_eq', if_pos hχ] at h1
  · refine eq_top_iff.2 fun a _ ↦ ?_
    rw [← sum_coeffs π a]
    refine Submodule.sum_mem _ fun χ _ ↦ Submodule.mem_iSup_of_mem χ ?_
    rw [coeffs_subgroupCoaction]
    exact subgroupCoaction_subgroupPart π χ a

/-- The grading of the functions by the characters of the subgroup. -/
@[reducible]
def subgroupGrading [DecidableEq Λ] : GradedAlgebra (subgroupWeightSpace π hR) :=
  { (isInternal_subgroupWeightSpace π hR).chooseDecomposition with }

/-- The restriction of a function of one degree to the subgroup. -/
theorem apply_of_mem_subgroupWeightSpace {χ : Λ} {a : H} (ha : a ∈ subgroupWeightSpace π hR χ) :
    π a = counit (R := k) a • AddMonoidAlgebra.single χ 1 := by
  have h := congrArg (fun t ↦ TensorProduct.rid k _ ((counit (R := k)).lTensor _ t))
    ((mem_subgroupWeightSpace π hR).1 ha)
  refine Eq.trans ?_ (h.trans (TensorProduct.rid_tmul _ _))
  have h1 := congrArg (fun t ↦ π (TensorProduct.rid k _ t)) (lTensor_counit_comul (R := k) a)
  simp only [TensorProduct.rid_tmul, one_smul] at h1
  refine h1.symm.trans ?_
  change _ = TensorProduct.rid k _ ((counit (R := k)).lTensor _ (TensorProduct.map
    (π : H →ₗ[k] AddMonoidAlgebra k Λ) LinearMap.id (comul (R := k) a)))
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

open GradedAlgebra in
/-- **The functions on a group are strongly graded** by the characters of a closed diagonalisable
subgroup. -/
theorem isStronglyGraded_subgroupWeightSpace (hπ : Function.Surjective π) :
    IsStronglyGraded (subgroupWeightSpace π hR) := by
  classical
  let _ := subgroupGrading π hR
  intro χ
  obtain ⟨a, ha⟩ := hπ (AddMonoidAlgebra.single χ 1)
  have h1 : toConv (subgroupPart π χ) = toConv (Algebra.linearMap k H ∘ₗ
      FDComod.weightFunctional π χ) * toConv LinearMap.id := by
    refine ofConv_injective (LinearMap.ext fun b ↦ ?_)
    rw [LinearMap.convMul_apply]
    simp only [subgroupPart, LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : LinearMap.mul' k H
      (TensorProduct.map (subgroupPart π χ) (antipode k) (comul a)) = 1 := by
    refine (LinearMap.convMul_apply (toConv (subgroupPart π χ)) (toConv _) a).symm.trans ?_
    rw [h1, mul_assoc, LinearMap.id_mul_antipode, mul_one]
    change algebraMap k H ((π a).coeff χ) = 1
    simp [ha]
  have h3 : ∀ t : H ⊗[k] H, (DirectSum.decompose (subgroupWeightSpace π hR)
      (LinearMap.mul' k H (TensorProduct.map (subgroupPart π χ) (antipode k) t)) 0 : H) ∈
        subgroupWeightSpace π hR χ * subgroupWeightSpace π hR (-χ) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have h4 : subgroupPart π χ x ∈ subgroupWeightSpace π hR χ :=
        subgroupCoaction_subgroupPart π χ x
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply,
        show (0 : Λ) = χ + -χ from (add_neg_cancel χ).symm,
        DirectSum.coe_decompose_mul_add_of_left_mem _ h4]
      exact Submodule.mul_mem_mul h4 (SetLike.coe_mem _)
    | add x y hx hy =>
      simpa only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] using
        add_mem hx hy
  have h4 := h3 (comul a)
  rwa [h2, DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded _)] at h4

variable {π} (hπ : Function.Surjective π)

include hπ

/-- **A point that is trivial on the invariant functions lies in the subgroup.** -/
theorem exists_eq_lift {A : Type*} [CommRing A] [Algebra k A] {g : H →ₐ[k] A}
    (hg : ∀ a, subgroupCoaction π a = 1 ⊗ₜ a → g a = algebraMap k A (counit (R := k) a)) :
    ∃ t : Multiplicative Λ →* A, ∀ a, g a = AddMonoidAlgebra.lift k A Λ t (π a) := by
  classical
  have hk : ∀ r : k, subgroupCoaction π (algebraMap k H r) = 1 ⊗ₜ algebraMap k H r := fun r ↦ by
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      smul_tmul, Algebra.algebraMap_eq_smul_one]
  let _ := subgroupGrading π hk
  obtain ⟨t, ht⟩ := (isStronglyGraded_subgroupWeightSpace π hk hπ).exists_character
    (g := (g : H →+* A)) (g' := (algebraMap k A).comp (Bialgebra.counitAlgHom k H : H →+* k)) hg
  refine ⟨t, fun a ↦ ?_⟩
  induction a using DirectSum.Decomposition.inductionOn (subgroupWeightSpace π hk) with
  | zero => simp
  | @homogeneous χ a =>
    rw [apply_of_mem_subgroupWeightSpace π hk a.2]
    refine (ht χ a a.2).trans ?_
    simp [Algebra.smul_def, mul_comm]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- **A group is a torsor over its quotient by a diagonalisable subgroup**: it is faithfully flat
over it, and finite and etale if the subgroup is finite. -/
theorem faithfullyFlat_of_subgroup (hinj : Function.Injective (algebraMap R H))
    (hR : ∀ a, a ∈ Set.range (algebraMap R H) ↔ subgroupCoaction π a = 1 ⊗ₜ a) :
    Module.FaithfullyFlat R H ∧ (Finite Λ → IsUnit (Nat.card Λ : k) →
      Module.Finite R H ∧ Algebra.Etale R H) := by
  classical
  have hr : ∀ r, subgroupCoaction π (algebraMap R H r) = 1 ⊗ₜ algebraMap R H r := fun r ↦
    (hR _).1 ⟨r, rfl⟩
  let _ := subgroupGrading π hr
  have hs := isStronglyGraded_subgroupWeightSpace π hr hπ
  have h0 : subgroupWeightSpace π hr 0 ≤ 1 := fun a ha ↦ Submodule.mem_one.2 ((hR a).2 ha)
  refine ⟨GradedAlgebra.faithfullyFlat_of_isStronglyGraded _ hs h0 hinj, fun _ hΛ ↦
    hs.finite_and_etale ?_ h0 hinj⟩
  simpa using hΛ.map (algebraMap k H)

end HopfAlgebra
