/-
The right-invariant derivations of the functions on an affine group.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Published3.Hopf.InvariantDerivation

/-!
# Right-invariant derivations

Let `H` be a commutative Hopf algebra, the functions on an affine group `G`.  The inverse map of `G`
carries a left-invariant vector field to a right-invariant one.  On functions this is the
conjugation `E ↦ S E S` by the antipode `S`.  The right-invariant fields commute with the
left-invariant ones, and both act locally finitely on the functions.

## Main results

All names are in `ComplementaryLemmas.HbarOperators`.

* `antipodeConj`: the conjugation by the antipode, a homomorphism of Lie algebras.
* `antipodeConj_invariantDerivation_comm`: it carries left-invariant derivations to derivations
  that commute with all left-invariant ones.
* `antipodeConj_invariantDerivation_of_isCocomm`: on a commutative group the two fields of a
  tangent vector are opposite.
* `exists_finite_stable_antipodeConj`: local finiteness.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.HbarOperators

section Ring

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

variable (k) in
/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode (a : H) : antipode k (antipode k a) = a := by
  have h := left_inv_eq_right_inv (LinearMap.id_mul_antipode (R := k) (C := H))
    (Hopf.toConv_mul_comp_antipode (antipodeAlgHom k H))
  exact (LinearMap.congr_fun (WithConv.toConv_injective h) a).symm

variable (k H) in
/-- The conjugation of derivations by the antipode. -/
def antipodeConj : Derivation k H H →ₗ⁅k⁆ Derivation k H H where
  toFun E := Derivation.mk' (antipode k ∘ₗ (E : H →ₗ[k] H) ∘ₗ antipode k) fun a b => by
    simp [antipode_mul_distrib, antipode_antipode]
  map_add' E F := Derivation.ext fun a => by simp
  map_smul' c E := Derivation.ext fun a => by simp
  map_lie' {E F} := Derivation.ext fun a => by
    change antipode k (⁅E, F⁆ (antipode k a)) = _
    rw [Derivation.commutator_apply, Derivation.commutator_apply]
    simp [antipode_antipode]

/-- The values of a conjugated derivation. -/
theorem antipodeConj_apply (E : Derivation k H H) (a : H) :
    antipodeConj k H E a = antipode k (E (antipode k a)) :=
  rfl

/-- The comultiplication of a translate. -/
theorem comul_formTranslateLinear (φ : WithConv (H →ₗ[k] k)) (a : H) :
    comul (formTranslateLinear k H φ a) =
      (formTranslateLinear k H φ).lTensor H (comul (R := k) a) := by
  let T : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ φ.ofConv.lTensor H
  have hT : formTranslateLinear k H φ = T ∘ₗ comul := rfl
  have key : ∀ z : H ⊗[k] H, comul (T z) =
      T.lTensor H (TensorProduct.assoc k H H H (comul.rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      have h : ∀ w : H ⊗[k] H, T.lTensor H (TensorProduct.assoc k H H H (w ⊗ₜ y)) =
          φ.ofConv y • w := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv, smul_add]
        | tmul u v => simp [T]
      rw [LinearMap.rTensor_tmul, h]
      simp [T]
  rw [hT, LinearMap.comp_apply, key, Coalgebra.coassoc_apply]
  exact (LinearMap.lTensor_comp_apply ..).symm

/-- A conjugated left-invariant derivation contracts the first leg of the comultiplication. -/
theorem antipodeConj_invariantDerivation_apply (x : PointDerivation k H) (a : H) :
    antipodeConj k H (Published3.invariantDerivation k H x) a =
      TensorProduct.lid k H ((PointDerivation.toForm k H x ∘ₗ antipode k).rTensor H (comul a)) := by
  change antipode k (TensorProduct.rid k H ((PointDerivation.toForm k H x).lTensor H
    (comul (antipode k a)))) = _
  rw [Hopf.comul_antipode]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [antipode_antipode]

/-- **Right-invariant and left-invariant derivations commute.** -/
theorem antipodeConj_invariantDerivation_comm (x y : PointDerivation k H) :
    ⁅antipodeConj k H (Published3.invariantDerivation k H x),
      Published3.invariantDerivation k H y⁆ = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.commutator_apply, antipodeConj_invariantDerivation_apply,
    antipodeConj_invariantDerivation_apply]
  have h : comul (Published3.invariantDerivation k H y a) =
      (Published3.invariantDerivation k H y : H →ₗ[k] H).lTensor H (comul (R := k) a) :=
    comul_formTranslateLinear _ _
  rw [h, Derivation.zero_apply, sub_eq_zero]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

/-- On a commutative group the right-invariant derivation is the opposite of the left-invariant
one. -/
theorem antipodeConj_invariantDerivation_of_isCocomm [IsCocomm k H] (x : PointDerivation k H) :
    antipodeConj k H (Published3.invariantDerivation k H x) =
      -Published3.invariantDerivation k H x := by
  refine Derivation.ext fun a => ?_
  rw [antipodeConj_invariantDerivation_apply, Derivation.neg_apply]
  change _ = -TensorProduct.rid k H ((PointDerivation.toForm k H x).lTensor H (comul a))
  conv_rhs => rw [← Coalgebra.comm_comul k a]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  | tmul u v => simp [PointDerivation.toForm_antipode]

end Ring

section Field

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A function lies in a finite-dimensional space that all translations by linear forms keep. -/
theorem exists_finite_stable_formTranslateLinear (a : H) : ∃ W : Submodule k H, a ∈ W ∧
    Module.Finite k W ∧ ∀ φ, ∀ f ∈ W, formTranslateLinear k H φ f ∈ W := by
  let T : WithConv (H →ₗ[k] k) →ₗ[k] H := (formTranslateLinear k H).flip a
  refine ⟨LinearMap.range T, ⟨1, by simp [T, formTranslateLinear_one]⟩, ?_, ?_⟩
  · let r := ℛ k a
    have := Module.Finite.span_of_finite k (r.index.finite_toSet.image r.left)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (r.left '' r.index)) ?_
    rintro _ ⟨ψ, rfl⟩
    have h : T ψ = ∑ i ∈ r.index, ψ.ofConv (r.right i) • r.left i := by
      change TensorProduct.rid k H (ψ.ofConv.lTensor H (comul a)) = _
      rw [← r.eq]
      simp
    rw [h]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro φ _ ⟨ψ, rfl⟩
    exact ⟨φ * ψ, Published3.formTranslateLinear_convMul φ ψ a⟩

/-- **Local finiteness**: a function lies in a finite-dimensional space that all right-invariant
derivations keep. -/
theorem exists_finite_stable_antipodeConj (a : H) : ∃ W : Submodule k H, a ∈ W ∧
    Module.Finite k W ∧ ∀ x, ∀ f ∈ W,
      antipodeConj k H (Published3.invariantDerivation k H x) f ∈ W := by
  obtain ⟨W, ha, hW, h⟩ := exists_finite_stable_formTranslateLinear (k := k) (antipode k a)
  refine ⟨W.map (antipode k), ⟨_, ha, antipode_antipode k a⟩, inferInstance, ?_⟩
  rintro x _ ⟨f, hf, rfl⟩
  rw [antipodeConj_apply, antipode_antipode]
  exact ⟨_, h _ f hf, rfl⟩

end Field

end ComplementaryLemmas.HbarOperators
