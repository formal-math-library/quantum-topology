/-
The left-invariant derivations of the functions on an affine group form a frame.
-/
import Canon.Published3.Hopf.InvariantDerivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The frame of left-invariant derivations

Let `H` be a commutative Hopf algebra over a field `k` whose Lie algebra, the point derivations at
the counit, is finite-dimensional, such as the functions on an affine algebraic group.  Every
derivation of `H` is in exactly one way a combination of left-invariant derivations with
coefficients in `H`.  No smoothness is needed.

A derivation `E` is recovered from the linear map `S * E`, where `S` is the antipode and `*` the
convolution.  This map satisfies the Leibniz rule at the unit, so it is a combination of point
derivations.

## Main results

* `ComplementaryLemmas.HbarOperators.frameEquiv`: `H ⊗ Lie H` is the module of derivations of `H`.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.HbarOperators

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The convolution of the identity with a linear form times a function is the translation by this
form times the function. -/
theorem id_convMul_smulRight (φ : H →ₗ[k] k) (a f : H) :
    (toConv LinearMap.id * toConv (φ.smulRight a) : WithConv (H →ₗ[k] H)).ofConv f =
      a * formTranslateLinear k H (toConv φ) f := by
  rw [LinearMap.convMul_apply]
  simp only [formTranslateLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | tmul x y => simp [mul_comm]

/-- The convolution of the antipode with a derivation satisfies the Leibniz rule at the unit. -/
theorem antipode_convMul_derivation (E : Derivation k H H) (a b : H) :
    (toConv (antipode k) * toConv (E : H →ₗ[k] H) : WithConv (H →ₗ[k] H)).ofConv (a * b) =
      counit (R := k) a •
        (toConv (antipode k) * toConv (E : H →ₗ[k] H) : WithConv (H →ₗ[k] H)).ofConv b +
      counit (R := k) b •
        (toConv (antipode k) * toConv (E : H →ₗ[k] H) : WithConv (H →ₗ[k] H)).ofConv a := by
  let T : (H →ₗ[k] H) → H ⊗[k] H →ₗ[k] H := fun F =>
    LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) F
  have hT : ∀ F c, (toConv (antipode k) * toConv F : WithConv (H →ₗ[k] H)).ofConv c =
      T F (comul c) := fun F c => rfl
  have hid : ∀ c, T LinearMap.id (comul c) = algebraMap k H (counit c) := fun c => by
    rw [← hT, LinearMap.antipode_mul_id]
    rfl
  have key : ∀ z w : H ⊗[k] H,
      T E (z * w) = T LinearMap.id z * T E w + T LinearMap.id w * T E z := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, mul_add]; ring
    | tmul x₁ x₂ =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_mul]; ring
      | tmul y₁ y₂ =>
        simp only [T, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, antipode_mul_distrib, LinearMap.id_apply,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
        ring
  rw [hT, hT, hT, Bialgebra.comul_mul, key, hid, hid, Algebra.smul_def, Algebra.smul_def]

variable [Module.Finite k (PointDerivation k H)]

/-- The functions separate a finite-dimensional Lie algebra, so they give all linear forms on it. -/
theorem toForm_flip_surjective : Function.Surjective (PointDerivation.toForm k H).flip := by
  refine LinearMap.dualMap_injective_iff.1 fun Φ Ψ h => ?_
  obtain ⟨ξ, rfl⟩ := (Module.evalEquiv k (PointDerivation k H)).surjective Φ
  obtain ⟨η, rfl⟩ := (Module.evalEquiv k (PointDerivation k H)).surjective Ψ
  exact congrArg _ (PointDerivation.ext fun a => LinearMap.congr_fun h a)

omit [Module.Finite k (PointDerivation k H)] in
/-- A linear map with the Leibniz rule at the unit is a combination of point derivations: if the
functions `f j` are dual to the basis `b` of the Lie algebra, then `δ = ∑ j, b j (·) δ (f j)`. -/
theorem eq_sum_smulRight {M : Type*} [AddCommGroup M] [Module k M] {n : Type*} [Fintype n]
    [DecidableEq n] (b : Module.Basis n k (PointDerivation k H)) {f : n → H}
    (hf : ∀ i j, PointDerivation.toForm k H (b i) (f j) = if i = j then 1 else 0) (δ : H →ₗ[k] M)
    (hδ : ∀ x y, δ (x * y) = counit (R := k) x • δ y + counit (R := k) y • δ x) :
    δ = ∑ j, (PointDerivation.toForm k H (b j)).smulRight (δ (f j)) := by
  refine LinearMap.ext fun a => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ => ?_)
  let ξ : PointDerivation k H := PointDerivation.mk (χ ∘ₗ δ) fun x y => by
    simp [hδ, mul_comm]
  have hξ : ξ = ∑ j, χ (δ (f j)) • b j := by
    rw [← b.sum_repr ξ]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • b j) ?_
    have h := congrArg (fun η => PointDerivation.toForm k H η (f j)) (b.sum_repr ξ)
    have h' : b.repr ξ j = PointDerivation.toForm k H ξ (f j) := by
      simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hf, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
    exact h'
  have h : χ (δ a) = PointDerivation.toForm k H ξ a := rfl
  rw [map_sub, h, hξ]
  simp [mul_comm]

variable (k H) in
/-- The derivation `a • x_L` of a function `a` and a tangent vector `x` at the unit with
left-invariant derivation `x_L`. -/
def frameMap : H ⊗[k] PointDerivation k H →ₗ[H] Derivation k H H :=
  LinearMap.liftBaseChange H (Published3.invariantDerivation k H : _ →ₗ[k] Derivation k H H)

omit [Module.Finite k (PointDerivation k H)] in
/-- The values of a combination of left-invariant derivations, as a convolution. -/
theorem frameMap_sum_apply {n : Type*} [Fintype n] (b : n → PointDerivation k H) (a : n → H)
    (f : H) : frameMap k H (∑ j, a j ⊗ₜ b j) f =
      (toConv LinearMap.id * toConv (∑ j, (PointDerivation.toForm k H (b j)).smulRight (a j)) :
        WithConv (H →ₗ[k] H)).ofConv f := by
  have h : ∀ s : Finset n, frameMap k H (∑ j ∈ s, a j ⊗ₜ b j) f =
      (toConv LinearMap.id * toConv (∑ j ∈ s, (PointDerivation.toForm k H (b j)).smulRight (a j)) :
        WithConv (H →ₗ[k] H)).ofConv f := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, map_add, Derivation.add_apply, ih,
        WithConv.toConv_add, mul_add, WithConv.ofConv_add, LinearMap.add_apply,
        id_convMul_smulRight]
      congr 1
  exact h Finset.univ

/-- **The left-invariant derivations form a frame** of the derivations of `H`. -/
theorem frameMap_bijective : Function.Bijective (frameMap k H) := by
  classical
  let b := Module.finBasis k (PointDerivation k H)
  choose f hf using fun j => toForm_flip_surjective (H := H) (b.coord j)
  have hf' : ∀ i j, PointDerivation.toForm k H (b i) (f j) = if i = j then 1 else 0 := fun i j =>
    (LinearMap.congr_fun (hf j) (b i)).trans (by simp [Finsupp.single_apply])
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun E => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : Fin _ → H, t = ∑ j, a j ⊗ₜ b j :=
      ⟨(Algebra.TensorProduct.basis H b).repr t, by
        conv_lhs => rw [← (Algebra.TensorProduct.basis H b).sum_repr t]
        simp [TensorProduct.smul_tmul']⟩
    have h : (toConv LinearMap.id *
        toConv (∑ j, (PointDerivation.toForm k H (b j)).smulRight (a j)) :
          WithConv (H →ₗ[k] H)) = 0 := WithConv.ofConv_injective <| LinearMap.ext fun f => by
      rw [← frameMap_sum_apply, ht]
      rfl
    have h' := congrArg (toConv (antipode k) * ·) h
    simp only [← mul_assoc, LinearMap.antipode_mul_id, one_mul, mul_zero] at h'
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := LinearMap.congr_fun (congrArg WithConv.ofConv h') (f i)
    have ha : a i = 0 := by
      simpa [hf'] using hi
    rw [ha, TensorProduct.zero_tmul]
  · let δ : WithConv (H →ₗ[k] H) := toConv (antipode k) * toConv (E : H →ₗ[k] H)
    refine ⟨∑ j, δ.ofConv (f j) ⊗ₜ b j, Derivation.ext fun g => ?_⟩
    rw [frameMap_sum_apply b, ← eq_sum_smulRight b hf' δ.ofConv (antipode_convMul_derivation E),
      WithConv.toConv_ofConv, ← mul_assoc, LinearMap.id_mul_antipode, one_mul]
    rfl

variable (k H) in
/-- **The left-invariant frame**: the derivations of `H` are `H ⊗ Lie H`. -/
def frameEquiv : H ⊗[k] PointDerivation k H ≃ₗ[H] Derivation k H H :=
  LinearEquiv.ofBijective (frameMap k H) frameMap_bijective

/-- The frame on a pure tensor. -/
theorem frameEquiv_tmul (a : H) (x : PointDerivation k H) :
    frameEquiv k H (a ⊗ₜ x) = a • Published3.invariantDerivation k H x :=
  LinearMap.liftBaseChange_tmul ..

end ComplementaryLemmas.HbarOperators
