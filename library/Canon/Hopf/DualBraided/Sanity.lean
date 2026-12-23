/-
Tests for the dual braided Hopf algebra `U`.
-/
import Canon.Hopf.DualBraided
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.BraidedAntipodeDrinfeld
import Canon.Lemmas.Hopf.RMatrixExamples

/-!
# Tests for `Hopf.dualBraidedHopf`

For `U = dualBraidedHopf hR`, the components are the action, the product, the comultiplication,
the counit and the antipode.

* `act_eq_sum`, `act_mul`, `mul_apply`, `counit_apply`: the first, second and fourth operations.
* `comul_eq_sum`, `comul_eq_sum'`: the two printed formulas for `∇`.
* `counit_comul`, `mul_lTensor_antipode_comul`: the counit laws and the antipode law.
* `antipode_of_isRibbonElement`: the printed antipode `ν κ⁻¹ γ(R'') γ(x) R'`.
* `lMinusSpan_operations`: `u` carries the restrictions of these operations.
* `trivial_rMatrix`, `sweedler_x`, `sweedler_mul`, `sweedler_comul_g`: a cocommutative example, and Sweedler's Hopf algebra, where
  `∇` and `γ_U` are not the coproduct and the antipode.
-/

namespace Hopf.DualBraidedSanity

universe u v

open TensorProduct Coalgebra HopfAlgebra

section General

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The action is `a ▷ y = ∑ a₁ y S(a₂)`. -/
theorem act_eq_sum (hR : IsUniversalRMatrix k R) (a y : A) :
    (dualBraidedHopf hR).1 a y =
      ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * y * antipode k ((ℛ k a).right i) :=
  adjoint_eq_sum a y

/-- The action is an action of the algebra `A`. -/
theorem act_mul (hR : IsUniversalRMatrix k R) (a b y : A) :
    (dualBraidedHopf hR).1 (a * b) y =
        (dualBraidedHopf hR).1 a ((dualBraidedHopf hR).1 b y) ∧
      (dualBraidedHopf hR).1 1 y = y :=
  ⟨adjoint_mul_left a b y, adjoint_one_left y⟩

/-- The product is that of `A`. -/
theorem mul_apply (hR : IsUniversalRMatrix k R) (x y : A) :
    (dualBraidedHopf hR).2.1 x y = x * y :=
  rfl

/-- The counit is that of `A`: it is multiplicative and sends `1` to `1`. -/
theorem counit_apply (hR : IsUniversalRMatrix k R) (x y : A) :
    (dualBraidedHopf hR).2.2.2.1 (x * y) =
        counit (R := k) x * counit (R := k) y ∧
      (dualBraidedHopf hR).2.2.2.1 1 = 1 :=
  ⟨Bialgebra.counit_mul x y, Bialgebra.counit_one⟩

/-- For `R = ∑ a ⊗ b`, `∇x = ∑ (b ▷ x₂) ⊗ a x₁`. -/
theorem comul_eq_sum (hR : IsUniversalRMatrix k R) (s : Finset (A × A))
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (x : A) :
    (dualBraidedHopf hR).2.2.1 x = ∑ i ∈ s, ∑ j ∈ (ℛ k x).index,
      adjoint k i.2 ((ℛ k x).right j) ⊗ₜ[k] (i.1 * (ℛ k x).left j) := by
  change dualBraidedComul R x = _
  conv_lhs => rw [hs]
  simp only [dualBraidedComul, LinearMap.comp_apply, map_sum, LinearMap.sum_apply,
    TensorProduct.mk_apply]
  conv_lhs => rw [← (ℛ k x).eq]
  simp only [map_sum, tmul_sum, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
    TensorProduct.lift.tmul, TensorProduct.comm_tmul]

/-- The second printed formula, `∇x = ∑ x₁ S(b) ⊗ (a ▷ x₂)`. -/
theorem comul_eq_sum' (hR : IsUniversalRMatrix k R) (s : Finset (A × A))
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (x : A) :
    (dualBraidedHopf hR).2.2.1 x = ∑ i ∈ s, ∑ j ∈ (ℛ k x).index,
      ((ℛ k x).left j * antipode k i.2) ⊗ₜ[k] adjoint k i.1 ((ℛ k x).right j) := by
  have hL : ∀ y w : A, (∑ i ∈ s, adjoint k i.2 y ⊗ₜ[k] (i.1 * w)) =
      ∑ i ∈ s, ∑ j ∈ s, (j.2 * y * antipode k i.2) ⊗ₜ[k] (i.1 * j.1 * w) := by
    intro y w
    let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.map LinearMap.id (LinearMap.mulRight k w) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (adjointAux k y) ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap
    have h := congrArg F hR.comul_snd
    conv_lhs at h => rw [hs]
    conv_rhs at h => rw [hs]
    simp [F, map_sum, Finset.sum_mul, Finset.mul_sum, adjoint_apply,
      Algebra.TensorProduct.tmul_mul_tmul] at h ⊢
    rw [h]
    exact Finset.sum_comm
  have hR' : ∀ y w : A, (∑ i ∈ s, (w * antipode k i.2) ⊗ₜ[k] adjoint k i.1 y) =
      ∑ i ∈ s, ∑ j ∈ s, (w * antipode k (i.2 * j.2)) ⊗ₜ[k] (i.1 * y * antipode k j.1) := by
    intro y w
    let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.map (LinearMap.mulLeft k w ∘ₗ antipode k) (adjointAux k y) ∘ₗ
        (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
    have h := congrArg F hR.comul_fst
    conv_lhs at h => rw [hs]
    conv_rhs at h => rw [hs]
    simp [F, map_sum, Finset.sum_mul, Finset.mul_sum, adjoint_apply,
      Algebra.TensorProduct.tmul_mul_tmul] at h ⊢
    rw [h]
    exact Finset.sum_comm
  have hflip : TensorProduct.comm k A A R =
      ∑ j ∈ s, antipode k j.2 ⊗ₜ[k] antipode k j.1 := by
    conv_lhs => rw [← hR.map_antipode, hs]
    simp [map_sum]
  have hc := congrArg (TensorProduct.comm k A A) (hR.mul_comul x)
  rw [comm_mul, comm_mul, TensorProduct.comm_comm] at hc
  conv_lhs at hc => rw [hs, ← (ℛ k x).eq]
  rw [hflip] at hc
  conv_rhs at hc => rw [← (ℛ k x).eq]
  rw [comul_eq_sum hR s hs, Finset.sum_comm]
  simp only [hL]
  conv_rhs => rw [Finset.sum_comm]; simp only [hR']
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun T => ((1 : A) ⊗ₜ[k] i.1) * T * (antipode k i.2 ⊗ₜ[k] (1 : A))) hc
  simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
  simp only [antipode_mul_antidistrib, mul_assoc] at h ⊢
  rw [Finset.sum_comm] at h
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact h

/-- The counit is a counit for `∇` on both sides. -/
theorem counit_comul (hR : IsUniversalRMatrix k R) (x : A) :
    TensorProduct.lid k A
        ((dualBraidedHopf hR).2.2.2.1.rTensor A ((dualBraidedHopf hR).2.2.1 x)) = x ∧
      TensorProduct.rid k A
        ((dualBraidedHopf hR).2.2.2.1.lTensor A ((dualBraidedHopf hR).2.2.1 x)) = x := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h1 : ∑ i ∈ s, counit (R := k) i.2 • i.1 = (1 : A) := by
    conv_rhs => rw [← hR.rid_counit_lTensor, hs]
    simp [map_sum]
  have h2 : ∑ i ∈ s, counit (R := k) i.1 • i.2 = (1 : A) := by
    conv_rhs => rw [← hR.lid_counit_rTensor, hs]
    simp [map_sum]
  have he : (dualBraidedHopf hR).2.2.2.1 = counit (R := k) (A := A) := rfl
  rw [comul_eq_sum hR s hs, he]
  constructor
  · simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      isAdInvariant_counit (R := k) _ _, mul_smul]
    rw [Finset.sum_comm]
    calc _ = ∑ j ∈ (ℛ k x).index, (∑ i ∈ s, counit (R := k) i.2 • i.1) *
          counit (R := k) ((ℛ k x).right j) • (ℛ k x).left j := by
          simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = x := by
          have h := congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq (ℛ k x))
          simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h
          simpa [h1] using h
  · simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Bialgebra.counit_mul, mul_smul]
    rw [Finset.sum_comm]
    calc _ = ∑ j ∈ (ℛ k x).index, adjoint k (∑ i ∈ s, counit (R := k) i.1 • i.2)
          (counit (R := k) ((ℛ k x).left j) • (ℛ k x).right j) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = x := by simp [h2, adjoint_one_left, Coalgebra.sum_counit_smul]

/-- The antipode of `U` is `z ↦ ∑ b S(a ▷ z)` for `R = ∑ a ⊗ b`. -/
theorem antipode_eq_braidedAntipode (hR : IsUniversalRMatrix k R) :
    (dualBraidedHopf hR).2.2.2.2 = braidedAntipode k R := by
  apply LinearMap.ext
  intro z
  rw [hR.braidedAntipode_apply]
  change dualBraidedAntipode R z = _
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  simp only [dualBraidedAntipode, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  congr 1
  rw [hs]
  simp [map_sum, LinearMap.sum_apply, Finset.mul_sum, antipode_mul_antidistrib]

/-- The antipode law: `m (id ⊗ γ_U) ∇x = ε(x) 1`. -/
theorem mul_lTensor_antipode_comul (hR : IsUniversalRMatrix k R) (x : A) :
    LinearMap.mul' k A
        ((dualBraidedHopf hR).2.2.2.2.lTensor A ((dualBraidedHopf hR).2.2.1 x)) =
      counit (R := k) x • 1 := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  rw [antipode_eq_braidedAntipode hR, comul_eq_sum' hR s hs]
  have hg : ∀ w y : A, ∑ i ∈ s, w * antipode k i.2 * braidedAntipode k R (adjoint k i.1 y) =
      w * antipode k y := by
    intro w y
    let M : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
      LinearMap.mulLeft k w ∘ₗ LinearMap.mul' k A ∘ₗ
        TensorProduct.map (LinearMap.mul' k A ∘ₗ (antipode k : A →ₗ[k] A).rTensor A)
          (antipode k ∘ₗ (adjoint k).flip y) ∘ₗ
        (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap
    have h := congrArg M hR.comul_snd
    conv_lhs at h => rw [hs]
    conv_rhs at h => rw [hs]
    have hb : ∀ c : A, braidedAntipode k R c =
        ∑ i ∈ s, i.2 * antipode k (adjoint k i.1 c) := by
      intro c
      conv_lhs => rw [hs]
      simp [map_sum, LinearMap.sum_apply, braidedAntipode_tmul]
    have hS : ∀ b : A, LinearMap.mul' k A ((antipode k : A →ₗ[k] A).rTensor A (comul b)) =
        algebraMap k A (counit b) := fun b => mul_antipode_rTensor_comul_apply b
    have h1 : ∑ i ∈ s, counit (R := k) i.2 • i.1 = (1 : A) := by
      conv_rhs => rw [← hR.rid_counit_lTensor, hs]
      simp [map_sum]
    have hl : M ((TensorProduct.assoc k A A A).symm
        ((comul (R := k) (A := A)).lTensor A (∑ i ∈ s, i.1 ⊗ₜ[k] i.2))) =
        w * antipode k y := by
      calc _ = w * antipode k (adjoint k (∑ i ∈ s, counit (R := k) i.2 • i.1) y) := by
            simp [M, map_sum, hS, Finset.mul_sum, LinearMap.sum_apply,
              Algebra.algebraMap_eq_smul_one]
        _ = _ := by simp [h1, adjoint_one_left]
    rw [hl] at h
    rw [h]
    simp [M, map_sum, Finset.sum_mul, Finset.mul_sum, hb, mul_assoc, adjoint_mul_left]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
  rw [Finset.sum_comm]
  simp only [hg]
  rw [sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one]

/-- In a ribbon Hopf algebra with `ν = v⁻¹` and `κ` the balancing element, the antipode is
`x ↦ ν κ⁻¹ ∑ S(b) S(x) a`. -/
theorem antipode_of_isRibbonElement {v : A} (hv : IsRibbonElement k R v) (s : Finset (A × A))
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (x : A) :
    (dualBraidedHopf hv.toIsUniversalRMatrix).2.2.2.2 x =
      Ring.inverse v * Ring.inverse (balancingElement k R v) *
        ∑ i ∈ s, antipode k i.2 * antipode k x * i.1 := by
  obtain ⟨e, he⟩ := hv.toIsUniversalRMatrix.isUnit_drinfeldElement
  obtain ⟨w, hw⟩ := hv.isUnit_ribbon
  have hu : Ring.inverse (drinfeldElement k R) =
      Ring.inverse v * Ring.inverse (balancingElement k R v) := by
    have hb : balancingElement k R v = ((e * w⁻¹ : Aˣ) : A) := by
      simp [balancingElement, ← he, ← hw]
    rw [hb, Ring.inverse_unit, ← he, ← hw, Ring.inverse_unit, Ring.inverse_unit, ← Units.val_mul,
      mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  change dualBraidedAntipode R x = _
  rw [← hu]
  simp only [dualBraidedAntipode, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  congr 1
  conv_lhs => rw [hs]
  simp [map_sum, Finset.mul_sum, antipode_mul_antidistrib]

/-- Link. The braided Hopf subalgebra `u` carries the restrictions of the operations of `U`. -/
theorem lMinusSpan_operations (hR : IsUniversalRMatrix k R) (a : A) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.1 a x = (dualBraidedHopf hR).1 a x ∧
      (lMinusSpan hR).2.2.2.1 x = (dualBraidedHopf hR).2.2.1 x ∧
      (lMinusSpan hR).2.2.2.2.2 x = (dualBraidedHopf hR).2.2.2.2 x :=
  ⟨rfl, rfl, rfl⟩

/-- For a cocommutative Hopf algebra with `R = 1 ⊗ 1` the twists disappear. -/
theorem trivial_rMatrix [Coalgebra.IsCocomm k A]
    (hR : IsUniversalRMatrix k (1 : A ⊗[k] A)) :
    (dualBraidedHopf hR).2.2.1 = comul ∧ (dualBraidedHopf hR).2.2.2.2 = antipode k := by
  have hs : (1 : A ⊗[k] A) = ∑ i ∈ ({((1 : A), (1 : A))} : Finset (A × A)), i.1 ⊗ₜ[k] i.2 := by
    simp [Algebra.TensorProduct.one_def]
  constructor
  · apply LinearMap.ext
    intro x
    rw [comul_eq_sum hR _ hs]
    simp only [Finset.sum_singleton, adjoint_one_left, one_mul]
    have h := congrArg (TensorProduct.comm k A A) (ℛ k x).eq
    rw [map_sum, Coalgebra.comm_comul] at h
    simpa using h
  · apply LinearMap.ext
    intro x
    change dualBraidedAntipode _ x = _
    simp [dualBraidedAntipode, drinfeldElement, Algebra.TensorProduct.one_def]

end General

section Sweedler

open Sweedler

/-- Sweedler's Hopf algebra with `R = (1/2) (1⊗1 + 1⊗g + g⊗1 - g⊗g)`: `∇ x = x ⊗ g + g ⊗ x`,
neither `Δ x = x ⊗ g + 1 ⊗ x` nor its opposite, `γ_U x = x`, while `S x = g x`, and the action
of `g` sends `x` to `-x`. -/
theorem sweedler_x
    (hR : IsUniversalRMatrix ℚ (rMatrix (1 / 2 : ℚ) 0)) :
    (dualBraidedHopf hR).2.2.1 x = x ⊗ₜ[ℚ] g + g ⊗ₜ[ℚ] x ∧
      (dualBraidedHopf hR).2.2.2.2 x = x ∧
      (dualBraidedHopf hR).1 g x = -x := by
  refine ⟨?_, ?_, ?_⟩
  · change dualBraidedComul _ x = _
    simp [dualBraidedComul, rMatrix, Sweedler.rTensor, map_sum, adjoint_apply,
      TensorProduct.smul_tmul', TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.sub_tmul, Algebra.TensorProduct.one_def, TensorProduct.neg_tmul]
    module
  · have hu : Ring.inverse (drinfeldElement ℚ (rMatrix (1 / 2 : ℚ) 0)) = (g : Sweedler ℚ) := by
      have h : drinfeldElement ℚ (rMatrix (1 / 2 : ℚ) 0) = (g : Sweedler ℚ) :=
        mul'_comm_lTensor_antipode_rMatrix (by norm_num) 0
      rw [h]
      exact Ring.inverse_unit ⟨g, g, g_mul_g, g_mul_g⟩
    change dualBraidedAntipode _ x = _
    simp only [dualBraidedAntipode, LinearMap.comp_apply, LinearMap.mulLeft_apply, hu]
    simp [rMatrix, Sweedler.rTensor, mul_add, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul]
    ext <;> norm_num
  · change adjoint ℚ g x = _
    rw [adjoint_of_isGroupLikeElem isGroupLikeElem_g]
    simp

/-- In the same example the product of `x` and `g`, in this order, is `-(g x)`, as in Sweedler's
Hopf algebra and not as in the opposite algebra. -/
theorem sweedler_mul (hR : IsUniversalRMatrix ℚ (rMatrix (1 / 2 : ℚ) 0)) :
    (dualBraidedHopf hR).2.1 x g = -(g * x) := by
  change (x : Sweedler ℚ) * g = -(g * x)
  ext <;> simp

/-- For the R-matrix with parameter `1`, which differs from its flip, `∇ g = g ⊗ g + 2 x ⊗ x`:
the two legs of `R` have their places. -/
theorem sweedler_comul_g (hR : IsUniversalRMatrix ℚ (rMatrix (1 / 2 : ℚ) 1)) :
    (dualBraidedHopf hR).2.2.1 g = g ⊗ₜ[ℚ] g + (2 : ℚ) • (x ⊗ₜ[ℚ] x) := by
  change dualBraidedComul _ g = _
  simp [dualBraidedComul, rMatrix, Sweedler.rTensor, adjoint_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_add,
    Algebra.TensorProduct.one_def, TensorProduct.neg_tmul]
  simp only [← TensorProduct.smul_tmul']
  module

/-- The example of `sweedler_x` is a universal R-matrix, so it is an instance of `U`. -/
theorem exists_isUniversalRMatrix_sweedler :
    IsUniversalRMatrix ℚ (rMatrix (1 / 2 : ℚ) 0) :=
  (isTriangular_rMatrix (by norm_num) 0).toIsUniversalRMatrix

end Sweedler

end Hopf.DualBraidedSanity
