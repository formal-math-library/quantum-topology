/-
Tests for 3-modular Hopf algebras.
-/
import Canon.Hopf.ThreeModular
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.ThreeModular
import Canon.Lemmas.Hopf.ThreeModularCompletion
import Canon.Lemmas.Hopf.TwistElement
import Canon.Lemmas.Hopf.TwistForm
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.Lemmas.Hopf.NicholsTwo
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `Hopf.IsThreeModular`

Examples of 3-modular Hopf algebras: the group algebra of a finite group with the trivial
R-matrix and `κ = 1`, which is not factorizable; the group algebra of the group of order two
with its non-trivial triangular structure and `κ = g`; the group algebra of `ℤ/2 × ℤ/2` with the
R-matrix of the quantum double of the group of order two, which is factorizable; the group
algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity and `κ = 1`, which is
factorizable with a monodromy that is not an involution; Nichols' eight-dimensional Hopf
algebra `E(2)` with a non-triangular R-matrix `R_s`, `s ≠ 0`, and `κ = c`, which is not
semisimple, not factorizable, and whose antipode does not square to the identity, so that its
left integral is not a trace; there `(R_s, κ)` is 3-modular exactly when `κ = c` and `s ≠ 0`.
Non-examples: the group of order two with its non-trivial triangular structure and `κ = 1`,
where the twist element `g` is not in the monodromy subspace; the group algebra of `ℤ/3` with
`κ = g`, where `κ² = u S(u)⁻¹` fails; Sweedler's four-dimensional Hopf algebra and `E(2)` with
a triangular structure, where the monodromy vanishes on every left integral; a group algebra
with `κ = -1`, which is not group-like; the zero two-tensor.

General properties: the axioms on the coend `∫ X ⊗ X∨` of the modules are those on the dual space
(`Hopf.isThreeModular_iff_twoSidedIntegral`, used throughout); values of the monodromy and the twist; the
annihilator `Ann ω` is the kernel of `l⁻` and consists of the forms that vanish on the monodromy
subspace, it is `0` for a factorizable `R` and the kernel of evaluation at `1` when
`R₁₂ R₂₁ = 1`; `ε` is a unit of the product of the coend, which for the trivial R-matrix is
convolution; the monodromy subspace is the smallest
subspace `U` with `R₁₂ R₂₁ ∈ U ⊗ A`, it is everything exactly for a factorizable `R`, and it is
the line of `1` when `R₁₂ R₂₁ = 1`; the twist element of a ribbon Hopf algebra `(A, R, κ)` is
central, it is the inverse of `u κ⁻¹`, it is given by the four formulas of Kauffman and Radford,
and `ε(ν) = 1`, `S(ν) = ν`, `Δ(ν) = R₂₁ R₁₂ (ν ⊗ ν)`; a 3-modular Hopf algebra is a ribbon Hopf
algebra with ribbon element `u κ⁻¹` and balancing element `κ`, and it is unimodular; it has a
left integral in the sense of `Hopf.IsLeftIntegralOn` with the properties of Theorem 3.7.3, and
every nonzero left integral on `A` has them; the element `ν` of a 3-modular Hopf algebra is the
inverse of the ribbon element and lies in every subspace `V` with `R₁₂ R₂₁ ∈ V ⊗ A`; the
definition is equivalent to: ribbon, `ν` in every such `V`, unimodular, and the monodromy
nonzero on every nonzero left integral; a factorizable ribbon Hopf algebra is 3-modular and
unimodular, with no further hypothesis.

The definition agrees with the general notion of a 3-modular category: over a field in which every
element is a square, a ribbon Hopf algebra is 3-modular exactly when its category of modules is
3-modular in the sense of `TensorCat.IsThreeModular`, for any cocompletion of this category
(`Hopf.isThreeModular_iff_modules`).
-/

namespace Hopf

open TensorProduct HopfAlgebra

section General

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-! ### The monodromy and the twist element -/

/-- The monodromy of a pure tensor `a ⊗ b` is `a b ⊗ b a`: the flipped copy stands on the
right. -/
theorem monodromy_tmul (a b : A) : monodromy k (a ⊗ₜ[k] b) = (a * b) ⊗ₜ[k] (b * a) := by
  rw [monodromy, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The flip of the monodromy `R₁₂ R₂₁` is `R₂₁ R₁₂`, the two-tensor of the factorizability
condition. -/
theorem comm_monodromy (R : A ⊗[k] A) :
    TensorProduct.comm k A A (monodromy k R) = TensorProduct.comm k A A R * R :=
  comm_mul_comm R

/-- The twist element of a pure tensor `a ⊗ b` is `b κ a`. -/
theorem twistElement_tmul (a b κ : A) : twistElement k (a ⊗ₜ[k] b) κ = b * κ * a := by
  rw [twistElement, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.mul'_apply, mul_one]

/-- The twist element is additive in the two-tensor. -/
theorem twistElement_add (R R' : A ⊗[k] A) (κ : A) :
    twistElement k (R + R') κ = twistElement k R κ + twistElement k R' κ := by
  rw [twistElement, map_add, add_mul, map_add]
  rfl

/-! ### The twist element of a ribbon Hopf algebra -/

/-- For a universal R-matrix `R` with Drinfeld element `u = ∑ S(R'') R'` and a pivotal element
`κ`, the twist element `ν` is the inverse of `u κ⁻¹`. -/
theorem twistElement_eq_inverse {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ) :
    twistElement k R κ = Ring.inverse (drinfeldElement k R * antipode k κ) :=
  hR.mul'_comm_mul_tmul_one hκ

/-- `ν⁻¹ = ∑ S(R'') R' κ⁻¹`: the twist element is a two-sided inverse of `u κ⁻¹`. -/
theorem twistElement_mul_drinfeldElement_mul_antipode {R : A ⊗[k] A} {κ : A}
    (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ) :
    twistElement k R κ * (drinfeldElement k R * antipode k κ) = 1 ∧
      drinfeldElement k R * antipode k κ * twistElement k R κ = 1 := by
  have hv := hR.isUnit_drinfeldElement_mul_antipode hκ
  rw [twistElement_eq_inverse hR hκ]
  exact ⟨Ring.inverse_mul_cancel _ hv, Ring.mul_inverse_cancel _ hv⟩

/-- `ν⁻¹ = ∑ R' S(R'') κ` for a ribbon Hopf algebra `(A, R, κ)`. -/
theorem twistElement_mul_mulAntipode_mul {R : A ⊗[k] A} {κ : A}
    (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    twistElement k R κ * (mulAntipode k R * κ) = 1 := by
  have h2 : antipode k (drinfeldElement k R) * κ = κ * antipode k (drinfeldElement k R) := by
    have h3 := congrArg (antipode k) (hR.drinfeldElement_mul_antipode_pivotal hκ)
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hκ.antipode_antipode_self] at h3
    exact h3.symm
  have h4 : antipode k (drinfeldElement k R) * antipode k κ =
      antipode k κ * antipode k (drinfeldElement k R) := by
    have h5 := congrArg (antipode k) (hR.drinfeldElement_mul_pivotal hκ)
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib] at h5
    exact h5.symm
  have h1 : mulAntipode k R * κ = drinfeldElement k R * antipode k κ := by
    calc mulAntipode k R * κ = κ * antipode k (drinfeldElement k R) := by
          rw [← hR.antipode_drinfeldElement, h2]
      _ = κ * κ * (antipode k κ * antipode k (drinfeldElement k R)) := by
          rw [mul_assoc, ← mul_assoc κ (antipode k κ), hκ.mul_antipode_cancel, one_mul]
      _ = drinfeldElement k R * antipode k κ := by rw [← h4, ← mul_assoc, hsq]
  rw [h1]
  exact (twistElement_mul_drinfeldElement_mul_antipode hR hκ).1

/-- `ε(ν) = 1` for the twist element `ν` of a ribbon Hopf algebra `(A, R, κ)`. -/
theorem counit_twistElement {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    Coalgebra.counit (R := k) (twistElement k R κ) = 1 := by
  rw [twistElement_eq_inverse hR hκ]
  exact (hR.isRibbonElement_of_isPivotalElem hκ hsq).counit_inverse

/-- `S(ν) = ν` for the twist element `ν` of a ribbon Hopf algebra `(A, R, κ)`. -/
theorem antipode_twistElement {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    antipode k (twistElement k R κ) = twistElement k R κ := by
  rw [twistElement_eq_inverse hR hκ]
  exact (hR.isRibbonElement_of_isPivotalElem hκ hsq).antipode_inverse

/-- `Δ(ν) = R₂₁ R₁₂ (ν ⊗ ν)` for the twist element `ν` of a ribbon Hopf algebra `(A, R, κ)`. -/
theorem comul_twistElement {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    Coalgebra.comul (R := k) (twistElement k R κ) =
      TensorProduct.comm k A A R * R * (twistElement k R κ ⊗ₜ[k] twistElement k R κ) := by
  rw [twistElement_eq_inverse hR hκ]
  exact (hR.isRibbonElement_of_isPivotalElem hκ hsq).comul_inverse

/-- The four formulas for the twist element of a ribbon Hopf algebra `(A, R, κ)`:
`ν = ∑ R'' κ R'` is also `∑ S²(R') R'' κ⁻¹`, `∑ R'' S²(R') κ` and `∑ R' κ⁻¹ R''`. -/
theorem twistElement_eq {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    twistElement k R κ =
        LinearMap.mul' k A ((antipode k ∘ₗ antipode k).rTensor A R) * antipode k κ ∧
      twistElement k R κ = drinfeldInvMap k R * κ ∧
      twistElement k R κ = LinearMap.mul' k A (R * antipode k κ ⊗ₜ[k] (1 : A)) := by
  obtain ⟨h1, h2, h3⟩ := hR.mul'_comm_mul_tmul_one_eq hκ hsq
  exact ⟨h3, h1, h2⟩

/-! ### The monodromy subspace -/

/-- Every subspace `V` of `A` with `R₁₂ R₂₁ ∈ V ⊗ A` contains the monodromy subspace. -/
theorem monodromySubspace_le_of_mem_range {R : A ⊗[k] A} (V : Submodule k A)
    (h : monodromy k R ∈ LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[k] A))) :
    monodromySubspace k R ≤ V := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨Y, hY⟩ := h
  rw [← hY]
  have key : ∀ Z : V ⊗[k] A, TensorProduct.rid k A (f.lTensor A
      (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[k] A) Z)) ∈ V := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul v a =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        LinearMap.id_apply, Submodule.subtype_apply]
      exact V.smul_mem _ v.2
    | add x y hx hy =>
      simp only [map_add]
      exact V.add_mem hx hy
  exact key Y

/-- In finite dimension the monodromy `R₁₂ R₂₁` lies in `U ⊗ A` for the monodromy subspace
`U`; so `U` is the smallest subspace with this property. -/
theorem monodromy_mem_range_map_subtype [Module.Finite k A] (R : A ⊗[k] A) :
    monodromy k R ∈ LinearMap.range
      (TensorProduct.map (monodromySubspace k R).subtype (LinearMap.id : A →ₗ[k] A)) := by
  let b := Module.Free.chooseBasis k A
  rw [← sum_contractSnd_coord_tmul b (monodromy k R)]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact ⟨(⟨contractSnd k (monodromy k R) (b.coord i), ⟨b.coord i, rfl⟩⟩ :
    monodromySubspace k R) ⊗ₜ[k] b i, rfl⟩

/-- For a universal R-matrix `R`, the monodromy subspace is the whole algebra exactly when `R`
is factorizable. -/
theorem monodromySubspace_eq_top_iff [Module.Finite k A] {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : monodromySubspace k R = ⊤ ↔ IsFactorizable k R := by
  classical
  constructor
  · intro h
    have hsurj : Function.Surjective (contractSnd k (monodromy k R)) := by
      intro x
      have hx : x ∈ monodromySubspace k R := by rw [h]; trivial
      exact hx
    have hbij : Function.Bijective (contractSnd k (monodromy k R)) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := k) (V := A))).mpr hsurj, hsurj⟩
    obtain ⟨b, hb⟩ := exists_basis_of_bijective_contractSnd (Module.Free.chooseBasis k A) hbij
    rw [isFactorizable_iff_bijective_contractSnd hR, ← comm_monodromy, hb, map_sum]
    simp only [TensorProduct.comm_tmul]
    exact bijective_contractSnd_sum_basis _ b
  · intro hF
    exact eq_top_iff.mpr fun x _ => hF.surjective_contractSnd_mul_comm x

/-- If `R₁₂ R₂₁ = 1`, the monodromy subspace is the line spanned by `1`. -/
theorem monodromySubspace_eq_span_one {R : A ⊗[k] A} (h : monodromy k R = 1) :
    monodromySubspace k R = Submodule.span k {(1 : A)} := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [h, contractSnd_apply, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨Coalgebra.counit, ?_⟩
    rw [h, contractSnd_apply, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, Bialgebra.counit_one, one_smul]

/-! ### The annihilator of the monodromy form and the product dual to `∇` -/

/-- If `R₁₂ R₂₁ = 1`, the annihilator of the monodromy form consists of the forms with
`f 1 = 0`. -/
theorem mem_monodromyAnnihilator_iff_of_eq_one {R : A ⊗[k] A} (h : monodromy k R = 1)
    (f : Module.Dual k A) : f ∈ monodromyAnnihilator k R ↔ f 1 = 0 := by
  rw [monodromyAnnihilator_eq_dualAnnihilator, monodromySubspace_eq_span_one h,
    Submodule.mem_dualAnnihilator]
  refine ⟨fun hf => hf 1 (Submodule.mem_span_singleton_self 1), fun hf x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hf, smul_zero]

/-- The annihilator of the monodromy form is the kernel of
`l⁻ : f ↦ (f ∘ S⁻¹ ⊗ id) (R₂₁ R₁₂)`, formula (3.6.1). -/
theorem mem_monodromyAnnihilator_iff_lMinus {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (f : Module.Dual k A) :
    f ∈ monodromyAnnihilator k R ↔ TensorProduct.lid k A
      ((f ∘ₗ hR.antipodeSymm.toLinearMap).rTensor A (TensorProduct.comm k A A R * R)) = 0 := by
  have hSS : ∀ a, hR.antipodeSymm (antipode k a) = a := fun a =>
    (LinearEquiv.ofBijective (antipode k) hR.antipode_bijective).symm_apply_apply a
  have hM : TensorProduct.map (antipode k) (antipode k) (monodromy k R) =
      TensorProduct.comm k A A R * R := by
    rw [monodromy, map_antipode_mul, hR.map_antipode,
      show TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A R) =
        TensorProduct.comm k A A R from by
          rw [TensorProduct.map_comm, hR.map_antipode]]
  have key : ∀ Z : A ⊗[k] A, TensorProduct.lid k A ((f ∘ₗ hR.antipodeSymm.toLinearMap).rTensor A
      (TensorProduct.map (antipode k) (antipode k) Z)) =
      antipode k (TensorProduct.lid k A (f.rTensor A Z)) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hSS]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← hM, key, map_eq_zero_iff _ hR.antipode_bijective.1]
  rfl

/-- For a factorizable `R` the monodromy form is non-degenerate: its annihilator is `0`. -/
theorem monodromyAnnihilator_eq_bot_of_isFactorizable [Module.Finite k A] {R : A ⊗[k] A}
    (hF : IsFactorizable k R) : monodromyAnnihilator k R = ⊥ := by
  rw [monodromyAnnihilator_eq_dualAnnihilator,
    (monodromySubspace_eq_top_iff hF.toIsUniversalRMatrix).mpr hF, Submodule.dualAnnihilator_top]

/-- The counit `ε` is a two-sided unit for the product of linear forms dual to `∇`. -/
theorem dualBraidedComul_counit {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    TensorProduct.lid k A
        ((Coalgebra.counit (R := k) (A := A)).rTensor A (dualBraidedComul R x)) = x ∧
      TensorProduct.rid k A
        ((Coalgebra.counit (R := k) (A := A)).lTensor A (dualBraidedComul R x)) = x := by
  rw [hR.lid_rTensor_dualBraidedComul (isAdInvariant_counit),
    hR.rid_lTensor_dualBraidedComul (isAdInvariant_counit), and_self,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- The counit `ε` is the unit of the product of the coend. -/
theorem coendMul_counit {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (f : Module.Dual k A) :
    coendMul R f Coalgebra.counit = f ∧ coendMul R Coalgebra.counit f = f := by
  constructor <;> ext x
  · rw [coendMul_apply_eq_apply_lid, (dualBraidedComul_counit hR x).1]
  · rw [coendMul_apply_eq_apply_rid, (dualBraidedComul_counit hR x).2]

/-- For the trivial R-matrix the product of the coend is the convolution product of linear forms,
with the factors in their order. -/
theorem coendMul_one (f g : Module.Dual k A) (x : A) :
    coendMul (1 : A ⊗[k] A) f g x =
      LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul x)) := by
  simp only [coendMul, dualBraidedComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, Algebra.TensorProduct.one_def]
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [adjoint_one_left, mul_comm (g _)]
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

/-! ### 3-modular Hopf algebras are unimodular ribbon Hopf algebras -/

variable [Module.Finite k A]

/-- A 3-modular Hopf algebra has a left integral `σ` on it with `σ (x y) = σ (y S² x)` and
`(σ ⊗ id) (R₁₂ R₂₁) ≠ 0`. -/
theorem exists_isLeftIntegralOn_of_isThreeModular {R : A ⊗[k] A} {κ : A}
    (h : IsThreeModular k R κ) :
    ∃ σ : A →ₗ[k] k, IsLeftIntegralOn k σ ∧
      (∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
      TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0 :=
  h.exists_leftIntegral

/-- Conversely, a ribbon Hopf algebra `(A, R, κ)` whose twist element lies in the monodromy
subspace is 3-modular as soon as some left integral `σ` on `A`, in the sense of
`Hopf.IsLeftIntegralOn`, has `σ (x y) = σ (y S² x)` and `(σ ⊗ id) (R₁₂ R₂₁) ≠ 0`. -/
theorem isThreeModular_of_isLeftIntegralOn {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R)
    (hν : twistElement k R κ ∈ monodromySubspace k R) {σ : A →ₗ[k] k}
    (hσ : IsLeftIntegralOn k σ)
    (hc : ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x)))
    (hne : TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0) : IsThreeModular k R κ :=
  IsThreeModular.of_leftIntegral hR hκ hsq hν ⟨σ, hσ, hc, hne⟩

/-- A 3-modular Hopf algebra `(A, R, κ)` is a ribbon Hopf algebra in the sense of Reshetikhin
and Turaev: `v = u κ⁻¹` is a ribbon element for `R`, and `κ` is its balancing element
`u v⁻¹`. -/
theorem isRibbonElement_of_isThreeModular {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ) :
    IsRibbonElement k R (drinfeldElement k R * antipode k κ) ∧
      balancingElement k R (drinfeldElement k R * antipode k κ) = κ :=
  ⟨h.toIsUniversalRMatrix.isRibbonElement_of_isPivotalElem h.toIsPivotalElem h.sq_mul_antipode,
    h.toIsUniversalRMatrix.balancingElement_drinfeldElement_mul_antipode h.toIsPivotalElem⟩

/-- A 3-modular Hopf algebra is unimodular: the rule `σ (x y) = σ (y S² x)` for a nonzero left
integral says so. -/
theorem isUnimodular_of_isThreeModular {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ) :
    IsUnimodular k A := by
  obtain ⟨σ, hσ, hc, hne⟩ := h.exists_leftIntegral
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hne (by rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero])
  exact (isUnimodular_iff_isLeftIntegralOn_mul_comm hσ hσ0).mpr hc

/-- In Theorem 3.7.3 any nonzero left integral on `A` will do: all of them
satisfy `σ (x y) = σ (y S² x)` and `(σ ⊗ id)(R₁₂ R₂₁) ≠ 0`. -/
theorem isThreeModular_forall_integral {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ)
    {σ : A →ₗ[k] k} (hσ : IsLeftIntegralOn k σ) (hσ0 : σ ≠ 0) :
    (∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
      TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0 := by
  obtain ⟨τ, hτ, hc, hne⟩ := h.exists_leftIntegral
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    exact hne (by rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero])
  obtain ⟨c, rfl⟩ := hσ.exists_eq_smul hσ0 hτ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hτ0 (zero_smul _ _)
  refine ⟨fun x y => ?_, fun h0 => hne ?_⟩
  · have := hc x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    exact mul_left_cancel₀ hc0 this
  · rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, h0, smul_zero]

/-- The element `ν = ∑ R'' κ R'` of a 3-modular Hopf algebra `(A, R, κ)` is the inverse of the
ribbon element `v = u κ⁻¹`: it is a two-sided inverse of `v`, it is central, `ε(ν) = 1`,
`S(ν) = ν` and `Δ(ν) = R₂₁ R₁₂ (ν ⊗ ν)`. -/
theorem IsThreeModular.twistElement_spec {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ) :
    twistElement k R κ * (drinfeldElement k R * antipode k κ) = 1 ∧
      drinfeldElement k R * antipode k κ * twistElement k R κ = 1 ∧
      (∀ x : A, twistElement k R κ * x = x * twistElement k R κ) ∧
      Coalgebra.counit (R := k) (twistElement k R κ) = 1 ∧
      antipode k (twistElement k R κ) = twistElement k R κ ∧
      Coalgebra.comul (R := k) (twistElement k R κ) =
        TensorProduct.comm k A A R * R * (twistElement k R κ ⊗ₜ[k] twistElement k R κ) :=
  have hR := h.toIsUniversalRMatrix
  have hκ := h.toIsPivotalElem
  ⟨(twistElement_mul_drinfeldElement_mul_antipode hR hκ).1,
    (twistElement_mul_drinfeldElement_mul_antipode hR hκ).2, twistElement_central hR hκ,
    counit_twistElement hR hκ h.sq_mul_antipode, antipode_twistElement hR hκ h.sq_mul_antipode,
    comul_twistElement hR hκ h.sq_mul_antipode⟩

/-- The formulas for the element `ν` of a 3-modular Hopf algebra `(A, R, κ)`: `ν = ∑ R'' κ R'` is
also `∑ S²(R') R'' κ⁻¹`, `∑ R'' S²(R') κ` and `∑ R' κ⁻¹ R''`, and its inverse is
`∑ R' S(R'') κ`. -/
theorem IsThreeModular.twistElement_formulas {R : A ⊗[k] A} {κ : A}
    (h : IsThreeModular k R κ) :
    twistElement k R κ =
        LinearMap.mul' k A ((antipode k ∘ₗ antipode k).rTensor A R) * antipode k κ ∧
      twistElement k R κ =
        LinearMap.mul' k A
          (TensorProduct.comm k A A ((antipode k ∘ₗ antipode k).rTensor A R)) * κ ∧
      twistElement k R κ = LinearMap.mul' k A (R * antipode k κ ⊗ₜ[k] (1 : A)) ∧
      twistElement k R κ * (LinearMap.mul' k A ((antipode k).lTensor A R) * κ) = 1 :=
  have hR := h.toIsUniversalRMatrix
  have hκ := h.toIsPivotalElem
  have h3 := Hopf.twistElement_eq hR hκ h.sq_mul_antipode
  ⟨h3.1, h3.2.1, h3.2.2, twistElement_mul_mulAntipode_mul hR hκ h.sq_mul_antipode⟩

/-- Condition (M2) in the words of the source: in a 3-modular Hopf algebra `(A, R, κ)` the
element `ν = ∑ R'' κ R'` lies in every subspace `V` of `A` with `R₁₂ R₂₁ ∈ V ⊗ A`. -/
theorem IsThreeModular.twistElement_mem_of_monodromy_mem_range {R : A ⊗[k] A} {κ : A}
    (h : IsThreeModular k R κ) (V : Submodule k A)
    (hV : monodromy k R ∈
      LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[k] A))) :
    twistElement k R κ ∈ V :=
  monodromySubspace_le_of_mem_range V hV h.twistElement_mem

/-- Theorem 3.7.3 with the remark after it: `(A, R, κ)` is 3-modular exactly when it is a ribbon
Hopf algebra (`R` is a universal R-matrix, `κ` is group-like with `κ x κ⁻¹ = S² x`, and
`κ² S(u) = u`), the element `ν = ∑ R'' κ R'` lies in every subspace `V` with
`R₁₂ R₂₁ ∈ V ⊗ A`, the algebra is unimodular, and the monodromy does not vanish on any nonzero
left integral `σ` on `A`: `(σ ⊗ id)(R₁₂ R₂₁) ≠ 0`. -/
theorem isThreeModular_iff_isUnimodular {R : A ⊗[k] A} {κ : A} :
    IsThreeModular k R κ ↔
      IsUniversalRMatrix k R ∧ IsPivotalElem k κ ∧
        κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R ∧
        (∀ V : Submodule k A, monodromy k R ∈
            LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[k] A)) →
          twistElement k R κ ∈ V) ∧
        IsUnimodular k A ∧
        ∀ σ : A →ₗ[k] k, IsLeftIntegralOn k σ → σ ≠ 0 →
          TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.toIsUniversalRMatrix, h.toIsPivotalElem, h.sq_mul_antipode,
      h.twistElement_mem_of_monodromy_mem_range, isUnimodular_of_isThreeModular h,
      fun σ hσ hσ0 => (isThreeModular_forall_integral h hσ hσ0).2⟩
  · rintro ⟨hR, hκ, hsq, hV, hU, hne⟩
    obtain ⟨σ, hσ0, hσ⟩ := exists_isLeftIntegralOn_ne_zero k A
    exact isThreeModular_of_isLeftIntegralOn hR hκ hsq
      (hV _ (monodromy_mem_range_map_subtype R)) hσ (hσ.mul_comm hU) (hne σ hσ hσ0)

/-- A factorizable ribbon Hopf algebra `(A, R, κ)` is 3-modular. Unimodularity is not a
hypothesis: every left integral on a factorizable ribbon Hopf algebra is invariant under the
adjoint action, hence satisfies `σ (x y) = σ (y S² x)`. -/
theorem isThreeModular_of_isFactorizable {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R)
    (hF : IsFactorizable k R) : IsThreeModular k R κ := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_isLeftIntegralOn_ne_zero k A
  have hv := hR.isRibbonElement_of_isPivotalElem hκ hsq
  exact isThreeModular_of_isLeftIntegralOn hR hκ hsq (hF.surjective_contractSnd_mul_comm _) hσ
    (hv.isAdInvariant_of_isLeftIntegralOn hF hσ).apply_mul_comm
    (hF.lid_rTensor_mul_comm_ne_zero hσ0)

/-- In terms of a ribbon element `v` with balancing element `g = u v⁻¹`: a factorizable ribbon
Hopf algebra `(A, R, v)` gives the 3-modular Hopf algebra `(A, R, g)`; in particular it is
unimodular. -/
theorem isThreeModular_balancingElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) :
    IsThreeModular k R (balancingElement k R v) ∧ IsUnimodular k A :=
  have h := isThreeModular_of_isFactorizable hv.toIsUniversalRMatrix
    hv.isPivotalElem_balancingElement hv.balancingElement_mul_self_mul_antipode hF
  ⟨h, isUnimodular_of_isThreeModular h⟩

end General

section Modules

open CategoryTheory MonoidalCategory

universe u v w

attribute [local instance] FDRep.rigidCategory

/-- Let `(A, R, κ)` be a finite-dimensional ribbon Hopf algebra over a field in which every element
is a square, and let `θ` be the twist of its category of modules, the action of `ν`.  Then
`(A, R, κ)` is 3-modular exactly when the category of modules is a 3-modular category, for any
cocompletion `ι` of it. -/
theorem isThreeModular_iff_modules {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] (hk : ∀ a : k, IsSquare a) {R : A ⊗[k] A} {κ : A}
    (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A))
    (hθ : ∀ X : FDRep k A, (θ.hom.app X).1 = X.ρ (twistElement k R κ))
    {D : Type w} [Category.{v} D] [MonoidalCategory D] [Abelian D] (ι : FDRep k A ⥤ D)
    [ι.Monoidal] (hι : letI := FDRep.braidedCategory hR; TensorCat.IsCocompletion ι) :
    letI := FDRep.braidedCategory hR
    IsThreeModular k R κ ↔
      ∃ (F : D) (i : ∀ X : FDRep k A, ι.obj (X ⊗ (ᘁX : FDRep k A)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D)
        (f : D) (π : F ⟶ f) (μ : 𝟙_ D ⟶ f) (l : kˣ),
        TensorCat.IsThreeModular k ι θ F i ω π μ l := by
  obtain rfl : θ = FDRep.twist (hR.isRibbonElement_of_isPivotalElem hκ hsq) :=
    Iso.ext <| NatTrans.ext <| funext fun X => FDRep.hom_ext <| by
      rw [hθ, twistElement_eq_inverse hR hκ]
      rfl
  exact isThreeModular_iff_exists_isThreeModular hk hR hκ hsq ι hι

end Modules

section Examples

variable {k : Type*} [Field k]

/-! ### Group algebras with the trivial R-matrix -/

/-- The group algebra of a finite group, with the trivial R-matrix `1 ⊗ 1` and `κ = 1`, is
3-modular: the twist element is `1`, and the coefficient of the unit of the group is a left
integral with value `1` on the monodromy `1 ⊗ 1`. -/
theorem isThreeModular_groupAlgebra_one (G : Type*) [Group G] [Finite G] :
    IsThreeModular k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) 1 := by
  have hR : IsUniversalRMatrix k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) :=
    isUniversalRMatrix_one_iff.mpr fun x => Coalgebra.comm_comul k x
  have hκ : IsPivotalElem k (1 : MonoidAlgebra k G) :=
    isPivotalElem_one_iff.mpr isInvolutory_groupAlgebra
  have hu : drinfeldElement k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) = 1 := by
    rw [drinfeldElement_eq, Algebra.TensorProduct.one_def, drinfeldMap_tmul, antipode_one,
      one_mul]
  have hM : monodromy k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) = 1 := by
    rw [Algebra.TensorProduct.one_def, monodromy_tmul, one_mul]
  have hsq : (1 : MonoidAlgebra k G) * 1 * antipode k
      (drinfeldElement k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)) =
      drinfeldElement k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) := by
    rw [hu, antipode_one, mul_one, mul_one]
  have htw : twistElement k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) 1 ∈
      monodromySubspace k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) := by
    rw [monodromySubspace_eq_span_one hM, Algebra.TensorProduct.one_def, twistElement_tmul,
      one_mul, one_mul]
    exact Submodule.mem_span_singleton_self 1
  have hσ : IsLeftIntegralOn k (coeffOne k G) := isLeftIntegralOn_coeffOne
  have hc : ∀ x y : MonoidAlgebra k G, coeffOne k G (x * y) =
      coeffOne k G (y * antipode k (antipode k x)) := hσ.mul_comm isUnimodular_groupAlgebra
  have hne : TensorProduct.lid k (MonoidAlgebra k G) ((coeffOne k G).rTensor (MonoidAlgebra k G)
      (monodromy k (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G))) ≠ 0 := by
    rw [hM, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      coeffOne_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, one_smul]
    exact one_ne_zero
  exact isThreeModular_of_isLeftIntegralOn hR hκ hsq htw hσ hc hne

/-- The trivial R-matrix `1 ⊗ 1` on the group algebra of the group of order two is not
factorizable, although that group algebra is 3-modular: 3-modularity is weaker than
factorizability. -/
theorem not_isFactorizable_cyclicTwo_one :
    ¬ IsFactorizable k (1 : MonoidAlgebra k ℤˣ ⊗[k] MonoidAlgebra k ℤˣ) := by
  intro hF
  obtain ⟨c, hc⟩ := hF.exists_eq_smul_one (by rw [comm_one, one_mul]) (MonoidAlgebra.of k ℤˣ (-1))
  have h' := congrArg ((MonoidAlgebra.basis ℤˣ k).coord (-1)) hc
  have e1 : (MonoidAlgebra.basis ℤˣ k).coord (-1) (1 : MonoidAlgebra k ℤˣ) = 0 := by
    rw [← map_one (MonoidAlgebra.of k ℤˣ), MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have e2 : (MonoidAlgebra.basis ℤˣ k).coord (-1) (MonoidAlgebra.of k ℤˣ (-1)) = 1 := by
    rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [map_smul, e1, e2, smul_zero] at h'
  exact one_ne_zero h'

/-- No Hopf algebra is 3-modular with `κ = -1` when `2 ≠ 0` in `k`: `-1` is not group-like,
although it satisfies `κ x κ⁻¹ = x` and `κ² = 1`. -/
theorem not_isThreeModular_neg_one {A : Type*} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (h2 : (2 : k) ≠ 0) (R : A ⊗[k] A) : ¬ IsThreeModular k R (-1) := by
  intro H
  have h1 := H.toIsPivotalElem.counit_eq_one
  rw [map_neg, Bialgebra.counit_one] at h1
  exact h2 (by linear_combination -h1)

/-- The zero two-tensor is not part of a 3-modular structure: it is not a universal
R-matrix. -/
theorem not_isThreeModular_zero {A : Type*} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (κ : A) : ¬ IsThreeModular k (0 : A ⊗[k] A) κ := by
  intro H
  have h1 := H.toIsUniversalRMatrix.counit_drinfeldElement
  rw [drinfeldElement_eq, map_zero, map_zero] at h1
  exact zero_ne_one h1

/-! ### Sweedler's Hopf algebra -/

/-- Sweedler's four-dimensional Hopf algebra with a triangular structure `R_α` is not 3-modular
for any `κ`: the monodromy is `1 ⊗ 1`, and every left integral on the algebra vanishes at `1`. -/
theorem not_isThreeModular_sweedler {h : k} (hh : 2 * h = 1) (a : k) (κ : Sweedler k) :
    ¬ IsThreeModular k (Sweedler.rMatrix h a) κ := by
  intro H
  obtain ⟨σ, hσ, -, hne⟩ := H.exists_leftIntegral
  refine hne ?_
  rw [monodromy, Sweedler.rMatrix_mul_comm hh a, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    ((Sweedler.forall_rid_lTensor_comul_iff σ).mp hσ).1, zero_smul]

/-- Sweedler's Hopf algebra with `R_α` and `κ = g` is a ribbon Hopf algebra whose twist element
`1` lies in the monodromy subspace; only the condition on the integral fails. -/
theorem twistElement_sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    IsUniversalRMatrix k (Sweedler.rMatrix h a) ∧ IsPivotalElem k (Sweedler.g : Sweedler k) ∧
      Sweedler.g * Sweedler.g * antipode k (drinfeldElement k (Sweedler.rMatrix h a)) =
        drinfeldElement k (Sweedler.rMatrix h a) ∧
      twistElement k (Sweedler.rMatrix h a) Sweedler.g = 1 ∧
      (1 : Sweedler k) ∈ monodromySubspace k (Sweedler.rMatrix h a) := by
  have hR := (Sweedler.isTriangular_rMatrix hh a).toIsUniversalRMatrix
  have hu := Sweedler.drinfeldElement_rMatrix hh a
  have hκ : IsPivotalElem k (Sweedler.g : Sweedler k) :=
    ⟨Sweedler.isGroupLikeElem_g, fun x => by
      rw [Sweedler.antipode_antipode_eq_conj, Sweedler.antipode_g]⟩
  refine ⟨hR, hκ, ?_, ?_, ?_⟩
  · rw [hu, Sweedler.antipode_g, Sweedler.g_mul_g, one_mul]
  · rw [twistElement_eq_inverse hR hκ, hu, Sweedler.antipode_g, Sweedler.g_mul_g,
      Ring.inverse_one]
  · rw [monodromySubspace_eq_span_one (Sweedler.rMatrix_mul_comm hh a)]
    exact Submodule.mem_span_singleton_self 1

/-! ### The group of order three -/

/-- The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube
root of unity `ζ` and `κ = 1` is 3-modular: it is factorizable and unimodular. Here the
monodromy is not an involution. -/
theorem isThreeModular_cyclicThree [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsThreeModular k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) := by
  refine isThreeModular_of_isFactorizable
    (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k))
    (isPivotalElem_one_iff.mpr isInvolutory_groupAlgebra) ?_
    (CyclicThree.isFactorizable_rMatrix_gen hζ)
  rw [one_mul, one_mul]
  exact CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)

/-- With the generator `g` as `κ` the same algebra is not 3-modular for any `ζ`. For a primitive
cube root of unity `ζ` the element `g` is group-like with `g x g⁻¹ = S² x`, the monodromy
subspace is everything and the conditions on the integral hold: what fails is
`κ² = u S(u)⁻¹`, as `S(u) = u` and `g² ≠ 1`. -/
theorem not_isThreeModular_cyclicThree_gen [Invertible (3 : k)] (ζ : k) :
    ¬ IsThreeModular k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) (CyclicThree.gen k) := by
  intro H
  have h1 := H.sq_mul_antipode
  rw [CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)] at h1
  have hu := H.toIsUniversalRMatrix.isUnit_drinfeldElement
  exact CyclicThree.gen_mul_gen_ne_one k (hu.mul_right_cancel (by rw [h1, one_mul]))

/-! ### Nichols' eight-dimensional Hopf algebra -/

/-- Nichols' Hopf algebra `E(2)`, generated by a group-like `c` and two skew-primitives `x`,
`y`, with the R-matrix `R_s`, `s ≠ 0`, and `κ = c` is 3-modular. Here the square of the
antipode is not the identity, the algebra is not semisimple and `R_s` is not factorizable: the
monodromy subspace is spanned by `1`, `c x`, `c y` and `x y`, and it contains `ν = 1 + s x y`;
the left integral is the coordinate along `x y`, with value `-s² x y` on the monodromy. -/
theorem isThreeModular_nicholsTwo {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsThreeModular k (NicholsTwo.rMatrix h s) (NicholsTwo.c : NicholsTwo k) := by
  have hR : IsUniversalRMatrix k (NicholsTwo.rMatrix h s) :=
    ⟨NicholsTwo.isUnit_rMatrix hh s, NicholsTwo.rMatrix_mul_comul h s,
      NicholsTwo.rTensor_comul_rMatrix hh s, NicholsTwo.lTensor_comul_rMatrix hh s⟩
  have hκ : IsPivotalElem k (NicholsTwo.c : NicholsTwo k) :=
    ⟨NicholsTwo.isGroupLikeElem_c, NicholsTwo.antipode_antipode_eq_conj⟩
  have hu : drinfeldElement k (NicholsTwo.rMatrix h s) = NicholsTwo.c - s • NicholsTwo.cxy :=
    NicholsTwo.mul'_comm_lTensor_antipode_rMatrix hh s
  refine IsThreeModular.of_leftIntegral hR hκ ?_ ?_ ?_
  · rw [hu, NicholsTwo.antipode_c_sub_smul_cxy, NicholsTwo.c_mul_c, one_mul]
  · refine ⟨NicholsTwo.coeffOneLin - s⁻¹ • NicholsTwo.coeffXYLin, ?_⟩
    rw [monodromy, contractSnd_apply, NicholsTwo.rid_lTensor_rMatrix_mul_comm hh, twistElement,
      NicholsTwo.mul'_comm_rMatrix_mul_tmul_one hh]
    ext <;> simp
  · refine ⟨NicholsTwo.coeffXYLin, NicholsTwo.rid_lTensor_coeffXYLin_comul,
      NicholsTwo.coeffXY_mul, fun h0 => ?_⟩
    rw [monodromy, NicholsTwo.lid_rTensor_rMatrix_mul_comm hh] at h0
    have h1 := congrArg NicholsTwo.coeffXY h0
    simp at h1
    exact hs h1

/-- On `E(2)` the coordinate `σ` along `x y` is an invariant two-sided integral for the product
dual to `∇`, for every `R_s`, and it lies in `Ann ω` exactly when `s = 0`. -/
theorem coeffXYLin_isTwoSidedIntegral_nicholsTwo {h : k} (hh : 2 * h = 1) (s : k) :
    IsAdInvariant k (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) ∧
      (∀ a : NicholsTwo k,
        TensorProduct.lid k _ (NicholsTwo.coeffXYLin.rTensor (NicholsTwo k)
            (dualBraidedComul (NicholsTwo.rMatrix h s) a)) = a.coeffXY • 1 ∧
          TensorProduct.rid k _ (NicholsTwo.coeffXYLin.lTensor (NicholsTwo k)
            (dualBraidedComul (NicholsTwo.rMatrix h s) a)) = a.coeffXY • 1) ∧
      (NicholsTwo.coeffXYLin ∈ monodromyAnnihilator k (NicholsTwo.rMatrix h s) ↔ s = 0) := by
  have hR : IsUniversalRMatrix k (NicholsTwo.rMatrix h s) :=
    ⟨NicholsTwo.isUnit_rMatrix hh s, NicholsTwo.rMatrix_mul_comul h s,
      NicholsTwo.rTensor_comul_rMatrix hh s, NicholsTwo.lTensor_comul_rMatrix hh s⟩
  have hinv : IsAdInvariant k (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) :=
    (isAdInvariant_iff_apply_mul_comm _).mpr NicholsTwo.coeffXY_mul
  refine ⟨hinv,
    (hR.forall_dualBraidedComul_eq_iff hinv).mpr NicholsTwo.rid_lTensor_coeffXYLin_comul, ?_⟩
  rw [mem_monodromyAnnihilator, monodromy, NicholsTwo.lid_rTensor_rMatrix_mul_comm hh]
  constructor
  · intro h0
    have h1 := congrArg NicholsTwo.coeffXY h0
    simpa using h1
  · rintro rfl
    simp

/-- With the triangular structure `R_0` the Hopf algebra `E(2)` is not 3-modular for any `κ`:
the monodromy is `1 ⊗ 1`, and every left integral on `E(2)` vanishes at `1`. -/
theorem not_isThreeModular_nicholsTwo_zero {h : k} (hh : 2 * h = 1) (κ : NicholsTwo k) :
    ¬ IsThreeModular k (NicholsTwo.rMatrix h 0) κ := by
  intro H
  obtain ⟨σ, hσ, -, hne⟩ := H.exists_leftIntegral
  refine hne ?_
  rw [monodromy, NicholsTwo.lid_rTensor_rMatrix_mul_comm hh,
    NicholsTwo.apply_one_eq_zero_of_rid_lTensor_comul hσ]
  simp

/-- On `E(2)` no nonzero left integral is a trace when `2 ≠ 0`: the left integrals are the
multiples of the coordinate `σ` along `x y`, and `σ (x y) = 1`, `σ (y x) = -1`. So in the rule
`σ (x y) = σ (y S² x)` of a 3-modular Hopf algebra the square of the antipode cannot be left
out. -/
theorem nicholsTwo_integral_eq_zero_of_trace (h2 : (2 : k) ≠ 0) {σ : NicholsTwo k →ₗ[k] k}
    (hσ : IsLeftIntegralOn k σ) (ht : ∀ a b : NicholsTwo k, σ (a * b) = σ (b * a)) : σ = 0 := by
  have hxy := NicholsTwo.eq_smul_coeffXYLin_of_rid_lTensor_comul hσ
  have h1 := ht NicholsTwo.x NicholsTwo.y
  rw [hxy] at h1
  simp at h1
  have h0 : σ NicholsTwo.xy = 0 := by
    have h3 : (2 : k) * σ NicholsTwo.xy = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left h2
  rw [hxy, h0, zero_smul]

/-- The 3-modular structures of `E(2)` in the family of the R-matrices `R_s`: the pair
`(R_s, κ)` is 3-modular exactly when `κ = c` and `s ≠ 0`. The balancing element is forced, as
`1` and `c` are the only group-like elements and the square of the antipode is not the
identity. -/
theorem isThreeModular_nicholsTwo_iff {h s : k} (hh : 2 * h = 1) (κ : NicholsTwo k) :
    IsThreeModular k (NicholsTwo.rMatrix h s) κ ↔ κ = NicholsTwo.c ∧ s ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hh
    exact zero_ne_one hh
  constructor
  · intro H
    refine ⟨(NicholsTwo.isGroupLikeElem_and_conj_iff h2 κ).mp
      ⟨H.isGroupLikeElem, H.antipode_antipode⟩, ?_⟩
    rintro rfl
    exact not_isThreeModular_nicholsTwo_zero hh κ H
  · rintro ⟨rfl, hs⟩
    exact isThreeModular_nicholsTwo hh hs

/-! ### The group of order two and the quantum double of the group of order two -/

variable [Invertible (2 : k)]

/-- The group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` and `κ = g` is 3-modular: the twist element is `1`. -/
theorem isThreeModular_cyclicTwo :
    IsThreeModular k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) (MonoidAlgebra.of k ℤˣ (-1)) := by
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hS : antipode k (MonoidAlgebra.of k ℤˣ (-1)) = MonoidAlgebra.of k ℤˣ (-1) :=
    antipode_eq_self_of_mul_self hg hg2
  have hR := (Bicharacter.isTriangular_rMatrix_self hg hg2).toIsUniversalRMatrix
  have hu := Bicharacter.drinfeldElement_rMatrix_self hg hg2
  have hκ : IsPivotalElem k (MonoidAlgebra.of k ℤˣ (-1)) :=
    ⟨hg, fun x => by rw [isInvolutory_groupAlgebra x, hS, mul_comm _ x, mul_assoc, hg2, mul_one]⟩
  have hM : monodromy k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) = 1 := by
    rw [monodromy, Bicharacter.comm_rMatrix, Bicharacter.rMatrix_mul_self _ _ hg2 hg2]
  have hsq : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) *
      antipode k (drinfeldElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1)))) =
      drinfeldElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) := by
    rw [hu, hS, hg2, one_mul]
  have htw : twistElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) (MonoidAlgebra.of k ℤˣ (-1)) ∈
      monodromySubspace k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) := by
    rw [monodromySubspace_eq_span_one hM, twistElement_eq_inverse hR hκ, hu, hS, hg2,
      Ring.inverse_one]
    exact Submodule.mem_span_singleton_self 1
  have hσ : IsLeftIntegralOn k (coeffOne k ℤˣ) := isLeftIntegralOn_coeffOne
  have hc : ∀ x y : MonoidAlgebra k ℤˣ, coeffOne k ℤˣ (x * y) =
      coeffOne k ℤˣ (y * antipode k (antipode k x)) := hσ.mul_comm isUnimodular_groupAlgebra
  have hne : TensorProduct.lid k (MonoidAlgebra k ℤˣ) ((coeffOne k ℤˣ).rTensor (MonoidAlgebra k ℤˣ)
      (monodromy k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))))) ≠ 0 := by
    rw [hM, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      coeffOne_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, one_smul]
    exact one_ne_zero
  exact isThreeModular_of_isLeftIntegralOn hR hκ hsq htw hσ hc hne

/-- The same triangular structure on the group algebra of the group of order two is not
3-modular with `κ = 1`, although `(A, R, 1)` is a ribbon Hopf algebra: the twist element is then
`g`, which is not in the monodromy subspace, the line of `1`. -/
theorem not_isThreeModular_cyclicTwo_one :
    ¬ IsThreeModular k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) (1 : MonoidAlgebra k ℤˣ) := by
  intro H
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hu := Bicharacter.drinfeldElement_rMatrix_self (k := k) hg hg2
  have hM : monodromy k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) = 1 := by
    rw [monodromy, Bicharacter.comm_rMatrix, Bicharacter.rMatrix_mul_self _ _ hg2 hg2]
  have h1 := (twistElement_mul_drinfeldElement_mul_antipode H.toIsUniversalRMatrix
    H.toIsPivotalElem).1
  rw [hu, antipode_one, mul_one] at h1
  have h2 : twistElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) 1 = MonoidAlgebra.of k ℤˣ (-1) := by
    calc twistElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
          (MonoidAlgebra.of k ℤˣ (-1))) 1
        = twistElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
          (MonoidAlgebra.of k ℤˣ (-1))) 1 *
            (MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1)) := by rw [hg2, mul_one]
      _ = MonoidAlgebra.of k ℤˣ (-1) := by rw [← mul_assoc, h1, one_mul]
  have h3 := H.twistElement_mem
  rw [h2, monodromySubspace_eq_span_one hM, Submodule.mem_span_singleton] at h3
  obtain ⟨c, hc⟩ := h3
  have h' := congrArg ((MonoidAlgebra.basis ℤˣ k).coord (-1)) hc
  have e1 : (MonoidAlgebra.basis ℤˣ k).coord (-1) (1 : MonoidAlgebra k ℤˣ) = 0 := by
    rw [← map_one (MonoidAlgebra.of k ℤˣ), MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have e2 : (MonoidAlgebra.basis ℤˣ k).coord (-1) (MonoidAlgebra.of k ℤˣ (-1)) = 1 := by
    rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [map_smul, e1, e2, smul_zero] at h'
  exact zero_ne_one h'

/-- The group algebra of `ℤ/2 × ℤ/2` with the R-matrix
`½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the quantum double of the group of order two and
`κ = 1` is 3-modular: it is factorizable and unimodular. -/
theorem isThreeModular_toric :
    IsThreeModular k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      (1 : MonoidAlgebra k (ℤˣ × ℤˣ)) := by
  refine isThreeModular_of_isFactorizable
    (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
      (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k) (KleinFour.genB_mul_self k))
    (isPivotalElem_one_iff.mpr isInvolutory_groupAlgebra) ?_
    ⟨Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
      (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k) (KleinFour.genB_mul_self k),
      KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix k⟩
  rw [one_mul, one_mul]
  exact Bicharacter.antipode_drinfeldElement_rMatrix (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.genA_mul_self k) (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k)

end Examples

end Hopf
