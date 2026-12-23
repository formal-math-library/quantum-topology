/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.ModularRep
import Canon.TensorCat.SameModularData

/-!
# Modular data with the traces of the kinks

The introduction of Mignard and Schauenburg describes the T-matrix of a modular category as the
diagonal matrix of the traces of the kinks on the simple objects, and not as that of the scalars
`θ_a`.  The trace of the kink on `a` is `θ_a d_a`, and a bijection of the classes that preserves the
S-matrices is not assumed to preserve the unit, and with it the dimensions.  Nevertheless both
descriptions give the same relation between modular categories.

Let `u` be the image of the unit class under a bijection that preserves the S-matrices.  Then `u` is
invertible and its own dual, and `S_{x, u} = ± d_x` for every `x`.  Exchanging `x` and `u ⊗ x`
for the classes `x` with the sign `-1` is a symmetry of the S-matrix; it turns a bijection for one
of the two descriptions into a bijection for the other.

## Main results

* `Checks.exists_forall_fusionCoeff_map_unit`: the image of the unit class is invertible.
* `Checks.exists_perm_sMatrix_eq`: the symmetry of the S-matrix.
* `Checks.haveSameModularData_iff_exists_kink`: the two descriptions agree.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ u₁ v₂ u₂

namespace Checks

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- The columns of the S-matrix of a modular category are linearly independent. -/
theorem eq_of_forall_sum_mul_sMatrix_eq [Fintype (SimpleClass C)] (hC : IsModular k θ)
    {v v' : SimpleClass C → k}
    (h : ∀ x, ∑ y, v y * sMatrix k θ x y = ∑ y, v' y * sMatrix k θ x y) : v = v' := by
  classical
  refine Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (hC.isUnit_det_sMatrix k)) (funext fun x => ?_)
  simpa only [Matrix.mulVec, dotProduct, mul_comm] using h x

variable [IsAlgClosed k] [IsFusion k C] [IsFusion k D]

omit [IsFusion k D] in
/-- The trace of the kink on a simple object is the scalar of the twist times the dimension. -/
theorem endScalar_ribbonTrace_kink (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) :
    endScalar k (ribbonTrace θ (θ.hom.app a.out)) =
      twistScalar k θ a.out * ribbonScalarDim k θ a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  conv_lhs => rw [← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)]
  rw [ribbonTrace_smul, endScalar_smul (IsFusion.unit_end (k := k) (C := C))]
  rfl

omit [IsFusion k D] in
/-- The product of two simple objects is not zero. -/
theorem exists_fusionCoeff_ne_zero_of_isRibbon (hθ : IsRibbon θ) (x y : SimpleClass C) :
    ∃ z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  by_contra! h
  have h1 := sMatrix_mul_sMatrix k θ hθ.1 (SimpleClass.unit k C) x y
  simp only [h, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sMatrix_unit_left] at h1
  exact mul_ne_zero (ribbonScalarDim_ne_zero k θ x.out) (ribbonScalarDim_ne_zero k θ y.out) h1

/-- **The image of the unit class is invertible.**  If a bijection of the classes of simple objects
of two modular categories preserves the S-matrices, then the product of the image of the unit class
with a simple object is simple. -/
theorem exists_forall_fusionCoeff_map_unit [CharZero k] [DecidableEq (SimpleClass D)]
    (hC : IsModular k θ) (hD : IsModular k θ') (f : SimpleClass C ≃ SimpleClass D)
    (hf : ∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) (y : SimpleClass D) :
    ∃ z, ∀ w : SimpleClass D, fusionCoeff k (f (SimpleClass.unit k C)).out y.out w.out =
      if w = z then 1 else 0 := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass D)
  set u := f (SimpleClass.unit k C) with hu
  set u' := f.symm (SimpleClass.unit k D) with hu'
  have hdC : ∀ c, ribbonScalarDim k θ c.out = sMatrix k θ' (f c) u := fun c => by
    rw [hu, hf, sMatrix_unit_right]
  have hdD : ∀ c, sMatrix k θ c u' = ribbonScalarDim k θ' (f c).out := fun c => by
    rw [← hf, hu', f.apply_symm_apply, sMatrix_unit_right]
  -- the fusion matrices of `u` and `u'` are inverse to one another
  have key : ∀ (a : SimpleClass C) (w : SimpleClass D),
      ∑ e : SimpleClass C, fusionCoeff k a.out u'.out e.out *
        fusionCoeff k u.out (f e).out w.out = if w = f a then 1 else 0 := fun a w => by
    have h1 := eq_of_forall_sum_mul_sMatrix_eq k hD
      (v := fun w => ∑ e : SimpleClass C, (fusionCoeff k a.out u'.out e.out : k) *
        fusionCoeff k u.out (f e).out w.out) (v' := fun w => if w = f a then 1 else 0)
      fun x => by
        obtain ⟨c, rfl⟩ := f.surjective x
        refine mul_left_cancel₀ (ribbonScalarDim_ne_zero k θ' (f c).out) ?_
        have h2 := sMatrix_mul_sMatrix k θ hC.1.2.1 c a u'
        rw [hdD, hdC, ← hf] at h2
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_comm _ (sMatrix k θ' (f c) (f a)), h2, Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h3 := sMatrix_mul_sMatrix k θ' hD.1.2.1 (f c) u (f e)
        rw [← hf c e, mul_left_comm, h3, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    have h2 := congrFun h1 w
    have h3 : ((∑ e : SimpleClass C, fusionCoeff k a.out u'.out e.out *
        fusionCoeff k u.out (f e).out w.out : ℕ) : k) = ((if w = f a then 1 else 0 : ℕ) : k) := by
      push_cast
      exact h2
    exact_mod_cast h3
  obtain ⟨e, rfl⟩ := f.surjective y
  -- `e` occurs in a product `a ⊗ u'`
  obtain ⟨a, ha⟩ := exists_fusionCoeff_ne_zero_of_isRibbon k hC.1.2 e (SimpleClass.dual k u')
  rw [← SimpleClass.fusionCoeff_dual_frobenius k] at ha
  have hle : ∀ w, fusionCoeff k u.out (f e).out w.out ≤ if w = f a then 1 else 0 := fun w =>
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)).trans ((key a w).symm ▸
      Finset.single_le_sum (f := fun e => fusionCoeff k a.out u'.out e.out *
        fusionCoeff k u.out (f e).out w.out) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  obtain ⟨z, hz⟩ := exists_fusionCoeff_ne_zero_of_isRibbon k hD.1.2 u (f e)
  have hza : z = f a := by
    by_contra h
    have := hle z
    rw [if_neg h] at this
    exact hz (Nat.le_zero.1 this)
  refine ⟨f a, fun w => (hle w).antisymm ?_⟩
  split_ifs with hw
  · rw [hw, ← hza]
    exact Nat.pos_of_ne_zero hz
  · exact Nat.zero_le _

/-- **The symmetry of the S-matrix.**  Let `u` be the image of the unit class under a bijection that
preserves the S-matrices.  Then `S_{x, u} = β x * d x` with a sign `β x`.  There is a permutation of
the classes that preserves the S-matrix and has two further properties: it multiplies the twists by
`β` if the kink on `u` has trace `1`, and the traces of the kinks by `β` if the twist of `u` is
trivial. -/
theorem exists_perm_sMatrix_eq [CharZero k] (hC : IsModular k θ) (hD : IsModular k θ')
    (f : SimpleClass C ≃ SimpleClass D)
    (hf : ∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) :
    ∃ (σ : Equiv.Perm (SimpleClass D)) (β : SimpleClass D → k), (∀ x, β x * β x = 1) ∧
      (∀ x, sMatrix k θ' x (f (SimpleClass.unit k C)) = β x * ribbonScalarDim k θ' x.out) ∧
      (∀ x y, sMatrix k θ' (σ x) (σ y) = sMatrix k θ' x y) ∧
      (twistScalar k θ' (f (SimpleClass.unit k C)).out *
          ribbonScalarDim k θ' (f (SimpleClass.unit k C)).out = 1 →
        ∀ x, twistScalar k θ' (σ x).out = β x * twistScalar k θ' x.out) ∧
      (twistScalar k θ' (f (SimpleClass.unit k C)).out = 1 →
        ∀ x, twistScalar k θ' (σ x).out * ribbonScalarDim k θ' (σ x).out =
          β x * (twistScalar k θ' x.out * ribbonScalarDim k θ' x.out)) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass D)
  choose τ hτ using exists_forall_fusionCoeff_map_unit k hC hD f hf
  set u := f (SimpleClass.unit k C) with hu
  have hd0 : ∀ x : SimpleClass D, ribbonScalarDim k θ' x.out ≠ 0 := fun x =>
    ribbonScalarDim_ne_zero k θ' x.out
  let β : SimpleClass D → k := fun x => sMatrix k θ' x u / ribbonScalarDim k θ' x.out
  have hβ : ∀ x, sMatrix k θ' x u = β x * ribbonScalarDim k θ' x.out := fun x =>
    (div_mul_cancel₀ _ (hd0 x)).symm
  -- the product with `u` multiplies the columns by `β`
  have hS : ∀ z y, sMatrix k θ' z (τ y) = β z * sMatrix k θ' z y := fun z y => by
    have h1 := sMatrix_mul_sMatrix k θ' hD.1.2.1 z u y
    simp only [hτ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    refine mul_left_cancel₀ (hd0 z) ?_
    rw [← h1, hβ]
    ring
  -- `u` is its own dual
  have hself : SimpleClass.dual k u = u := by
    have h1 := congrFun (congrFun (hC.sMatrix_mul_dualSMatrix k) (SimpleClass.unit k C))
      (SimpleClass.unit k C)
    have h2 := congrFun (congrFun (hD.sMatrix_mul_dualSMatrix k) u) (SimpleClass.dual k u)
    by_contra h
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm h), smul_zero,
      ← f.sum_comp] at h2
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    have h3 : premodularDim k θ = 0 := by
      refine h1.symm.trans (Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h2)
      rw [hC.1.2.dualSMatrix_apply_eq_sMatrix_dual_right k,
        hD.1.2.dualSMatrix_apply_eq_sMatrix_dual_right k, SimpleClass.dual_dual,
        SimpleClass.dual_unit, hu, hf, hf]
    have h4 := hC.sMatrix_mul_dualSMatrix k
    rw [h3, zero_smul, ((Matrix.isUnit_iff_isUnit_det _).2
      (hC.isUnit_det_sMatrix k)).mul_right_eq_zero] at h4
    have h5 := congrFun (congrFun h4 (SimpleClass.unit k C)) (SimpleClass.unit k C)
    rw [dualSMatrix_unit_left, ribbonScalarDim_unit_out k θ hC.1.2.1] at h5
    exact one_ne_zero h5
  have hτu : τ u = SimpleClass.unit k D := by
    have h1 := SimpleClass.fusionCoeff_dual_unit k u
    rw [hself, hτ] at h1
    by_contra h
    rw [if_neg (Ne.symm h)] at h1
    exact zero_ne_one h1
  have hββ : ∀ x, β x * β x = 1 := fun x => by
    have h1 := hS x u
    rw [hτu, sMatrix_unit_right, hβ, ← mul_assoc] at h1
    exact mul_right_cancel₀ (hd0 x) (by rw [← h1, one_mul])
  have hττ : ∀ y, τ (τ y) = y := fun y => by
    have h1 := eq_of_forall_sum_mul_sMatrix_eq k hD (v := fun w => if w = τ (τ y) then 1 else 0)
      (v' := fun w => if w = y then 1 else 0) fun x => by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hS, hS, ← mul_assoc, hββ, one_mul]
    by_contra h
    have h2 := congrFun h1 y
    rw [if_neg (Ne.symm h), if_pos rfl] at h2
    exact zero_ne_one h2
  -- the dimension of `u` is the sign of the unit and of `u`
  have hβ1 : β (SimpleClass.unit k D) = ribbonScalarDim k θ' u.out := by
    have h1 := hβ (SimpleClass.unit k D)
    rw [sMatrix_unit_left, ribbonScalarDim_unit_out k θ' hD.1.2.1, mul_one] at h1
    exact h1.symm
  have hdu : ribbonScalarDim k θ' u.out * ribbonScalarDim k θ' u.out = 1 := by
    rw [← hβ1, hββ]
  have hβu : β u = ribbonScalarDim k θ' u.out := by
    have h1 := hβ u
    rw [hu, hf, sMatrix_unit_right, ribbonScalarDim_unit_out k θ hC.1.2.1, ← hu] at h1
    exact mul_right_cancel₀ (hd0 u) (by rw [← h1, hdu])
  have hdτ : ∀ y, ribbonScalarDim k θ' (τ y).out =
      ribbonScalarDim k θ' u.out * ribbonScalarDim k θ' y.out := fun y => by
    rw [← sMatrix_unit_left, hS, hβ1, sMatrix_unit_left]
  have hβτ : ∀ y, β (τ y) = β y := fun y => by
    have h1 := hβ (τ y)
    rw [sMatrix_symm, hS, sMatrix_symm, hβ, hβu, hdτ] at h1
    refine mul_right_cancel₀ (mul_ne_zero (hd0 u) (hd0 y)) ?_
    rw [← h1]
    ring
  have hσ : Function.Involutive fun y => if β y = 1 then y else τ y := fun y => by
    by_cases h : β y = 1
    · simp only [h, if_true]
    · simp only [h, if_false, hβτ, hττ]
  have hneg : ∀ y, β y ≠ 1 → β y = -1 := fun y h =>
    (mul_self_eq_one_iff.1 (hββ y)).resolve_left h
  -- the balancing equation for `u`
  have hbal : ∀ y, twistScalar k θ' (τ y).out * ribbonScalarDim k θ' (τ y).out =
      twistScalar k θ' u.out * (β y * (twistScalar k θ' y.out * ribbonScalarDim k θ' y.out)) :=
    fun y => by
      have h1 := hD.1.2.1.twistScalar_mul_twistScalar_mul_sMatrix k u y
      simp only [hτ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
      rw [← h1, sMatrix_symm, hβ]
      ring
  refine ⟨hσ.toPerm, β, hββ, hβ, fun x y => ?_, fun h1 x => ?_, fun h1 x => ?_⟩
  · simp only [Function.Involutive.coe_toPerm]
    by_cases hx : β x = 1 <;> by_cases hy : β y = 1 <;>
      simp only [hx, hy, if_true, if_false, hS, sMatrix_symm k θ' (τ x), hβτ, one_mul]
    · exact sMatrix_symm k θ' y x
    · rw [hneg x hx, hneg y hy, sMatrix_symm k θ' y x]
      ring
  · simp only [Function.Involutive.coe_toPerm]
    by_cases hx : β x = 1
    · rw [if_pos hx, hx, one_mul]
    · rw [if_neg hx]
      have h2 := hbal x
      rw [hdτ] at h2
      refine mul_right_cancel₀ (mul_ne_zero (hd0 u) (hd0 x)) (h2.trans ?_)
      have h3 : ribbonScalarDim k θ' u.out = twistScalar k θ' u.out :=
        mul_left_cancel₀ (hd0 u) (by rw [hdu, mul_comm, h1])
      rw [h3]
      ring
  · simp only [Function.Involutive.coe_toPerm]
    by_cases hx : β x = 1
    · rw [if_pos hx, hx, one_mul]
    · rw [if_neg hx, hbal, h1, one_mul]

omit [IsFusion k C] [IsFusion k D] in
/-- **Modular data with the traces of the kinks** (Mignard–Schauenburg, introduction).  Two modular
categories have the same modular data if and only if a bijection of the classes of simple objects
preserves the traces of the double braidings and the traces of the kinks. -/
theorem haveSameModularData_iff_exists_kink [CharZero k] (hC : IsModular k θ)
    (hD : IsModular k θ') :
    HaveSameModularData k θ θ' ↔ ∃ f : SimpleClass C ≃ SimpleClass D,
      (∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) ∧
        ∀ a, endScalar k (ribbonTrace θ' (θ'.hom.app (f a).out)) =
          endScalar k (ribbonTrace θ (θ.hom.app a.out)) := by
  have := hC.1.1
  have := hD.1.1
  have hd : ∀ f : SimpleClass C ≃ SimpleClass D,
      (∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) →
        ∀ a, sMatrix k θ' (f a) (f (SimpleClass.unit k C)) = ribbonScalarDim k θ a.out :=
    fun f hf a => by rw [hf, sMatrix_unit_right]
  constructor
  · rintro ⟨-, -, f, hf, hT⟩
    obtain ⟨σ, β, hβ, hS, hσ, -, h2⟩ := exists_perm_sMatrix_eq k hC hD f hf
    refine ⟨f.trans σ, fun a b => (hσ _ _).trans (hf a b), fun a => ?_⟩
    rw [endScalar_ribbonTrace_kink, endScalar_ribbonTrace_kink, Equiv.trans_apply,
      h2 (by rw [hT, hC.1.2.1.twistScalar_unit_out k]), hT, ← hd f hf, hS]
    ring
  · rintro ⟨f, hf, hT⟩
    simp only [endScalar_ribbonTrace_kink] at hT
    obtain ⟨σ, β, hβ, hS, hσ, h2, -⟩ := exists_perm_sMatrix_eq k hC hD f hf
    refine ⟨hC.1, hD.1, f.trans σ, fun a b => (hσ _ _).trans (hf a b), fun a => ?_⟩
    rw [Equiv.trans_apply, h2 (by
      rw [hT, hC.1.2.1.twistScalar_unit_out k, ribbonScalarDim_unit_out k θ hC.1.2.1, one_mul])]
    have h3 := hT a
    rw [← hd f hf, hS] at h3
    refine mul_right_cancel₀ (ribbonScalarDim_ne_zero k θ' (f a).out) ?_
    rw [mul_assoc, h3]
    linear_combination (twistScalar k θ a.out * ribbonScalarDim k θ' (f a).out) * hβ (f a)

end Checks
