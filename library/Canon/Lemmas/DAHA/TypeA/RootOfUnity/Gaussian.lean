/-
The Gaussian of the finite quotient at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Fourier
import Canon.Lemmas.DAHA.TypeA.TauKernel

/-!
# The Gaussian and the twist at roots of unity

For `A^M q^(M(M-1)/2) = 1` the function `∏ q^(p_j(p_j-1)/2) A^(p_j)` of an admissible point is
well defined, and multiplication by it realises `τ₊` with the scalar `c⁻¹ = q⁻¹ A v^n`.  Its
conjugate by the Fourier transform realises the inverse of `τ₋`.

## Main definitions

* `DAHA.TypeA.setInterpolation q v β F`: a symmetric polynomial with prescribed values.
* `DAHA.TypeA.gaussianPoly q v A β`: the Gaussian.
* `DAHA.TypeA.twistMap q v A β P`: the conjugate of the Gaussian by the Fourier transform.

## Main results

* `DAHA.TypeA.gaussianPoly_intertwine`: the Gaussian realises `τ₊`.
* `DAHA.TypeA.twistMap_intertwine`: the twist realises the inverse of `τ₋`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {q v A c : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}

/-- An element that commutes with every `T_i` keeps symmetry. -/
theorem simpleSwap_polynomialRep {e : Kˣ} {H : ScaledAlgebra n q e v}
    (hH : ∀ i < n, Commute H ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (scaledRep n q e v H f) = scaledRep n q e v H f := by
  refine simpleSwap_eq_of_heckeUnit (v := v) ?_
  have hT : (heckeUnit (n := n) v i).val f = (v : K) • f := by
    rw [heckeUnit_apply v i.2, ← mul_one f, demazureLusztig_mul v i (hf i),
      demazureLusztig_apply_one, mul_smul_comm]
  rw [← polynomialRep_tUnit_apply (q := q) (e := e), ← Module.End.mul_apply, ← map_mul,
    ← (hH i i.2).eq, map_mul, Module.End.mul_apply, polynomialRep_tUnit_apply, hT, map_smul]

/-- The image under a word commutes with every `T_i` if the element does. -/
theorem scalarTauWord_commute {e : Kˣ} {H : ScaledAlgebra n q e v}
    (hH : ∀ i < n, Commute H ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))
    (g : FreeGroup (Fin 2)) (i : ℕ) (hi : i < n) :
    Commute (scalarTauWord n q e v c g H)
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  rw [← scalarTauWord_tUnit (c := c) g i]
  exact (hH i hi).map _

/-! ### Interpolation -/

open Classical in
/-- The sets of residues of the admissible points. -/
def admissibleSets (n M β : ℕ) [NeZero M] : Finset (Finset (ZMod M)) :=
  ((univ : Finset (Fin (n + 1) → ZMod M)).filter (IsAdmissiblePoint β)).image
    fun p => univ.image p

/-- The symmetric polynomial that is `1` at the points with the residues `S` and `0` at the
others. -/
def setIndicator (q v : Kˣ) (S : Finset (ZMod M)) : Laurent K n :=
  (∏ a ∈ Sᶜ, ∏ b ∈ S, (((v ^ (-(n : ℤ)) * q ^ b.val : Kˣ) : K) -
      ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K)))⁻¹ •
    ∏ a ∈ Sᶜ, ∏ j : Fin (n + 1), ((mon (eps j) : Laurent K n) -
      algebraMap K _ ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K))

/-- The coordinates of an admissible point have `N` different residues. -/
theorem IsAdmissiblePoint.injective (hβ : 0 < β) {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) : Function.Injective p := fun a b hab => by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (hp.coord_ne hβ h)
  · exact h
  · exact absurd hab.symm (hp.coord_ne hβ h)

/-- The value of an indicator at an admissible point. -/
theorem evalPoint_setIndicator (hβ : 0 < β) (hq : IsPrimitiveRoot q M) {S : Finset (ZMod M)}
    (hS : S ∈ admissibleSets n M β) {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    evalPoint (pointCoord q v p) (setIndicator q v S) =
      if univ.image p = S then 1 else 0 := by
  classical
  have hne : ∀ a ∈ Sᶜ, ∀ b ∈ S, ((v ^ (-(n : ℤ)) * q ^ b.val : Kˣ) : K) -
      ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K) ≠ 0 := fun a ha b hb h =>
    (mem_compl.1 ha) (by
      have := pointCoord_injective (p := fun _ : Fin (n + 1) => b) (p' := fun _ => a) (i := 0)
        (j := 0) hq (Units.ext (sub_eq_zero.1 h))
      exact this ▸ hb)
  simp only [setIndicator, map_smul, map_prod, map_sub, evalPoint_mon_eps, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    have he : ∀ a : ZMod M, ∏ b ∈ univ.image p, (((v ^ (-(n : ℤ)) * q ^ b.val : Kˣ) : K) -
        ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K)) = ∏ j, (((pointCoord q v p j : Kˣ) : K) -
          ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K)) := fun a =>
      prod_image fun x _ y _ hxy => hp.injective hβ hxy
    rw [prod_congr rfl fun a _ => he a]
    exact inv_mul_cancel₀ (prod_ne_zero_iff.2 fun a ha => by
      rw [← he a]; exact prod_ne_zero_iff.2 fun b hb => hne a ha b hb)
  · obtain ⟨p', hp', rfl⟩ := mem_image.1 hS
    obtain ⟨j, hj⟩ : ∃ j, p j ∉ univ.image p' := by
      by_contra hall
      push Not at hall
      refine h (eq_of_subset_of_card_le (fun x hx => ?_) ?_)
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
        exact hall j
      · rw [card_image_of_injective _ (hp.injective hβ),
          card_image_of_injective _ ((mem_filter.1 hp').2.injective hβ)]
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_compl.2 hj) (prod_eq_zero (mem_univ j) ?_))
    exact sub_self _

/-- The symmetric polynomial with the values `F` on the sets of residues. -/
def setInterpolation (q v : Kˣ) (β : ℕ) (F : Finset (ZMod M) → K) : Laurent K n :=
  ∑ S ∈ admissibleSets n M β, F S • setIndicator q v S

/-- The interpolation is symmetric. -/
theorem simpleSwap_setInterpolation (F : Finset (ZMod M) → K) (i : Fin n) :
    simpleSwap i (setInterpolation q v β F : Laurent K n) = setInterpolation q v β F := by
  simp only [setInterpolation, setIndicator, map_sum, map_smul]
  refine sum_congr rfl fun S _ => ?_
  rw [map_prod]
  congr 2
  exact prod_congr rfl fun a _ => simpleSwap_prod_sub _ i

/-- The interpolation has the prescribed values. -/
theorem evalPoint_setInterpolation (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    (F : Finset (ZMod M) → K) {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    evalPoint (pointCoord q v p) (setInterpolation q v β F : Laurent K n) = F (univ.image p) := by
  classical
  rw [setInterpolation, map_sum, sum_congr rfl fun S hS => by
    rw [map_smul, evalPoint_setIndicator hβ hq hS hp, smul_eq_mul, mul_ite, mul_one, mul_zero]]
  rw [sum_ite_eq, if_pos]
  exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, rfl⟩

/-! ### The Gaussian -/

/-- The factor `q^(a(a-1)/2) A^a` of a residue. -/
def gaussianFactor (q A : Kˣ) (a : ZMod M) : Kˣ := q ^ a.val.choose 2 * A ^ a.val

/-- The recursion of the factor. -/
theorem gaussianFactor_eq (hA : A ^ M * q ^ M.choose 2 = 1) (a : ZMod M) :
    gaussianFactor q A a = gaussianFactor q A (a - 1) * (q ^ (a - 1).val * A) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, (sub_add_cancel a 1).symm⟩
  rw [add_sub_cancel_right]
  have hb := ZMod.val_lt b
  have hcast : (((b.val + 1 : ℕ)) : ZMod M) = b + 1 := by simp
  have hch : (b.val + 1).choose 2 = b.val.choose 2 + b.val := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have key : gaussianFactor q A b * (q ^ b.val * A) =
      q ^ (b.val + 1).choose 2 * A ^ (b.val + 1) := by
    rw [gaussianFactor, mul_mul_mul_comm, ← pow_add, ← pow_succ, hch]
  rw [key, ← hcast, gaussianFactor]
  by_cases h : b.val + 1 < M
  · rw [ZMod.val_natCast_of_lt h]
  · rw [show b.val + 1 = M by omega, ZMod.natCast_self, ZMod.val_zero]
    simp only [Nat.choose_zero_succ, pow_zero, one_mul]
    rw [mul_comm, hA]

/-- The Gaussian, as a symmetric polynomial. -/
def gaussianPoly (M : ℕ) [NeZero M] (q v A : Kˣ) (β : ℕ) : Laurent K n :=
  setInterpolation (M := M) q v β fun S => ∏ a ∈ S, ((gaussianFactor q A a : Kˣ) : K)

/-- The value of the Gaussian. -/
theorem evalPoint_gaussianPoly (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    evalPoint (pointCoord q v p) (gaussianPoly M q v A β : Laurent K n) =
      ∏ j, ((gaussianFactor q A (p j) : Kˣ) : K) := by
  rw [gaussianPoly, evalPoint_setInterpolation hβ hq _ hp,
    prod_image fun x _ y _ h => hp.injective hβ h]

/-- The rotation changes the Gaussian by `q^(p_1 - 1) A`. -/
theorem gaussian_rotatePoint (hA : A ^ M * q ^ M.choose 2 = 1) (p : Fin (n + 1) → ZMod M) :
    ∏ j, ((gaussianFactor q A (p j) : Kˣ) : K) =
      ((q ^ (p 0 - 1).val * A : Kˣ) : K) *
        ∏ j, ((gaussianFactor q A (rotatePoint p j) : Kˣ) : K) := by
  have h : ∀ j : Fin (n + 1), rotatePoint p j =
      if finRotate (n + 1) j = 0 then p 0 - 1 else p (finRotate (n + 1) j) := fun j => by
    simp only [rotatePoint]
    refine if_congr ⟨fun hj => by rw [hj, finRotate_last], fun hj => ?_⟩ rfl rfl
    exact (finRotate (n + 1)).injective (hj.trans finRotate_last.symm)
  have h' : ∏ j, ((gaussianFactor q A (rotatePoint p j) : Kˣ) : K) =
      ∏ j, ((gaussianFactor q A (if finRotate (n + 1) j = 0 then p 0 - 1
        else p (finRotate (n + 1) j)) : Kˣ) : K) := Fintype.prod_congr _ _ fun j => by rw [h j]
  rw [h', Equiv.prod_comp (finRotate (n + 1))
      (fun j => ((gaussianFactor q A (if j = 0 then p 0 - 1 else p j) : Kˣ) : K)),
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false]
  rw [gaussianFactor_eq hA (p 0), Units.val_mul]
  ring

/-- Multiplication by the Gaussian realises `τ₊` with the scalar `c⁻¹ = q⁻¹ A v^n`. -/
theorem gaussianPoly_intertwine (hβ : 0 < β) (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
    (hA : A ^ M * q ^ M.choose 2 = 1) (hc : c⁻¹ = q⁻¹ * A * v ^ n) (H : ScaledAlgebra n q 1 v) :
    ∀ f : Laurent K n,
      scaledRep n q 1 v (scalarTauWord n q 1 v c (FreeGroup.of 0) H)
          (gaussianPoly M q v A β * f) -
        gaussianPoly M q v A β * scaledRep n q 1 v H f ∈ vanishingSubmodule q v β M := by
  set τ := scalarTauWord n q 1 v c (FreeGroup.of 0)
  set ρ := scaledRep n q 1 v
  set Γ : Laurent K n := gaussianPoly M q v A β
  have hΓ : ∀ i, simpleSwap i Γ = Γ := fun i => simpleSwap_setInterpolation _ i
  have hI : ∀ (a : ScaledAlgebra n q 1 v) g, g ∈ vanishingSubmodule q v β M →
      ρ a g ∈ vanishingSubmodule q v β M := polynomialRep_mem_vanishingSubmodule hβ hq ht
  obtain ⟨hux, hup, hut⟩ := polynomialRep_units n q 1 v
  have hX : ∀ g, ρ ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g =
      mon (eps 0) * g :=
    fun g => (LinearMap.congr_fun (congrArg Units.val hux) g).trans (monUnit_apply _ g)
  have hPi : ∀ g, ρ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g =
      scaledShift q 1 g :=
    fun g => (LinearMap.congr_fun (congrArg Units.val hup) g).trans (shiftUnit_apply q 1 g)
  have inv : ∀ u : (ScaledAlgebra n q 1 v)ˣ,
      (∀ g, ρ (τ (u : ScaledAlgebra n q 1 v)) (Γ * g) - Γ * ρ (u : ScaledAlgebra n q 1 v) g ∈
        vanishingSubmodule q v β M) →
      ∀ g, ρ (τ (↑u⁻¹ : ScaledAlgebra n q 1 v)) (Γ * g) - Γ * ρ (↑u⁻¹ : ScaledAlgebra n q 1 v) g ∈
        vanishingSubmodule q v β M := by
    intro u hu g
    have h := neg_mem (hI (τ (↑u⁻¹ : ScaledAlgebra n q 1 v)) _
      (hu (ρ (↑u⁻¹ : ScaledAlgebra n q 1 v) g)))
    rw [map_sub, ← Module.End.mul_apply, ← map_mul ρ, ← map_mul τ, Units.inv_mul, map_one τ,
      map_one ρ, Module.End.one_apply, ← Module.End.mul_apply (ρ (u : ScaledAlgebra n q 1 v)),
      ← map_mul ρ (u : ScaledAlgebra n q 1 v), Units.mul_inv, map_one ρ, Module.End.one_apply,
      neg_sub] at h
    exact h
  induction H using algebra_induction with
  | hc a =>
    intro g
    rw [AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, mul_smul_comm, sub_self]
    exact zero_mem _
  | hadd a b ha hb =>
    intro g
    convert add_mem (ha g) (hb g) using 1
    simp only [map_add, LinearMap.add_apply, mul_add]
    abel
  | hmul a b ha hb =>
    intro g
    convert add_mem (hI (τ a) _ (hb g)) (ha (ρ b g)) using 1
    rw [map_mul τ, map_mul ρ, map_mul ρ, Module.End.mul_apply, Module.End.mul_apply, map_sub]
    abel
  | ht i hi =>
    intro g
    have hT : ∀ g, ρ ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g =
        demazureLusztig v ⟨i, hi⟩ g := fun g =>
      (LinearMap.congr_fun (congrArg Units.val (hut i)) g).trans (heckeUnit_apply v hi g)
    rw [scalarTauWord_tUnit, hT, hT, demazureLusztig_mul v ⟨i, hi⟩ (hΓ ⟨i, hi⟩), sub_self]
    exact zero_mem _
  | hx =>
    intro g
    have h : τ ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
        (xUnit : (ScaledAlgebra n q 1 v)ˣ) :=
      congrArg Units.val (piHom_apply c⁻¹).1
    rw [h, hX, hX, mul_left_comm, sub_self]
    exact zero_mem _
  | hxi =>
    refine inv _ fun g => ?_
    have h : τ ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
        (xUnit : (ScaledAlgebra n q 1 v)ˣ) :=
      congrArg Units.val (piHom_apply c⁻¹).1
    rw [h, hX, hX, mul_left_comm, sub_self]
    exact zero_mem _
  | hp =>
    intro g p hp
    have h : τ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
        ((scalar _ c⁻¹ * xUnit * piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) :=
      congrArg Units.val (piHom_apply c⁻¹).2.1
    rw [h, Units.val_mul, Units.val_mul, map_mul ρ, map_mul ρ, Module.End.mul_apply,
      Module.End.mul_apply, hX, hPi, hPi,
      show (scalar (ScaledAlgebra n q 1 v) c⁻¹).val = algebraMap K _ ((c⁻¹ : Kˣ) : K) from rfl,
      AlgHom.commutes, Module.algebraMap_end_apply]
    simp only [map_sub, map_smul, map_mul, smul_eq_mul, evalPoint_shift, evalPoint_mon_eps,
      rotateCoord_pointCoord hq.pow_eq_one]
    rw [evalPoint_gaussianPoly hβ hq hp, evalPoint_gaussianPoly hβ hq hp.rotate,
      gaussian_rotatePoint hA p, hc, sub_eq_zero]
    have hq1 : q ^ (p 0).val = q ^ (p 0 - 1).val * q := by
      conv_lhs => rw [← sub_add_cancel (p 0) 1, pow_val_add hq.pow_eq_one]
      congr 1
      rw [← Int.cast_one, pow_val_eq_zpow hq.pow_eq_one, zpow_one]
    simp only [pointCoord, hq1, zpow_neg, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    have := pow_ne_zero n v.ne_zero
    have := q.ne_zero
    field_simp
  | hpi =>
    refine inv _ fun g p hp => ?_
    have h : τ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
        ((scalar _ c⁻¹ * xUnit * piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) :=
      congrArg Units.val (piHom_apply c⁻¹).2.1
    rw [h, Units.val_mul, Units.val_mul, map_mul ρ, map_mul ρ, Module.End.mul_apply,
      Module.End.mul_apply, hX, hPi, hPi,
      show (scalar (ScaledAlgebra n q 1 v) c⁻¹).val = algebraMap K _ ((c⁻¹ : Kˣ) : K) from rfl,
      AlgHom.commutes, Module.algebraMap_end_apply]
    simp only [map_sub, map_smul, map_mul, smul_eq_mul, evalPoint_shift, evalPoint_mon_eps,
      rotateCoord_pointCoord hq.pow_eq_one]
    rw [evalPoint_gaussianPoly hβ hq hp, evalPoint_gaussianPoly hβ hq hp.rotate,
      gaussian_rotatePoint hA p, hc, sub_eq_zero]
    have hq1 : q ^ (p 0).val = q ^ (p 0 - 1).val * q := by
      conv_lhs => rw [← sub_add_cancel (p 0) 1, pow_val_add hq.pow_eq_one]
      congr 1
      rw [← Int.cast_one, pow_val_eq_zpow hq.pow_eq_one, zpow_one]
    simp only [pointCoord, hq1, zpow_neg, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    have := pow_ne_zero n v.ne_zero
    have := q.ne_zero
    field_simp

/-! ### The twist -/

variable (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))

/-- The conjugate of the Gaussian by the Fourier transform. -/
def twistMap (q v A : Kˣ) (β : ℕ) (P : (Fin (n + 1) → ZMod M) → Laurent K n) :
    Laurent K n →ₗ[K] Laurent K n :=
  (fourierConstant q v β P)⁻¹ • (fourierMap q v β P ∘ₗ
    LinearMap.mulLeft K (gaussianPoly M q v A β) ∘ₗ fourierMap q v β P ∘ₗ
      (invertVars (K := K) (n := n)).toLinearMap)

include hP in
/-- The twist keeps symmetry. -/
theorem simpleSwap_twistMap {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (twistMap q v A β P f) = twistMap q v A β P f := by
  simp only [twistMap, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  congr 1
  refine simpleSwap_fourierMap hP (fun j => ?_) i
  rw [LinearMap.mulLeft_apply, map_mul, gaussianPoly, simpleSwap_setInterpolation,
    AlgEquiv.toLinearMap_apply, simpleSwap_fourierMap hP (simpleSwap_invertVars hf)]

include hβ hM hq ht hP in
/-- The twist keeps the vanishing of symmetric polynomials. -/
theorem twistMap_mem {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (h : f ∈ vanishingSubmodule q v β M) : twistMap q v A β P f ∈ vanishingSubmodule q v β M := by
  simp only [twistMap, LinearMap.smul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.mulLeft_apply]
  refine Submodule.smul_mem _ _ (fourierMap_mem hβ hM hq ht hP (fun j => ?_)
    (mul_mem_vanishingSubmodule _ (fourierMap_mem hβ hM hq ht hP (simpleSwap_invertVars hf)
      ((invertVars_mem_vanishingSubmodule hq.pow_eq_one ht hf).2 h))))
  rw [map_mul, gaussianPoly, simpleSwap_setInterpolation,
    simpleSwap_fourierMap hP (simpleSwap_invertVars hf)]

variable (hc : c * c = q)

include hβ hM hq ht hP hc in
/-- On a Fourier transform the twist is the transform of the product with the Gaussian. -/
theorem twistMap_fourierMap {g : Laurent K n} (hg : ∀ i, simpleSwap i g = g) :
    twistMap q v A β P (fourierMap q v β P g) -
      fourierMap q v β P (gaussianPoly M q v A β * g) ∈ vanishingSubmodule q v β M := by
  set S := fourierMap q v β P
  set C := fourierConstant q v β P
  set Γ : Laurent K n := gaussianPoly M q v A β
  have hC : C ≠ 0 := fourierConstant_ne_zero hβ hM hq ht hP
  have hSg := simpleSwap_fourierMap hP hg
  have hw := simpleSwap_fourierMap hP (simpleSwap_invertVars hSg)
  have h1 : S (invertVars (S g)) - C • g ∈ vanishingSubmodule q v β M := by
    refine mem_of_fourierMap_mem hβ hM hq ht hP hc
      (fun i => by rw [map_sub, map_smul, hw, hg]) ?_
    rw [map_sub, map_smul]
    have h := fourierMap_fourierMap hβ hM hq ht hP hc (simpleSwap_invertVars hSg)
    rwa [invertVars_invertVars] at h
  have hΓ : ∀ i, simpleSwap i Γ = Γ := fun i => simpleSwap_setInterpolation _ i
  have h2 := fourierMap_mem hβ hM hq ht hP
    (fun i => by rw [map_mul, hΓ, map_sub, map_smul, hw, hg]) (mul_mem_vanishingSubmodule Γ h1)
  rw [mul_sub, map_sub, mul_smul_comm, map_smul] at h2
  convert Submodule.smul_mem _ C⁻¹ h2 using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hC, one_smul]
  rfl

include hβ hM hq ht hP hc in
/-- Every symmetric polynomial is a Fourier transform modulo the vanishing polynomials. -/
theorem exists_fourierMap_eq {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    ∃ g : Laurent K n, (∀ i, simpleSwap i g = g) ∧
      fourierMap q v β P g - f ∈ vanishingSubmodule q v β M := by
  set C := fourierConstant q v β P
  have hC : C ≠ 0 := fourierConstant_ne_zero hβ hM hq ht hP
  refine ⟨C⁻¹ • fourierMap q v β P (invertVars f), fun i => by
    rw [map_smul, simpleSwap_fourierMap hP (simpleSwap_invertVars hf)], ?_⟩
  have h := Submodule.smul_mem _ C⁻¹
    (fourierMap_fourierMap hβ hM hq ht hP hc (simpleSwap_invertVars hf))
  rwa [invertVars_invertVars, smul_sub, smul_smul, inv_mul_cancel₀ hC, one_smul, ← map_smul] at h

omit [NeZero M] in
/-- `τ₊ τ₋⁻¹ τ₊` conjugates `τ₊` to the inverse of `τ₋`. -/
theorem scalarTauWord_sigma_conj (H : ScaledAlgebra n q 1 v) :
    scalarTauWord n q 1 v c (sigmaWord * FreeGroup.of 0 * sigmaWord⁻¹) H =
      scalarTauWord n q 1 v c (FreeGroup.of 1)⁻¹ H := by
  refine DFunLike.congr_fun (?_ : scalarTauWord n q 1 v c _ = scalarTauWord n q 1 v c _) H
  simp only [sigmaWord, map_mul, map_inv, scalarTauWord, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := scalarTauWord_braid n q 1 v c
  set P' := (plusEquiv c⁻¹ : ScaledAlgebra n q 1 v ≃ₐ[K] ScaledAlgebra n q 1 v)
  set Q' := (minusEquiv c : ScaledAlgebra n q 1 v ≃ₐ[K] ScaledAlgebra n q 1 v)
  calc P' * Q'⁻¹ * P' * P' * (P' * Q'⁻¹ * P')⁻¹ = P' * Q'⁻¹ * P' * Q' * P'⁻¹ := by group
    _ = Q'⁻¹ * P' * Q'⁻¹ * Q' * P'⁻¹ := by rw [h]
    _ = Q'⁻¹ := by group

omit [NeZero M] in
/-- `τ₊ τ₋⁻¹ τ₊` conjugates `τ₊` with another scalar to the inverse of `τ₋` after a scaling. -/
theorem scalarTauWord_sigma_plus (c' : Kˣ) (H : ScaledAlgebra n q 1 v) :
    scalarTauWord n q 1 v c sigmaWord (scalarTauWord n q 1 v c' (FreeGroup.of 0)
        (scalarTauWord n q 1 v c sigmaWord⁻¹ H)) =
      scalarTauWord n q 1 v c (FreeGroup.of 1)⁻¹ (scaleHom (c * c'⁻¹) 1 H) := by
  have h1 : (piHom c'⁻¹ : ScaledAlgebra n q 1 v →ₐ[K] ScaledAlgebra n q 1 v) =
      (piHom c⁻¹).comp (scaleHom 1 (c * c'⁻¹)) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp]
    · rw [(piHom_apply _).1, (scaleHom_apply _ _).1, map_mul, map_scalar, (piHom_apply _).1,
        show scalar (ScaledAlgebra n q 1 v) (1 : Kˣ) = 1 from map_one _, one_mul]
    · rw [(piHom_apply _).2.1, (scaleHom_apply _ _).2.1, map_mul, map_scalar, (piHom_apply _).2.1,
        ← mul_assoc, ← mul_assoc, ← scalar_mul, mul_comm c, mul_inv_cancel_right]
    · rw [(piHom_apply _).2.2, (scaleHom_apply _ _).2.2, (piHom_apply _).2.2]
  have h2 : ∀ (a : Kˣ) H, scalarTauWord n q 1 v a (FreeGroup.of 0) H = piHom a⁻¹ H := fun a H => by
    simp only [scalarTauWord, FreeGroup.lift_apply_of]
    rfl
  have hm : (modularImage sigmaWord⁻¹).1 = !![0, -1; 1, 0] := by
    have h : modularImage sigmaWord⁻¹ = upperLetter⁻¹ * (lowerLetter * upperLetter⁻¹) := by
      simp [sigmaWord, modularImage]
    rw [h]
    decide
  have h3 := scaleHom_comp_scalarTauWord (n := n) (q := q) (e := 1) (v := v) c sigmaWord⁻¹ 1
    (c * c'⁻¹) H
  rw [hm] at h3
  rw [h2, h1, AlgHom.comp_apply, ← h2, h3, ← scalarTauWord_sigma_conj]
  simp [map_mul]

include hβ hM hq ht hP hc in
/-- The twist realises the inverse of `τ₋` after a scaling, on the elements that commute with the
`T_i`. -/
theorem twistMap_intertwine {c' : Kˣ} (hA : A ^ M * q ^ M.choose 2 = 1)
    (hcA : c'⁻¹ = q⁻¹ * A * v ^ n) {H : ScaledAlgebra n q 1 v}
    (hH : ∀ i < n, Commute H ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v))
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    twistMap q v A β P (scaledRep n q 1 v H f) -
      scaledRep n q 1 v (scalarTauWord n q 1 v c (FreeGroup.of 1)⁻¹ (scaleHom (c * c'⁻¹) 1 H))
        (twistMap q v A β P f) ∈ vanishingSubmodule q v β M := by
  set ρ := scaledRep n q 1 v
  set S := fourierMap q v β P
  set W := twistMap q v A β P
  set Γ : Laurent K n := gaussianPoly M q v A β
  set σ := scalarTauWord n q 1 v c sigmaWord
  set H' := scalarTauWord n q 1 v c sigmaWord⁻¹ H
  set H₁ := scalarTauWord n q 1 v c (FreeGroup.of 1)⁻¹ (scaleHom (c * c'⁻¹) 1 H)
  have hσ : σ H' = H := by
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have hH' := scalarTauWord_commute (c := c) hH sigmaWord⁻¹
  have hI : ∀ (a : ScaledAlgebra n q 1 v) g, g ∈ vanishingSubmodule q v β M →
      ρ a g ∈ vanishingSubmodule q v β M := polynomialRep_mem_vanishingSubmodule hβ hq ht
  obtain ⟨g, hg, hgf⟩ := exists_fourierMap_eq hβ hM hq ht hP hc hf
  have hΓ : ∀ i, simpleSwap i Γ = Γ := fun i => simpleSwap_setInterpolation _ i
  have hHg := simpleSwap_polynomialRep hH' hg
  have hSg := simpleSwap_fourierMap hP hg
  -- `W (H f)` through the transform
  have a1 : W (ρ H (S g)) - W (ρ H f) ∈ vanishingSubmodule q v β M := by
    rw [← map_sub, ← map_sub]
    refine twistMap_mem hβ hM hq ht hP (fun i => ?_) (hI H _ hgf)
    exact simpleSwap_polynomialRep hH (fun j => by rw [map_sub, hSg, hf]) i
  have a2 : W (S (ρ H' g)) - W (ρ H (S g)) ∈ vanishingSubmodule q v β M := by
    rw [← map_sub]
    refine twistMap_mem hβ hM hq ht hP (fun i => ?_) ?_
    · rw [map_sub, simpleSwap_fourierMap hP hHg, simpleSwap_polynomialRep hH hSg]
    · have h := fourierMap_polynomialRep hβ hM hq ht hP hc H' g
      rwa [show scalarTauWord n q 1 v c sigmaWord H' = H from hσ] at h
  have a3 := twistMap_fourierMap (A := A) hβ hM hq ht hP hc hHg
  have a4 : S (ρ (scalarTauWord n q 1 v c' (FreeGroup.of 0) H') (Γ * g)) - S (Γ * ρ H' g) ∈
      vanishingSubmodule q v β M := by
    rw [← map_sub]
    refine fourierMap_mem hβ hM hq ht hP (fun i => ?_)
      (gaussianPoly_intertwine hβ hq ht hA hcA H' g)
    rw [map_sub, map_mul (simpleSwap i), hΓ, hHg, simpleSwap_polynomialRep
      (scalarTauWord_commute hH' _) (fun j => by rw [map_mul, hΓ, hg])]
  have a5 := fourierMap_polynomialRep hβ hM hq ht hP hc
    (scalarTauWord n q 1 v c' (FreeGroup.of 0) H') (Γ * g)
  rw [scalarTauWord_sigma_plus] at a5
  have a6 : ρ H₁ (W (S g)) - ρ H₁ (S (Γ * g)) ∈ vanishingSubmodule q v β M := by
    rw [← map_sub]
    exact hI _ _ (twistMap_fourierMap hβ hM hq ht hP hc hg)
  have a7 : ρ H₁ (W (S g)) - ρ H₁ (W f) ∈ vanishingSubmodule q v β M := by
    rw [← map_sub, ← map_sub]
    exact hI _ _ (twistMap_mem hβ hM hq ht hP (fun i => by rw [map_sub, hSg, hf]) hgf)
  have key := add_mem (sub_mem (add_mem (sub_mem (sub_mem a3 a2) a1) a5) a4) (sub_mem a7 a6)
  convert key using 1
  simp only [W, S, ρ, H₁, H', Γ]
  abel

end DAHA.TypeA

end
