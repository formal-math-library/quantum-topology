/-
The Fourier transform of the finite quotient at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Pairing

/-!
# The Fourier transform at roots of unity

The map `S f = f(Y⁻¹) δ`, with `δ` the delta function at `t^(-ρ)`, intertwines every element of
the algebra with its image under `τ₊ τ₋⁻¹ τ₊` modulo the polynomials that vanish at the admissible
points, and its square is a non-zero multiple of the inversion of the variables.

## Main definitions

* `DAHA.TypeA.fourierMap q v β P`: the map `S`.
* `DAHA.TypeA.fourierConstant q v β P`: the scalar of `S²`.

## Main results

* `DAHA.TypeA.fourierMap_polynomialRep`: the intertwining.
* `DAHA.TypeA.fourierMap_mem`, `DAHA.TypeA.mem_of_fourierMap_mem`: it is injective on the
  quotient.
* `DAHA.TypeA.fourierMap_fourierMap`: its square.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {q v : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}

/-- The Fourier transform `f ↦ f(Y⁻¹) δ`. -/
def fourierMap (q v : Kˣ) (β : ℕ) (P : (Fin (n + 1) → ZMod M) → Laurent K n) :
    Laurent K n →ₗ[K] Laurent K n :=
  LinearMap.applyₗ (deltaFunction q v β P) ∘ₗ (scaledRep n q 1 v).toLinearMap ∘ₗ
    (yLaurent (K := K) (n := n) (q := q) (e := 1) (v := v)).toLinearMap ∘ₗ
      (invertVars (K := K) (n := n)).toLinearMap

/-- The value of the Fourier transform. -/
theorem fourierMap_apply (f : Laurent K n) :
    fourierMap q v β P f =
      scaledRep n q 1 v (yLaurent (invertVars f)) (deltaFunction q v β P) :=
  rfl

/-- The Fourier transform is the action of the image of `f(X)` under `τ₊ τ₋⁻¹ τ₊`. -/
theorem fourierMap_eq_sigma {c : Kˣ} (hc : c * c = q) (f : Laurent K n) :
    fourierMap q v β P f = scaledRep n q 1 v
      (scalarTauWord n q 1 v c sigmaWord (scaledOfLaurent f)) (deltaFunction q v β P) := by
  rw [scalarTauWord_sigma_ofLaurent (by rw [mul_one, hc])]
  rfl

/-- The scalar of the square of the Fourier transform. -/
def fourierConstant (q v : Kˣ) (β : ℕ) (P : (Fin (n + 1) → ZMod M) → Laurent K n) : K :=
  pointWeight q β (rhoPoint n M β) *
    evalPoint (pointCoord q v (rhoPoint n M β)) (deltaFunction q v β P)

/-- The reflected point, whose coordinates are the inverses in the reverse order. -/
def reflectPoint (β : ℕ) (p : Fin (n + 1) → ZMod M) : Fin (n + 1) → ZMod M :=
  fun j => ((β * n : ℕ) : ZMod M) - p j.rev

omit [NeZero M] in
/-- The reflection is an involution. -/
theorem reflectPoint_reflectPoint (p : Fin (n + 1) → ZMod M) :
    reflectPoint β (reflectPoint β p) = p := by
  funext j
  simp [reflectPoint]

omit [NeZero M] in
/-- The reflection keeps admissibility. -/
theorem IsAdmissiblePoint.reflect {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    IsAdmissiblePoint β (reflectPoint β p) := by
  intro a b hab
  have h := hp b.rev a.rev (Fin.rev_lt_rev.2 hab)
  simpa [reflectPoint] using h

omit [NeZero M] in
/-- The point of `t^(-ρ)` is its own reflection. -/
theorem reflectPoint_rhoPoint : reflectPoint β (rhoPoint n M β) = rhoPoint n M β := by
  funext j
  have hj := Nat.le_of_lt_succ j.2
  simp only [reflectPoint, rhoPoint, Fin.val_rev]
  rw [show n + 1 - ((j : ℕ) + 1) = n - j by omega,
    ← Nat.cast_sub (Nat.mul_le_mul_left β (Nat.sub_le n j)), Nat.mul_sub,
    Nat.sub_sub_self (Nat.mul_le_mul_left β hj)]

/-- Inverting the variables of a symmetric polynomial evaluates it at the reflected point. -/
theorem evalPoint_invertVars (hq : q ^ M = 1) (ht : v ^ 2 = q ^ β) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (p : Fin (n + 1) → ZMod M) :
    evalPoint (pointCoord q v p) (invertVars f) =
      evalPoint (pointCoord q v (reflectPoint β p)) f := by
  refine algHom_apply_eq_of_symmetric hf (χ' := (evalPoint (pointCoord q v p)).comp
    (invertVars (K := K) (n := n)).toAlgHom) (χ := evalPoint (pointCoord q v (reflectPoint β p)))
    Fin.revPerm fun j => ?_
  show evalPoint _ (invertVars (mon (eps j))) = _
  rw [invertVars_mon, evalPoint_mon, Fintype.prod_eq_single j (fun i hi => by simp [eps, hi]),
    evalPoint_mon_eps]
  congr 1
  simp only [pointCoord, reflectPoint, Fin.revPerm_apply, Fin.rev_rev, eps, Pi.neg_apply,
    Pi.single_eq_same, zpow_neg_one]
  have h : q ^ (((β * n : ℕ) : ZMod M) - p j).val * q ^ (p j).val = v ^ (2 * n) := by
    rw [← pow_val_add hq, sub_add_cancel, ← Int.cast_natCast, pow_val_eq_zpow hq, zpow_natCast,
      pow_mul, ← ht, ← pow_mul]
  rw [eq_mul_inv_of_mul_eq h, zpow_neg, zpow_natCast, mul_inv_rev, inv_inv, two_mul, pow_add,
    ← mul_assoc, inv_mul_cancel_left, mul_comm]

/-- The inversion of the variables keeps the vanishing of symmetric polynomials. -/
theorem invertVars_mem_vanishingSubmodule (hq : q ^ M = 1) (ht : v ^ 2 = q ^ β)
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    invertVars f ∈ vanishingSubmodule q v β M ↔ f ∈ vanishingSubmodule q v β M := by
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · rw [← reflectPoint_reflectPoint (β := β) p, ← evalPoint_invertVars hq ht hf]
    exact h _ hp.reflect
  · rw [evalPoint_invertVars hq ht hf]
    exact h _ hp.reflect

variable (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))

include hβ hM hq ht hP in
/-- Multiplication only sees the value at `t^(-ρ)` on the delta function. -/
theorem mul_deltaFunction' (f : Laurent K n) :
    f * deltaFunction q v β P - evalRho v f • deltaFunction q v β P ∈
      vanishingSubmodule q v β M := by
  intro p hp
  rw [map_sub, map_mul, map_smul, smul_eq_mul, ← sub_mul, ← evalPoint_rhoPoint hq.pow_eq_one ht]
  by_cases h : p = rhoPoint n M β
  · rw [h, sub_self, zero_mul]
  · rw [evalPoint_deltaFunction_eq_zero hβ hM hq ht hP hp h, mul_zero]

include hP in
/-- The delta function is an eigenvector of the `T_i` and of their products. -/
theorem heckeUnit_deltaFunction (i : ℕ) :
    scaledRep n q 1 v ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        (deltaFunction q v β P) =
      (if i < n then (v : K) else 1) • deltaFunction q v β P := by
  by_cases hi : i < n
  · rw [if_pos hi, polynomialRep_tUnit_apply, heckeUnit_apply v hi,
      ← mul_one (deltaFunction q v β P), demazureLusztig_mul v ⟨i, hi⟩
        (simpleSwap_deltaFunction (β := β) hP ⟨i, hi⟩), demazureLusztig_apply_one, mul_smul_comm]
  · simp [tUnit, hi]

include hP in
/-- The product `T_k ⋯ T_1` multiplies the delta function by `v^k`. -/
theorem down_deltaFunction {k : ℕ} (hk : k ≤ n) :
    scaledRep n q 1 v ((Words.down tUnit k : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        (deltaFunction q v β P) = ((v : K) ^ k) • deltaFunction q v β P := by
  induction k with
  | zero => simp [Words.down]
  | succ k ih =>
    rw [Words.down, Units.val_mul, map_mul, Module.End.mul_apply, ih (by omega), map_smul,
      heckeUnit_deltaFunction hP, if_pos (by omega), smul_smul, pow_succ]

include hβ hM hq ht hP in
/-- The image of `π` under `τ₊ τ₋⁻¹ τ₊` fixes the delta function modulo the vanishing
polynomials. -/
theorem sigma_piUnit_deltaFunction {c : Kˣ} (hc : c * c = q) :
    scaledRep n q 1 v (scalarTauWord n q 1 v c sigmaWord (piUnit : (ScaledAlgebra n q 1 v)ˣ))
        (deltaFunction q v β P) - deltaFunction q v β P ∈ vanishingSubmodule q v β M := by
  set σ := scalarTauWord n q 1 v c sigmaWord
  set D : (ScaledAlgebra n q 1 v)ˣ := Words.down tUnit n
  obtain ⟨h1, h2⟩ := scalarTauWord_sigma (n := n) (e := (1 : Kˣ)) (v := v) (c := c) (q := q)
    (by rw [mul_one, hc])
  rw [map_mul, AlgEquiv.mul_apply, h1] at h2
  have hy : σ (y 0 : (ScaledAlgebra n q 1 v)ˣ) = ((D⁻¹ * x n * D : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
    have hi : D⁻¹ * x n * D = (D⁻¹ * (x n)⁻¹ * D)⁻¹ := by group
    have h3 : Units.map (σ : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) (y 0)⁻¹ = D⁻¹ * (x n)⁻¹ * D :=
      Units.ext h2
    rw [hi, ← h3, ← map_inv, inv_inv]
    rfl
  have hπ : σ (piUnit : (ScaledAlgebra n q 1 v)ˣ) =
      ((D⁻¹ * x n : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
    have hD : Units.map (σ : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) D = D :=
      Units.ext (scalarTauWord_words sigmaWord n).1
    have h3 : Units.map (σ : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) (y 0) = D⁻¹ * x n * D :=
      Units.ext hy
    have h4 : (piUnit : (ScaledAlgebra n q 1 v)ˣ) = y 0 * D⁻¹ := by simp [y, D]
    have h5 : Units.map (σ : ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v) piUnit = D⁻¹ * x n := by
      rw [h4, map_mul, map_inv, h3, hD]
      group
    exact congrArg Units.val h5
  set δ := deltaFunction q v β P
  set ρ := scaledRep n q 1 v
  rw [hπ, Units.val_mul, map_mul, Module.End.mul_apply,
    show ((x n : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
      (x ((Fin.last n : Fin (n + 1)) : ℕ) : (ScaledAlgebra n q 1 v)ˣ) by rw [Fin.val_last],
    polynomialRep_x]
  have hδ : ρ (↑D⁻¹ : ScaledAlgebra n q 1 v) δ = ((v : K) ^ n)⁻¹ • δ := by
    have h : ρ (↑D⁻¹ : ScaledAlgebra n q 1 v) (((v : K) ^ n) • δ) = δ := by
      rw [← down_deltaFunction (q := q) hP (k := n) le_rfl, ← Module.End.mul_apply, ← map_mul,
        Units.inv_mul, map_one, Module.End.one_apply]
    rw [map_smul] at h
    exact (inv_smul_eq_iff₀ (pow_ne_zero n v.ne_zero)).2 h.symm |>.symm
  have hρn : evalRho v (mon (eps (Fin.last n)) : Laurent K n) = (v : K) ^ n := by
    rw [← Units.val_pow_eq_pow_val]
    simp [evalRho, mon, rhoScalar, eps, Pi.single_apply]
    rw [show (2 * (n : ℤ) - n) = (n : ℤ) by ring, zpow_natCast]
  have h := polynomialRep_mem_vanishingSubmodule hβ hq ht (↑D⁻¹ : ScaledAlgebra n q 1 v) _
    (mul_deltaFunction' hβ hM hq ht hP (mon (eps (Fin.last n))))
  rwa [map_sub, map_smul, hδ, hρn, smul_smul, mul_inv_cancel₀ (pow_ne_zero n v.ne_zero),
    one_smul] at h

include hβ hM hq ht hP in
/-- The Fourier transform intertwines an element with its image under `τ₊ τ₋⁻¹ τ₊`. -/
theorem fourierMap_polynomialRep {c : Kˣ} (hc : c * c = q) (H : ScaledAlgebra n q 1 v)
    (f : Laurent K n) :
    fourierMap q v β P (scaledRep n q 1 v H f) -
      scaledRep n q 1 v (scalarTauWord n q 1 v c sigmaWord H) (fourierMap q v β P f) ∈
      vanishingSubmodule q v β M := by
  set σ := scalarTauWord n q 1 v c sigmaWord
  set δ := deltaFunction q v β P
  set ρ := scaledRep n q 1 v
  have hI : ∀ (a : ScaledAlgebra n q 1 v) g, g ∈ vanishingSubmodule q v β M →
      ρ a g ∈ vanishingSubmodule q v β M := polynomialRep_mem_vanishingSubmodule hβ hq ht
  suffices h : ∀ f, ρ (σ (H * scaledOfLaurent f - scaledOfLaurent (ρ H f))) δ ∈
      vanishingSubmodule q v β M by
    have h' := neg_mem (h f)
    rw [map_sub, map_sub, LinearMap.sub_apply, neg_sub, map_mul σ, map_mul ρ,
      Module.End.mul_apply, ← fourierMap_eq_sigma hc, ← fourierMap_eq_sigma hc] at h'
    exact h'
  obtain ⟨hux, hup, hut⟩ := polynomialRep_units n q 1 v
  have hX : ∀ g, ρ ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g = mon (eps 0) * g :=
    fun g => (LinearMap.congr_fun (congrArg Units.val hux) g).trans (monUnit_apply _ g)
  have hxof : ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) = scaledOfLaurent (mon (eps 0)) := by
    rw [ofLaurent_mon_eps]
    simp [x, Words.lift_zero]
  have inv : ∀ u : (ScaledAlgebra n q 1 v)ˣ,
      (∀ g, ρ (σ ((u : ScaledAlgebra n q 1 v) * scaledOfLaurent g - scaledOfLaurent (ρ (u : ScaledAlgebra n q 1 v) g))) δ ∈
        vanishingSubmodule q v β M) →
      ∀ g, ρ (σ ((↑u⁻¹ : ScaledAlgebra n q 1 v) * scaledOfLaurent g -
        scaledOfLaurent (ρ (↑u⁻¹ : ScaledAlgebra n q 1 v) g))) δ ∈ vanishingSubmodule q v β M := by
    intro u hu g
    have h := neg_mem (hI (σ (↑u⁻¹ : ScaledAlgebra n q 1 v)) _ (hu (ρ (↑u⁻¹ : ScaledAlgebra n q 1 v) g)))
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul σ, mul_sub, Units.inv_mul_cancel_left,
      ← Module.End.mul_apply, ← map_mul ρ (u : ScaledAlgebra n q 1 v), Units.mul_inv, map_one ρ,
      Module.End.one_apply, ← LinearMap.neg_apply, ← map_neg, ← map_neg, neg_sub] at h
    exact h
  induction H using algebra_induction with
  | hc a =>
    intro g
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, ← Algebra.smul_def, sub_self,
      map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | hadd a b ha hb =>
    intro g
    have := add_mem (ha g) (hb g)
    rw [← LinearMap.add_apply, ← map_add, ← map_add] at this
    convert this using 5
    simp only [map_add, LinearMap.add_apply, add_mul]
    abel
  | hmul a b ha hb =>
    intro g
    have := add_mem (hI (σ a) _ (hb g)) (ha (ρ b g))
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul σ, ← LinearMap.add_apply, ← map_add,
      ← map_add] at this
    convert this using 5
    rw [map_mul ρ, Module.End.mul_apply]
    noncomm_ring
  | ht i hi =>
    intro g
    have hT : ρ ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g =
        demazureLusztig v ⟨i, hi⟩ g :=
      (LinearMap.congr_fun (congrArg Units.val (hut i)) g).trans (heckeUnit_apply v hi g)
    have hd : ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) * scaledOfLaurent g -
        scaledOfLaurent (ρ ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g) =
        scaledOfLaurent (simpleSwap ⟨i, hi⟩ g) *
          (((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) - algebraMap K _ (v : K)) := by
      rw [hT, tUnit_mul_ofLaurent ⟨i, hi⟩, demazureLusztig, mul_sub, ← Algebra.commutes,
        ← Algebra.smul_def]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        AlgEquiv.toLinearMap_apply]
      abel
    rw [hd, map_mul, map_mul, Module.End.mul_apply, map_sub σ, AlgEquiv.commutes,
      scalarTauWord_tUnit, map_sub ρ, LinearMap.sub_apply, AlgHom.commutes,
      Module.algebraMap_end_apply, heckeUnit_deltaFunction hP, if_pos hi, sub_self, map_zero]
    exact zero_mem _
  | hx =>
    intro g
    rw [hX, map_mul (scaledOfLaurent (K := K) (n := n)), hxof, sub_self, map_zero, map_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  | hxi =>
    refine inv _ fun g => ?_
    rw [hX, map_mul (scaledOfLaurent (K := K) (n := n)), hxof, sub_self, map_zero, map_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  | hp =>
    intro g
    have hP' : ρ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g = scaledShift q 1 g :=
      (LinearMap.congr_fun (congrArg Units.val hup) g).trans (shiftUnit_apply q 1 g)
    rw [hP', piUnit_mul_ofLaurent, ← mul_sub_one, map_mul, map_mul, Module.End.mul_apply,
      map_sub σ, map_one, map_sub ρ, LinearMap.sub_apply, map_one ρ, Module.End.one_apply]
    exact hI _ _ (sigma_piUnit_deltaFunction hβ hM hq ht hP hc)
  | hpi =>
    refine inv _ fun g => ?_
    have hP' : ρ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g = scaledShift q 1 g :=
      (LinearMap.congr_fun (congrArg Units.val hup) g).trans (shiftUnit_apply q 1 g)
    rw [hP', piUnit_mul_ofLaurent, ← mul_sub_one, map_mul, map_mul, Module.End.mul_apply,
      map_sub σ, map_one, map_sub ρ, LinearMap.sub_apply, map_one ρ, Module.End.one_apply]
    exact hI _ _ (sigma_piUnit_deltaFunction hβ hM hq ht hP hc)

include hP in
/-- The Fourier transform keeps symmetry. -/
theorem simpleSwap_fourierMap {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (fourierMap q v β P f) = fourierMap q v β P f := by
  refine simpleSwap_eq_of_heckeUnit (v := v) ?_
  rw [fourierMap_apply, ← polynomialRep_yLaurent_heckeUnit (simpleSwap_invertVars hf) i.2,
    ← polynomialRep_tUnit_apply (q := q) (e := (1 : Kˣ)), heckeUnit_deltaFunction hP,
    if_pos i.2, map_smul]

include hP in
/-- The pairing of a Fourier transform is the weighted sum of the product. -/
theorem pairing_fourierMap {f g : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (hg : ∀ i, simpleSwap i g = g) :
    scaledEvaluation n q 1 v (yLaurent g * scaledOfLaurent (fourierMap q v β P f)) =
      weightSum (M := M) q v β (g * invertVars f) := by
  rw [evaluation_mul_ofLaurent, fourierMap_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul yLaurent, ← evaluation_mul_ofLaurent, pairing_deltaFunction hP]
  intro i
  rw [map_mul, hg, simpleSwap_invertVars hf]

include hβ hM hq ht hP in
/-- The Fourier transform keeps the vanishing of symmetric polynomials. -/
theorem fourierMap_mem {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (hmem : f ∈ vanishingSubmodule q v β M) :
    fourierMap q v β P f ∈ vanishingSubmodule q v β M := by
  classical
  rw [mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP (simpleSwap_fourierMap hP hf)]
  intro g hg
  rw [pairing_fourierMap hP hf hg, weightSum_apply]
  refine sum_eq_zero fun p hp => ?_
  rw [map_mul, (invertVars_mem_vanishingSubmodule hq.pow_eq_one ht hf).2 hmem p
    (mem_filter.1 hp).2, mul_zero, mul_zero]

include hβ hM hq ht hP in
/-- The constant of the square is not zero. -/
theorem fourierConstant_ne_zero : fourierConstant q v β P ≠ 0 :=
  mul_ne_zero (pointWeight_rhoPoint_ne_zero hM hq)
    (evalPoint_deltaFunction_rho_ne_zero hβ hM hq ht hP)

include hβ hM hq ht hP in
/-- The square of the Fourier transform is a multiple of the inversion of the variables. -/
theorem fourierMap_fourierMap {c : Kˣ} (hc : c * c = q) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    fourierMap q v β P (fourierMap q v β P f) - fourierConstant q v β P • invertVars f ∈
      vanishingSubmodule q v β M := by
  classical
  set δ := deltaFunction q v β P
  set C := fourierConstant q v β P
  have hδ := simpleSwap_deltaFunction (β := β) hP
  have hv := sq_ne_one_of_isPrimitiveRoot (K := K) hβ hM hq ht
  have hs : ∀ i : Fin n, simpleSwap i (fourierMap q v β P δ - C • (1 : Laurent K n)) =
      fourierMap q v β P δ - C • (1 : Laurent K n) := fun i => by
    rw [map_sub, map_smul, map_one, simpleSwap_fourierMap hP hδ]
  have hSδ : fourierMap q v β P δ - C • (1 : Laurent K n) ∈ vanishingSubmodule q v β M := by
    rw [mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP hs]
    intro g hg
    rw [map_sub scaledOfLaurent, map_smul, mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul,
      pairing_fourierMap hP hδ hg, evaluation_yLaurent_mul_ofLaurent_comm hv hg
        (fun i => map_one _), evaluation_mul_ofLaurent, map_one yLaurent,
      map_one (scaledRep n q 1 v), Module.End.one_apply, weightSum_apply,
      sum_eq_single (rhoPoint n M β) (fun p hp hne => ?_)
        (fun hn => absurd (mem_filter.2 ⟨mem_univ _, isAdmissiblePoint_rhoPoint hM⟩) hn),
      map_mul, evalPoint_invertVars hq.pow_eq_one ht hδ, reflectPoint_rhoPoint,
      ← evalPoint_rhoPoint hq.pow_eq_one ht]
    · simp only [C, fourierConstant]
      ring
    · obtain ⟨-, hp⟩ := mem_filter.1 hp
      rw [map_mul, evalPoint_invertVars hq.pow_eq_one ht hδ,
        evalPoint_deltaFunction_eq_zero hβ hM hq ht hP hp.reflect
          (fun h => hne (by rw [← reflectPoint_reflectPoint (β := β) p, h, reflectPoint_rhoPoint])),
        mul_zero, mul_zero]
  have h1 := fourierMap_polynomialRep hβ hM hq ht hP hc
    (scalarTauWord n q 1 v c sigmaWord (scaledOfLaurent f)) δ
  rw [← fourierMap_eq_sigma hc, ← AlgEquiv.mul_apply, ← map_mul,
    scalarTauWord_sigma_sq_ofLaurent (by rw [mul_one, hc]) hf, polynomialRep_ofLaurent] at h1
  have h2 := mul_mem_vanishingSubmodule (invertVars f) hSδ
  have := add_mem h1 h2
  convert this using 1
  rw [mul_sub, mul_smul_comm, mul_one]
  abel

include hβ hM hq ht hP in
/-- The Fourier transform is injective on the quotient. -/
theorem mem_of_fourierMap_mem {c : Kˣ} (hc : c * c = q) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (h : fourierMap q v β P f ∈ vanishingSubmodule q v β M) :
    f ∈ vanishingSubmodule q v β M := by
  have h' := sub_mem (fourierMap_mem hβ hM hq ht hP (simpleSwap_fourierMap hP hf) h)
    (fourierMap_fourierMap hβ hM hq ht hP hc hf)
  rw [sub_sub_cancel, Submodule.smul_mem_iff _ (fourierConstant_ne_zero hβ hM hq ht hP)] at h'
  exact (invertVars_mem_vanishingSubmodule hq.pow_eq_one ht hf).1 h'

end DAHA.TypeA

end
