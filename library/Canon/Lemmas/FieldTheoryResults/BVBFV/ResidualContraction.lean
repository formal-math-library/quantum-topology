/-
Spaces of residual fields are contractions of the forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosedKernel
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace

/-!
# Residual fields and contractions of forms

Let `χ r` be finitely many forms on a polarised manifold which vanish on `∂₁M`, let `ψ r` be dual
forms which vanish on `∂₂M`, and `η` a form on the pairs of points.  They are the data of a space of
residual fields exactly when `η` is smooth on the pairs blown up along the diagonal and is the
kernel of a contraction of the forms that vanish on `∂₁M` onto the span of the `χ r`: a homotopy
between the identity and the projection `a ↦ Σ (∫ ψ r ∧ a) χ r`.  The other properties follow: those
of the derivatives of `χ r`, `ψ r` and `η`, the cohomology of the span, and the boundary values of
`η` and its integrals over small spheres.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.isHomotopyKernel`: the propagator of a space of residual fields.
* `FieldTheoryResults.BVBFV.exists_residualSpace_iff`: **spaces of residual fields are contractions.**
-/

open Set Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.AcyclicPair

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- Two smooth forms with the same integrals against the forms that vanish on a part of the boundary
are equal. -/
theorem eq_of_forall_wedgeIntegral {p : ℕ} {θ θ' : P.PointForm p}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hθ' : IsSmoothForm (𝓡∂ (n + 1)) θ') (s : Set P.N)
    (h : ∀ q, q + p = n + 1 → ∀ κ ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q,
      P.wedgeIntegral κ θ = P.wedgeIntegral κ θ') : θ = θ' := by
  funext x
  by_cases hp : p ≤ n + 1
  · refine (hθ.isSmoothFormOn univ).eq_of_dense isOpen_univ (hθ'.isSmoothFormOn univ)
      (𝓡∂ (n + 1)).dense_interior (fun y hy => sub_eq_zero.1 ?_) (mem_univ x)
    refine apply_eq_zero_of_forall_wedgeIntegral (q := n + 1 - p) (by omega) (hθ.sub hθ') s
      (fun κ hκ => ?_) hy.2
    have h1 := P.wedgeIntegral_add_right hκ.1 (hθ.sub hθ') hθ'
    rw [sub_add_cancel, h _ (by omega) κ hκ] at h1
    linarith
  · have h0 := form_eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin (n + 1))) (q := p)
      (by rw [finrank_euclideanSpace_fin]; omega)
    exact (h0 (θ x)).trans (h0 (θ' x)).symm

variable {R : Type} [Fintype R] {deg : R → ℕ}

/-- The integral of a combination of forms that vanish on `∂₂M`. -/
theorem wedgeIntegral_combination_left {i j : ℕ} (hij : i + j = n + 1)
    (ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)) (c : R → ℝ)
    (φ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j) :
    P.wedgeIntegral (combination ψ i c).1 φ.1 = ∑ r, c r * P.wedgeIntegral (ψ r).1 φ.1 := by
  show integralForm j i (combination ψ i c) φ = _
  simp only [combination, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_
  show P.wedgeIntegral (degreeCast i (ψ r).1) φ.1 = _
  by_cases hr : n + 1 - deg r = i
  · rw [degreeCast, dif_pos hr, wedgeIntegral_castForm_left]
  · rw [degreeCast_of_ne hr, wedgeIntegral_zero_left, P.wedgeIntegral_eq_zero_of_ne (by omega)]

variable {χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
  {ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
  {η : P.PairForm n}

/-- The homotopy onto the span of a family, in integrals against the dual family. -/
theorem isHomotopyKernel_familyKernel_iff (hdeg : ∀ r, deg r ≤ n + 1) :
    IsHomotopyKernel η (familyKernel χ ψ) ↔ ∀ (p q : ℕ), p + q = n + 1 →
      ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
      ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
        kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a +
            (-1) ^ (q + n) * kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) =
          -(-1) ^ (n * p) * ((P.wedgeIntegral b a -
            ∑ r, P.wedgeIntegral b (χ r).1 * P.wedgeIntegral (ψ r).1 a : ℝ) : ℂ) := by
  refine forall_congr' fun p => forall_congr' fun q => forall_congr' fun hpq =>
    forall₂_congr fun b hb => forall₂_congr fun a ha => ?_
  rw [pairing_familyKernel χ ψ hdeg (by omega) hb.1 ha.1, ← sub_eq_add_neg]

namespace IsHomotopyKernel

variable (H : IsHomotopyKernel η (familyKernel χ ψ)) (hdeg : ∀ r, deg r ≤ n + 1)
include H hdeg

/-- Forms whose derivatives the kernel does not see have the integral of their projections. -/
theorem wedgeIntegral_eq_sum {p q : ℕ} (hpq : p + q = n + 1) {b : P.PointForm q}
    {a : P.PointForm p} (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (h : kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a = 0)
    (h' : kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) = 0) :
    P.wedgeIntegral b a = ∑ r, P.wedgeIntegral b (χ r).1 * P.wedgeIntegral (ψ r).1 a := by
  have h0 := (isHomotopyKernel_familyKernel_iff hdeg).1 H p q hpq b hb a ha
  rw [h, h', mul_zero, add_zero] at h0
  exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left
    (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))))

variable [DecidableEq R] (hχψ : ∀ r s, P.wedgeIntegral (ψ r).1 (χ s).1 = if r = s then 1 else 0)
include hχψ

/-- The kernel does not see the derivatives of a form and one of the first family. -/
theorem kernelPairing_extDeriv_fst (r : R) {q : ℕ} (hq : deg r + (q + 1) = n + 1)
    {b : P.PointForm q} (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q) :
    kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) (extDeriv (𝓡∂ (n + 1)) (χ r).1) = 0 := by
  have h0 := (isHomotopyKernel_familyKernel_iff hdeg).1 H _ _ hq _
    (extDeriv_mem_relativeForms P.isClopen_aPart.compl ⟨b, hb⟩) _ (χ r).2
  simp only [hχψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    sub_self, Complex.ofReal_zero] at h0
  rw [extDeriv_extDeriv hb.1, kernelPairing_zero_left, zero_add] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))

/-- The kernel does not see the derivatives of one of the second family and a form. -/
theorem kernelPairing_extDeriv_snd (s : R) {p : ℕ} (hp : p + 1 + (n + 1 - deg s) = n + 1)
    {a : P.PointForm p} (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) :
    kernelPairing P η (extDeriv (𝓡∂ (n + 1)) (ψ s).1) (extDeriv (𝓡∂ (n + 1)) a) = 0 := by
  have h0 := (isHomotopyKernel_familyKernel_iff hdeg).1 H _ _ hp _ (ψ s).2 _
    (extDeriv_mem_relativeForms P.isClopen_aPart ⟨a, ha⟩)
  simp only [hχψ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    sub_self, Complex.ofReal_zero, mul_zero] at h0
  rwa [extDeriv_extDeriv ha.1, kernelPairing_zero_right, mul_zero, add_zero] at h0

/-- **The derivatives of the first family** are combinations of it. -/
theorem extDeriv_fst (r : R) :
    extDeriv (𝓡∂ (n + 1)) (χ r).1 = (combination χ (deg r + 1)
      fun s => P.wedgeIntegral (ψ s).1 (extDeriv (𝓡∂ (n + 1)) (χ r).1)).1 := by
  refine eq_of_forall_wedgeIntegral (χ r).2.1.extDeriv (combination χ _ _).2.1 P.bPart
    fun q hq κ hκ => ?_
  rw [H.wedgeIntegral_eq_sum hdeg (by omega) hκ (extDeriv_mem_relativeForms P.isClopen_aPart (χ r))
    (H.kernelPairing_extDeriv_fst hdeg hχψ r (by omega) hκ)
    (by rw [extDeriv_extDeriv (χ r).2.1, kernelPairing_zero_right]),
    wedgeIntegral_combination hq ⟨κ, hκ⟩ χ]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- **The derivatives of the second family**, by the transposed matrix. -/
theorem extDeriv_snd (s : R) :
    extDeriv (𝓡∂ (n + 1)) (ψ s).1 = (combination ψ (n + 1 - deg s + 1) fun r =>
      (-1) ^ (n + 1 + deg r) * P.wedgeIntegral (ψ s).1 (extDeriv (𝓡∂ (n + 1)) (χ r).1)).1 := by
  refine eq_of_forall_wedgeIntegral (ψ s).2.1.extDeriv (combination ψ _ _).2.1 P.aPart
    fun p hp a ha => ?_
  have hs := hdeg s
  rw [P.wedgeIntegral_comm hp, P.wedgeIntegral_comm hp,
    H.wedgeIntegral_eq_sum hdeg hp (extDeriv_mem_relativeForms P.isClopen_aPart.compl (ψ s)) ha
      (by rw [extDeriv_extDeriv (ψ s).2.1, kernelPairing_zero_left])
      (H.kernelPairing_extDeriv_snd hdeg hχψ s (by omega) ha)]
  refine congrArg _ (Eq.trans ?_ (wedgeIntegral_combination_left (by omega) ψ _ ⟨a, ha⟩).symm)
  refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_
  by_cases hr : deg s = deg r + 1
  · rw [wedgeIntegral_extDeriv (by omega) (ψ s) (χ r), ← neg_mul]
    refine congrArg (· * _) (mul_left_cancel₀ (pow_ne_zero (n + 1 - deg s) (neg_ne_zero.2
      (one_ne_zero (α := ℝ)))) ?_)
    rw [mul_neg, ← pow_add, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, Odd.neg_one_pow ⟨n, by omega⟩]
  · rw [P.wedgeIntegral_eq_zero_of_ne (by omega), P.wedgeIntegral_eq_zero_of_ne (by omega),
      mul_zero]

/-- The two families are a complex with the propagator `η`. -/
theorem isPropagatedComplex (hη : IsSmoothOnTwoPoints P η) : IsPropagatedComplex χ ψ
    (fun r s => P.wedgeIntegral (ψ s).1 (extDeriv (𝓡∂ (n + 1)) (χ r).1)) η := by
  have hshear : ∀ r s, pairingShear χ ψ r s = 0 := fun r s => by
    rw [pairingShear, hχψ]
    split_ifs <;> norm_num
  obtain ⟨hA, hB, hdη, hlim⟩ := (isHomotopyKernel_iff hη (isSmoothForm_productSum _ _ _ _)).1 H
  exact {
    deg_le := hdeg
    differential_eq_zero r t h := P.wedgeIntegral_eq_zero_of_ne (by have := hdeg t; omega) _ _
    extDeriv_fst r x w := (DFunLike.congr_fun (congrFun (H.extDeriv_fst hdeg hχψ r) x) w).trans
      (combination_apply χ _ _ x w)
    extDeriv_snd s x w := (DFunLike.congr_fun (congrFun (H.extDeriv_snd hdeg hχψ s) x) w).trans
      (combination_apply ψ _ _ x w)
    shear_shear r t := by simp [hshear]
    shear_differential s t := by simp [hshear]
    differential_shear r s := by simp [hshear]
    smooth_propagator := hη
    propagator_aPart := hA
    propagator_bPart := hB
    extDeriv_propagator z hz w := (DFunLike.congr_fun (hdη z hz) w).trans
      (productSum_apply _ _ _ _ z w)
    propagator_sphere := hlim }

end IsHomotopyKernel

end BVBFV

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The propagator of a space of residual fields is the kernel of a homotopy between the identity
and the projection on the span of the forms of the `A`-fields. -/
theorem ResidualSpace.isHomotopyKernel (W : ResidualSpace P) :
    IsHomotopyKernel W.propagator (familyKernel W.chi W.chiDual) :=
  (isHomotopyKernel_iff W.smooth_propagator (isSmoothForm_productSum _ _ _ _)).2
    ⟨W.propagator_aPart, W.propagator_bPart, fun z hz => ContinuousAlternatingMap.ext fun w =>
      (W.extDeriv_propagator z hz w).trans (productSum_apply _ _ _ _ z w).symm,
      W.propagator_sphere⟩

/-- **Spaces of residual fields are contractions.**  Finitely many forms `χ r` that vanish on `∂₁M`,
dual forms `ψ r` that vanish on `∂₂M` and a form `η` on pairs of points are the data of a space of
residual fields exactly when `η` is smooth on the pairs blown up along the diagonal and the operator
with kernel `η` is a homotopy between the identity and the projection on the span of the `χ r`.
This is stated for the pairings with forms `b` that vanish on `∂₂M`. -/
theorem exists_residualSpace_iff {R : Type} [Fintype R] [DecidableEq R] {deg : R → ℕ}
    (hdeg : ∀ r, deg r ≤ n + 1)
    {χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
    {ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
    (hχψ : ∀ r s, P.wedgeIntegral (ψ r).1 (χ s).1 = if r = s then 1 else 0) {η : P.PairForm n} :
    (∃ W : ResidualSpace P, W.gaugeData = ⟨P.incl, P.aPart, R, deg, fun r => (χ r).1,
        fun r => (ψ r).1, η⟩) ↔
      IsSmoothOnTwoPoints P η ∧ ∀ (p q : ℕ), p + q = n + 1 →
        ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
        ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
          kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a +
              (-1) ^ (q + n) * kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) =
            -(-1) ^ (n * p) * ((P.wedgeIntegral b a -
              ∑ r, P.wedgeIntegral b (χ r).1 * P.wedgeIntegral (ψ r).1 a : ℝ) : ℂ) := by
  refine ⟨fun ⟨W, hW⟩ => ?_, fun ⟨hη, H⟩ => ?_⟩
  · obtain rfl : W.propagator = η := congrArg GaugeData.eta hW
    refine ⟨W.smooth_propagator, fun p q hpq b hb a ha => ?_⟩
    rw [(isHomotopyKernel_familyKernel_iff W.deg_le).1 W.isHomotopyKernel p q hpq b hb a ha]
    exact congrArg (fun G : GaugeData n P.M P.N => -(-1 : ℂ) ^ (n * p) * ((P.wedgeIntegral b a -
      ∑ r, P.wedgeIntegral b (G.chi r) * P.wedgeIntegral (G.chiDual r) a : ℝ) : ℂ)) hW
  · obtain ⟨D, h⟩ : ∃ D, IsPropagatedComplex χ ψ D η :=
      ⟨_, ((isHomotopyKernel_familyKernel_iff hdeg).2 H).isPropagatedComplex hdeg hχψ hη⟩
    have hshear : shearedFamily χ ψ = χ := funext fun s => by
      rw [shearedFamily, show (fun u => pairingShear χ ψ u s) = 0 from funext fun u => by
        rw [pairingShear, hχψ]; split_ifs <;> norm_num, map_zero, sub_zero]
    have hcycle := h.exists_cycle_shearedFamily
    have hprimitive := h.exists_primitive_shearedFamily
    rw [hshear] at hcycle hprimitive
    exact ⟨{
      Res := R
      deg := deg
      deg_le := hdeg
      chi := χ
      chiDual := ψ
      duality r s _ := ⟨fun e => (hχψ r s).trans (if_pos e), fun e => (hχψ r s).trans (if_neg e)⟩
      differential := D
      differential_eq_zero := h.differential_eq_zero
      extDeriv_chi := h.extDeriv_fst
      extDeriv_chiDual := h.extDeriv_snd
      exists_cycle := hcycle
      exists_primitive := hprimitive
      propagator := η
      smooth_propagator := hη
      propagator_aPart := h.propagator_aPart
      propagator_bPart := h.propagator_bPart
      extDeriv_propagator := h.extDeriv_propagator
      propagator_sphere := h.propagator_sphere }, rfl⟩

end FieldTheoryResults.BVBFV
