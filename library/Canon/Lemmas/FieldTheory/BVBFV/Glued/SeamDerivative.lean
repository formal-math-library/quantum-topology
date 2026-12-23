/-
Differentials of seam fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Seam
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Transfer
import Canon.Lemmas.FieldTheory.BVBFV.State.DerivativeIdentity

/-!
# Differentials of seam fields

By Stokes' theorem on the closed seam the action of the first piece on the differential of a seam
field is transferred to the second action on the differential of a partner, one type higher; the
coefficients of the joining term then make the two differentials cancel.

## Main results

* `BVBFV.BoundaryGluing.seamIntegral_extDeriv`: Stokes' theorem on the seam.
* `BVBFV.BoundaryGluing.transfers_derivative`: the transfer of the differential.
* `BVBFV.BoundaryGluing.sum_crossCoefficient_partnerDerivative`: the cancellation.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The sign of a natural parity. -/
theorem koszulSign_one_natCast (m : ℕ) : koszulSign ℂ 1 (m : ℤ) = (-1) ^ m := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, koszulSign, one_mul, Int.negOnePow_even _ (by exact_mod_cast h)]
    simp
  · rw [h.neg_one_pow, koszulSign, one_mul, Int.negOnePow_odd _ (by exact_mod_cast h)]
    simp

/-- Complex sums of values of a multiple of the action. -/
theorem sum_map_smul_complexAction {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) (k : ℂ)
    {ι : Type*} (l : List ι) (φ : ι → List (stateFields P).Point) :
    (l.map fun i => (k • complexAction G) (φ i)).sum =
      k * ((l.map fun i => effectiveAction G (φ i)).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Complex.ofReal_add, mul_add]
    rfl

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- **Stokes' theorem on the seam.** -/
theorem seamIntegral_extDeriv {q r : ℕ} (h : q + r + 1 = n)
    (β : formsOn P₁ (range G.seam₁) q) (J : formsOn P₂ (range G.seam₂) r) :
    seamIntegral G (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 q β) J =
      (-1) ^ (q + 1) *
        seamIntegral G β (formsOnDeriv P₂ (range G.seam₂) G.seam₂_spec.2.2.2.1 r J) := by
  have hdim : q + r + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact h
  have hβ := β.2.1.pullback G.seam₁_spec.1
  have hJ := J.2.1.pullback G.seam₂_spec.1
  have h0 := integral_extDeriv_eq_zero G.seamOrientation hdim
    (WedgeAlgebra.isSmoothForm_wedgeForms hβ hJ)
  rw [integral_extDeriv_wedgeForms G.seamOrientation hdim hβ hJ,
    extDeriv_pullback β.2.1 G.seam₁_spec.1, extDeriv_pullback J.2.1 G.seam₂_spec.1] at h0
  show integral _ _ (wedgeForms (pullback _ _ _ (Manifold.extDeriv (𝓡 n) β.1))
      (pullback (𝓡 n) (𝓡 n) G.seam₂ J.1)) =
    _ * integral _ _ (wedgeForms _ (pullback _ _ _ (Manifold.extDeriv (𝓡 n) J.1)))
  rw [pow_succ]
  linear_combination h0

/-- The differential of a seam field of the second piece, one degree higher. -/
theorem exists_seamField_extDeriv {q r m : ℕ} (h : q + r + 1 = n) (hm : r + 1 = m)
    (J : formsOn P₂ (range G.seam₂) r) :
    ∃ D : formsOn P₂ (range G.seam₂) m,
      (∀ β, seamIntegral G (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 q β) J =
        (-1) ^ (q + 1) * seamIntegral G β D) ∧
      (⟨Sum.inr (Sum.inl m), G.seamInclusionA m D⟩ : (stateFields P₂).Point) =
        ⟨Sum.inr (Sum.inl (r + 1)),
          formsOnDeriv P₂ P₂.aPart P₂.isClopen_aPart r (G.seamInclusionA r J)⟩ := by
  subst hm
  exact ⟨formsOnDeriv P₂ (range G.seam₂) G.seam₂_spec.2.2.2.1 r J,
    fun β => G.seamIntegral_extDeriv h β J, rfl⟩

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The second exponent against the differential of the partner of an entry. -/
def partnerDerivative (q : Fin (n + 1)) (a : (stateFields P₁).Point)
    (c : (stateFields P₂).Point) : ℂ :=
  (G.seamData G₁ G₂ ħ hħ).S₂ [⟨Sum.inr (Sum.inl (n - (q : ℕ) + 1)),
    formsOnDeriv P₂ P₂.aPart P₂.isClopen_aPart (n - (q : ℕ))
      (G.seamInclusionA (n - (q : ℕ)) ((G.seamData G₁ G₂ ħ hħ).partner a q))⟩, c]

/-- The same in the next type, and zero after the last. -/
def nextPartnerDerivative (q : Fin (n + 1)) (a : (stateFields P₁).Point)
    (c : (stateFields P₂).Point) : ℂ :=
  if h : (q : ℕ) + 1 < n + 1 then G.partnerDerivative G₁ G₂ hħ ⟨(q : ℕ) + 1, h⟩ a c else 0

/-- In the first type the differential vanishes for reasons of degree. -/
theorem partnerDerivative_zero (a : (stateFields P₁).Point) (c : (stateFields P₂).Point) :
    G.partnerDerivative G₁ G₂ hħ 0 a c = 0 := by
  unfold partnerDerivative
  set v := formsOnDeriv P₂ P₂.aPart P₂.isClopen_aPart (n - ((0 : Fin (n + 1)) : ℕ))
    (G.seamInclusionA _ ((G.seamData G₁ G₂ ħ hħ).partner a 0))
  have hv : v = (0 : ℝ) • v := Subtype.ext (funext fun y => by
    rw [PolarisedManifold.alternating_eq_zero (by simp) (v.1 y),
      PolarisedManifold.alternating_eq_zero (by simp) (((0 : ℝ) • v).1 y)])
  rw [hv]
  exact ((G.seamData G₁ G₂ ħ hħ).quadratic₂.1.2.1 [] [c]
    (Sum.inr (Sum.inl (n - ((0 : Fin (n + 1)) : ℕ) + 1))) 0 v).trans (zero_smul ℝ _)

/-- The sign of a derivative on a seam field of the first piece. -/
theorem koszulSign_seamFieldB (q : Fin (n + 1)) :
    koszulSign ℂ (-1) ((n : ℤ) - 1 - (q : ℕ)) =
      koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) := by
  rw [koszulSign_neg_one]
  exact koszulSign_eq_of_even_sub ⟨-1 - ((q : ℕ) : ℤ), by
    show (n : ℤ) - 1 - ((q : ℕ) : ℤ) - ((n + 1 + (q : ℕ) : ℕ) : ℤ) = _
    push_cast; ring⟩

/-- The sign of a derivative on a seam field of the second piece. -/
theorem koszulSign_seamFieldA (q : Fin (n + 1)) :
    koszulSign ℂ (-1) (1 - ((n - (q : ℕ) : ℕ) : ℤ)) =
      koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) := by
  rw [koszulSign_neg_one]
  exact koszulSign_eq_of_even_sub ⟨-(n : ℤ), by
    show 1 - ((n - (q : ℕ) : ℕ) : ℤ) - ((n + 1 + (q : ℕ) : ℕ) : ℤ) = _
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 q.2)]; push_cast; ring⟩

/-- The second exponent on the derivative of a partner. -/
theorem sum_apply_partner (q : Fin (n + 1)) (a : (stateFields P₁).Point)
    (c : (stateFields P₂).Point) :
    (((boundaryDerivative P₂).apply ((G.seamData G₁ G₂ ħ hħ).secondPoint q
        ((G.seamData G₁ G₂ ħ hħ).partner a q))).map
          fun w => (G.seamData G₁ G₂ ħ hħ).S₂ [w, c]).sum =
      koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) *
        G.partnerDerivative G₁ G₂ hħ q a c := by
  have e := sum_apply_inl G₂ (G.seamInclusionA (n - (q : ℕ))
    ((G.seamData G₁ G₂ ħ hħ).partner a q)) [] [c]
  simp only [List.nil_append] at e
  refine (sum_map_smul_complexAction G₂ (Complex.I / (ħ : ℂ)) _ fun w => [w, c]).trans ?_
  rw [← G.koszulSign_seamFieldA G₁ G₂ hħ q]
  refine (congrArg (fun r : ℝ => Complex.I / (ħ : ℂ) * (r : ℂ)) e).trans ?_
  show _ = _ * (Complex.I / (ħ : ℂ) * _)
  rw [Complex.ofReal_mul,
    show ((koszulSign ℝ (-1) (1 - ((n - (q : ℕ) : ℕ) : ℤ)) : ℝ) : ℂ) =
      koszulSign ℂ (-1) (1 - ((n - (q : ℕ) : ℕ) : ℤ)) by simp [koszulSign]]
  exact mul_left_comm _ _ _

/-- The first exponent on the derivative of a seam field. -/
theorem sum_apply_seamFieldB (q : Fin (n + 1)) (β : formsOn P₁ (range G.seam₁) (q : ℕ))
    (a : (stateFields P₁).Point) :
    (((boundaryDerivative P₁).apply ((G.seamData G₁ G₂ ħ hħ).first q β)).map
        fun w => (G.seamData G₁ G₂ ħ hħ).S₁ [w, a]).sum =
      koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) * (Complex.I / (ħ : ℂ) *
        (effectiveAction G₁ [seamFieldB G
          (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 (q : ℕ) β), a] : ℂ)) := by
  have e := sum_apply_inr G₁ (⟨β.1, β.2.1, fun y hy => β.2.2 y fun h =>
    hy (G.seam₁_spec.2.2.2.2 h)⟩ : formsOn P₁ P₁.bPart (q : ℕ)) [] [a]
  simp only [List.nil_append] at e
  refine (sum_map_smul_complexAction G₁ (Complex.I / (ħ : ℂ)) _ fun w => [w, a]).trans ?_
  rw [← G.koszulSign_seamFieldB G₁ G₂ hħ q]
  refine (congrArg (fun r : ℝ => Complex.I / (ħ : ℂ) * (r : ℂ)) e).trans ?_
  rw [Complex.ofReal_mul,
    show ((koszulSign ℝ (-1) ((n : ℤ) - 1 - (q : ℕ)) : ℝ) : ℂ) =
      koszulSign ℂ (-1) ((n : ℤ) - 1 - (q : ℕ)) by simp [koszulSign]]
  exact mul_left_comm _ _ _

/-- **The differential of a seam field is transferred to that of the next partner.** -/
theorem transfers_derivative (q : Fin (n + 1)) (a : (stateFields P₁).Point)
    (c : (stateFields P₂).Point) :
    (G.seamData G₁ G₂ ħ hħ).Transfers q [c]
      (fun β => (((boundaryDerivative P₁).apply ((G.seamData G₁ G₂ ħ hħ).first q β)).map
        fun w => (G.seamData G₁ G₂ ħ hħ).S₁ [w, a]).sum)
      (koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) * (-1) ^ ((q : ℕ) + 1) *
        (G.seamData G₁ G₂ ħ hħ).lam * G.nextPartnerDerivative G₁ G₂ hħ q a c) := by
  set d := G.seamData G₁ G₂ ħ hħ
  rw [nextPartnerDerivative]
  by_cases h : (q : ℕ) + 1 < n + 1
  · rw [dif_pos h]
    obtain ⟨D, hD, hpt⟩ := G.exists_seamField_extDeriv (q := (q : ℕ))
      (r := n - ((q : ℕ) + 1)) (m := n - (q : ℕ)) (by omega) (by omega)
      (d.partner a ⟨(q : ℕ) + 1, h⟩)
    have hz : d.S₂ [d.secondPoint q D, c] = G.partnerDerivative G₁ G₂ hħ ⟨(q : ℕ) + 1, h⟩ a c :=
      congrArg (fun x => d.S₂ [x, c]) hpt
    have ht := (d.transfers_pairing (q := q) (c := [c]) D).const_mul
      (koszulSign ℂ 1 (d.parity q) * (-1) ^ ((q : ℕ) + 1) * d.lam)
    rw [hz] at ht
    convert ht using 1
    funext β
    refine (G.sum_apply_seamFieldB G₁ G₂ hħ q β a).trans ?_
    have hs := (G.exists_seamPartner G₁ ⟨(q : ℕ) + 1, h⟩ a).choose_spec
      (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 (q : ℕ) β)
    rw [show effectiveAction G₁ [seamFieldB G
          (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 (q : ℕ) β), a] =
        (-1) ^ ((q : ℕ) + 1) * seamIntegral G β D from hs.trans (hD β)]
    show _ = _ * (seamIntegral G β D : ℂ)
    simp only [d, seamData, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  · rw [dif_neg h, mul_zero]
    have ht := (d.transfers_pairing (q := q) (c := [c]) 0).const_mul 0
    rw [zero_mul] at ht
    convert ht using 1
    funext β
    rw [zero_mul]
    refine (G.sum_apply_seamFieldB G₁ G₂ hħ q β a).trans ?_
    set v := formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 (q : ℕ) β
    have hz : v.1 = 0 := funext fun y => PolarisedManifold.alternating_eq_zero (by omega) _
    have hp : seamFieldB G v =
        ⟨Sum.inr (Sum.inr ((q : ℕ) + 1)), (0 : ℝ) • (seamFieldB G v).2⟩ := by
      refine congrArg (Sigma.mk _) (Subtype.ext ?_)
      show v.1 = (0 : ℝ) • v.1
      rw [hz, smul_zero]
    have h0 : effectiveAction G₁ [seamFieldB G v, a] = 0 := by
      rw [hp]
      exact ((effectiveAction_mem G₁).2.1 [] [a] _ 0 (seamFieldB G v).2).trans (zero_smul ℝ _)
    rw [h0, Complex.ofReal_zero, mul_zero, mul_zero]

/-- The coefficient of the joining term of a type. -/
theorem crossCoefficient_seamData (q : Fin (n + 1)) :
    (G.seamData G₁ G₂ ħ hħ).crossCoefficient q = (-1) ^ (n * ((q : ℕ) + 1)) := by
  show Complex.I * ħ * (-1) ^ (n + 1) * koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) (1 + (q : ℕ)) *
      koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) ((n + 1 + (q : ℕ) : ℕ) : ℤ) *
      (Complex.I / ħ) = _
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  rw [mul_assoc (Complex.I * ħ * (-1) ^ (n + 1)), ← koszulSign_add_right,
    ← koszulSign_one_mul (R := ℂ),
    show ((n + 1 + (q : ℕ) : ℕ) : ℤ) * (1 + (q : ℕ) + ((n + 1 + (q : ℕ) : ℕ) : ℤ)) =
      (((n + 1 + (q : ℕ)) * (n + 2 + 2 * (q : ℕ)) : ℕ) : ℤ) by push_cast; ring,
    koszulSign_one_natCast]
  field_simp
  rw [Complex.I_sq, neg_one_mul, neg_mul, ← pow_add]
  rw [show -((-1 : ℂ) ^ (n + 1 + (n + 1 + (q : ℕ)) * (n + 2 + 2 * (q : ℕ)))) =
    (-1) ^ (n + 1 + (n + 1 + (q : ℕ)) * (n + 2 + 2 * (q : ℕ)) + 1) by rw [pow_succ]; ring]
  refine (neg_one_pow_congr ?_)
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd (q : ℕ) with hq | hq <;>
    simp [Nat.even_add, Nat.even_mul, hn, hq, parity_simps, Nat.not_even_iff_odd.2]

/-- **The differentials cancel between neighbouring types.** -/
theorem sum_crossCoefficient_partnerDerivative (a : (stateFields P₁).Point)
    (c : (stateFields P₂).Point) :
    ∑ q, (G.seamData G₁ G₂ ħ hħ).crossCoefficient q *
      ((-1) ^ ((q : ℕ) + 1) * G.nextPartnerDerivative G₁ G₂ hħ q a c +
        koszulSign ℂ 1 ((G.seamData G₁ G₂ ħ hħ).parity q) *
          G.partnerDerivative G₁ G₂ hħ q a c) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib]
  conv_lhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  have hnext : ∀ i : Fin n, G.nextPartnerDerivative G₁ G₂ hħ i.castSucc a c =
      G.partnerDerivative G₁ G₂ hħ i.succ a c := fun i => by
    rw [nextPartnerDerivative, dif_pos (by simp)]
    rfl
  have hlast : G.nextPartnerDerivative G₁ G₂ hħ (Fin.last n) a c = 0 := dif_neg (by simp)
  rw [hlast, G.partnerDerivative_zero G₁ G₂ hħ, mul_zero, mul_zero, mul_zero, mul_zero, add_zero,
    zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hnext, G.crossCoefficient_seamData G₁ G₂ hħ, G.crossCoefficient_seamData G₁ G₂ hħ,
    show (G.seamData G₁ G₂ ħ hħ).parity i.succ = ((n + 1 + ((i.succ : Fin (n + 1)) : ℕ) : ℕ) : ℤ)
      from rfl, koszulSign_one_natCast]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.mul_succ, pow_add, pow_one]
  have hn : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n, rfl⟩
  linear_combination ((-1 : ℂ) ^ (n * (i : ℕ)) * (-1) ^ (i : ℕ) * (-1) ^ n *
    G.partnerDerivative G₁ G₂ hħ i.succ a c) * hn

end BoundaryGluing

end BVBFV
