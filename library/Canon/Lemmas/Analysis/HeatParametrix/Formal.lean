/-
The formal heat parametrix solves the heat equation up to high order terms.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The formal parametrix of a Laplace type operator

The operator `-∑ a i j ∂ᵢ∂ⱼ + ∑ b i ∂ᵢ + c`, with coefficients in an algebra acting from the left,
is applied to the sum of the scaled Gaussian terms of the recursion.  If the coefficients are
the polynomials of a jet, the heat equation holds up to terms of high order in the scale.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

/-- The partial derivative of an `A`-valued function along the `i`-th axis. -/
def partialDeriv (i : Fin d) (u : (Fin d → ℝ) → A) (z : Fin d → ℝ) : A :=
  fderiv ℝ u z (Pi.single i 1)

/-- The partial derivative of a smooth function is smooth. -/
theorem contDiff_partialDeriv (i : Fin d) {u : (Fin d → ℝ) → A} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (partialDeriv i u) :=
  (hu.fderiv_right le_rfl).clm_apply contDiff_const

/-- The operator `-∑ a i j ∂ᵢ∂ⱼ + ∑ b i ∂ᵢ + c` at a point. -/
def opApply (a : Fin d → Fin d → A) (b : Fin d → A) (c : A) (u : (Fin d → ℝ) → A)
    (z : Fin d → ℝ) : A :=
  -(∑ i, ∑ j, a i j * partialDeriv i (partialDeriv j u) z)
    + ∑ i, b i * partialDeriv i u z + c * u z

/-- The operator is additive in its coefficients. -/
theorem opApply_add_coeff (a a' : Fin d → Fin d → A) (b b' : Fin d → A) (c c' : A)
    (u : (Fin d → ℝ) → A) (z : Fin d → ℝ) :
    opApply (a + a') (b + b') (c + c') u z = opApply a b c u z + opApply a' b' c' u z := by
  simp only [opApply, Pi.add_apply, add_mul, sum_add_distrib]
  abel

/-- The operator is additive in smooth functions. -/
theorem opApply_sum {ι : Type*} (S : Finset ι) (a : Fin d → Fin d → A) (b : Fin d → A) (c : A)
    (u : ι → (Fin d → ℝ) → A) (hu : ∀ k, ContDiff ℝ ∞ (u k)) (z : Fin d → ℝ) :
    opApply a b c (fun y => ∑ k ∈ S, u k y) z = ∑ k ∈ S, opApply a b c (u k) z := by
  have h1 : ∀ (i : Fin d) (v : ι → (Fin d → ℝ) → A), (∀ k, ContDiff ℝ ∞ (v k)) →
      partialDeriv i (fun y => ∑ k ∈ S, v k y) = fun y => ∑ k ∈ S, partialDeriv i (v k) y := by
    intro i v hv
    funext y
    rw [partialDeriv, fderiv_fun_sum fun k _ => ((hv k).differentiable (by simp)).differentiableAt,
      _root_.sum_apply]
    rfl
  simp only [opApply, h1 _ u hu, h1 _ _ fun k => contDiff_partialDeriv _ (hu k), mul_sum,
    sum_add_distrib, sum_neg_distrib]
  rw [show ∑ k ∈ S, ∑ i, ∑ j, a i j * partialDeriv i (partialDeriv j (u k)) z
      = ∑ i, ∑ j, ∑ k ∈ S, a i j * partialDeriv i (partialDeriv j (u k)) z by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm]
  rw [sum_comm (s := S) (t := univ) (f := fun k i => b i * partialDeriv i (u k) z)]

/-- The operator on a scaled Gaussian term. -/
theorem opApply_term (a : Fin d → Fin d → A) (b : Fin d → A) (c : A) (m : ℤ) (p : Poly A d)
    {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    opApply a b c (term m p s) z
      = -(∑ i, ∑ j, a i j * term (m - 2) (gaussDeriv i (gaussDeriv j p)) s z)
        + ∑ i, b i * term (m - 1) (gaussDeriv i p) s z + c * term m p s z := by
  have h1 : ∀ (l : ℤ) (q : Poly A d) (i : Fin d),
      partialDeriv i (term l q s) = term (l - 1) (gaussDeriv i q) s :=
    fun l q i => funext fun y => fderiv_term_single l q hs y i
  simp only [opApply, h1, show m - 1 - 1 = m - 2 by ring]

/-- A polynomial is homogeneous of degree `m` when all its monomials have degree `m`. -/
def IsHomog (m : ℕ) (p : Poly A d) : Prop := ∀ α, p.coeff α ≠ 0 → deg α = m

/-- A homogeneous polynomial scales by a power. -/
theorem IsHomog.evalAt_smul {m : ℕ} {p : Poly A d} (hp : IsHomog m p) (s : ℝ)
    (w : Fin d → ℝ) : evalAt (s • w) p = s ^ m • evalAt w p := by
  have h : ∀ c : (Fin d → ℕ) →₀ A, (∀ α, c α ≠ 0 → deg α = m) →
      evalAt (s • w) (ofCoeff c) = s ^ m • evalAt w (ofCoeff c) := by
    intro c
    induction c using Finsupp.induction with
    | zero => exact fun _ => by simp
    | single_add α a c hα ha ih =>
      intro h
      rw [ofCoeff_add, map_add, map_add, smul_add]
      congr 1
      · rw [show ofCoeff (Finsupp.single α a) = single α a from rfl, evalAt_single, evalAt_single,
          monoVal_smul, h α (by simpa [Finsupp.notMem_support_iff.1 hα] using ha), smul_smul]
      · refine ih fun β hβ => h β ?_
        rcases eq_or_ne β α with rfl | hne
        · exact absurd (Finsupp.notMem_support_iff.1 hα) hβ
        · simpa [Finsupp.single_apply, hne.symm] using hβ
  simpa using h p.coeff hp

/-- A homogeneous factor is absorbed by a term, raising its exponent. -/
theorem IsHomog.mul_term {m : ℕ} {q : Poly A d} (hq : IsHomog m q) (l : ℤ) (p : Poly A d)
    {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    evalAt z q * term l p s z = term (l + m) (q * p) s z := by
  have hz : evalAt z q = s ^ m • evalAt (s⁻¹ • z) q := by
    rw [← hq.evalAt_smul, smul_inv_smul₀ hs]
  simp only [term, gaussEval, evalAt_mul, hz, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [zpow_add₀ hs, zpow_natCast]
  congr 1
  ring

/-- The jet is homogeneous degree by degree, with Euclidean second order part at the centre. -/
structure Jet.IsTaylor (J : Jet A d) : Prop where
  /-- The second order part at the centre is Euclidean. -/
  a_zero : ∀ i j, J.a i j 0 = if i = j then 1 else 0
  /-- The second order terms are homogeneous. -/
  a_homog : ∀ i j m, IsHomog m (J.a i j m)
  /-- The first order terms are homogeneous. -/
  b_homog : ∀ i m, IsHomog m (J.b i m)
  /-- The zeroth order terms are homogeneous. -/
  c_homog : ∀ m, IsHomog m (J.c m)

/-- The second order Taylor polynomial of degree `≤ N`. -/
def Jet.aTaylor (J : Jet A d) (N : ℕ) (z : Fin d → ℝ) (i j : Fin d) : A :=
  ∑ m ∈ range (N + 1), evalAt z (J.a i j m)

/-- The first order Taylor polynomial of degree `< N`. -/
def Jet.bTaylor (J : Jet A d) (N : ℕ) (z : Fin d → ℝ) (i : Fin d) : A :=
  ∑ m ∈ range N, evalAt z (J.b i m)

/-- The zeroth order Taylor polynomial of degree `< N - 1`. -/
def Jet.cTaylor (J : Jet A d) (N : ℕ) (z : Fin d → ℝ) : A :=
  ∑ m ∈ range (N - 1), evalAt z (J.c m)

/-- The sum of the first `N + 1` terms of the parametrix. -/
def Jet.kernel (J : Jet A d) (N : ℕ) (s : ℝ) (z : Fin d → ℝ) : A :=
  (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
    ∑ j ∈ range (N + 1), term ((j : ℤ) - d) (J.coef j) s z

/-- The time derivative of `Jet.kernel`, for time the square of the scale. -/
def Jet.timeDeriv (J : Jet A d) (N : ℕ) (s : ℝ) (z : Fin d → ℝ) : A :=
  (Real.sqrt (4 * Real.pi))⁻¹ ^ d • ∑ j ∈ range (N + 1),
    term ((j : ℤ) - d - 2)
      ((((j : ℤ) - d : ℤ) / 2 : ℝ) • J.coef j
        - (2⁻¹ : ℝ) • ∑ i, var i * gaussDeriv i (J.coef j)) s z

/-- `Jet.timeDeriv` is the derivative in the scale divided by `2 s`. -/
theorem Jet.hasDerivAt_kernel (J : Jet A d) (N : ℕ) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    HasDerivAt (fun r => J.kernel N r z) ((2 * s) • J.timeDeriv N s z) s := by
  refine ((HasDerivAt.fun_sum fun (j : ℕ) _ => hasDerivAt_term ((j : ℤ) - d) (J.coef j) hs z
    ).fun_const_smul ((Real.sqrt (4 * Real.pi))⁻¹ ^ d)).congr_deriv ?_
  rw [Jet.timeDeriv, smul_comm]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [term, gaussEval, map_sub, map_smul, smul_sub, smul_smul]
  rw [show ((j : ℤ) - d - 1) = ((j : ℤ) - d - 2) + 1 by ring, zpow_add_one₀ hs]
  congr 1 <;> congr 1 <;> ring

/-- The smooth dependence of the kernel on the point. -/
theorem Jet.contDiff_kernel (J : Jet A d) (N : ℕ) (s : ℝ) : ContDiff ℝ ∞ (J.kernel N s) :=
  (ContDiff.sum fun (j : ℕ) _ => contDiff_term ((j : ℤ) - d) (J.coef j) s ∞).const_smul _

/-- The operator on the kernel is the sum of its values on the terms. -/
theorem Jet.opApply_kernel (J : Jet A d) (N : ℕ) (a : Fin d → Fin d → A) (b : Fin d → A) (c : A)
    {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    opApply a b c (J.kernel N s) z
      = (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
          ∑ j ∈ range (N + 1), opApply a b c (term ((j : ℤ) - d) (J.coef j) s) z := by
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  rw [show J.kernel N s = fun y => ∑ j ∈ range (N + 1),
      C • term ((j : ℤ) - d) (J.coef j) s y from funext fun y => smul_sum,
    opApply_sum _ _ _ _ _ (fun j => (contDiff_term _ _ _ _).const_smul C), smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∀ (l : ℤ) (q : Poly A d), (fun y => C • term l q s y) = term l (C • q) s :=
    fun l q => funext fun y => (term_smul l C q s y).symm
  rw [h1, opApply_term _ _ _ _ _ hs, opApply_term _ _ _ _ _ hs]
  simp only [map_smul, term_smul, mul_smul_comm, smul_add, smul_neg, smul_sum]

/-- Partial derivatives commute with the Gaussian conjugation: the second order part of the heat
operator on a term is the leading operator of the recursion. -/
theorem leading_eq (c : ℝ) (p : Poly A d) :
    (c - (d : ℝ) / 2) • p - (2⁻¹ : ℝ) • ∑ i, var i * gaussDeriv i p
      - ∑ i, gaussDeriv i (gaussDeriv i p) = leading c p := by
  have h : ∀ (i : Fin d) (q : Poly A d), pderiv i (var i * q) = q + var i * pderiv i q := by
    intro i q
    induction q using induction_linear with
    | zero => simp
    | add q q' hq hq' => simp only [mul_add, map_add, hq, hq']; abel
    | single α a =>
      have e1 : Pi.single i 1 + α - Pi.single i 1 = α := funext fun k => Nat.add_sub_cancel_left ..
      simp only [var, single_mul_single, one_mul, pderiv_single, e1, Pi.add_apply,
        Pi.single_eq_same, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rcases Nat.eq_zero_or_pos (α i) with h0 | h0
      · simp [h0]
      · rw [show Pi.single i 1 + (α - Pi.single i 1) = α from funext fun k => by
          rcases eq_or_ne k i with rfl | hk
          · simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
          · simp [hk], single_add]
  simp only [leading, gaussDeriv_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sub, map_smul, h, mul_sub, mul_smul_comm,
    smul_sub, smul_sum, sum_sub_distrib, smul_add, sum_add_distrib]
  simp only [← smul_sum, sum_const, card_univ, Fintype.card_fin]
  match_scalars <;> ring

/-- With polynomial coefficients the heat equation for the kernel holds up to the pairs of
indices whose total order exceeds `N`. -/
theorem Jet.IsTaylor.timeDeriv_add_opApply {J : Jet A d} (hJ : J.IsTaylor) (N : ℕ) {s : ℝ}
    (hs : s ≠ 0) (z : Fin d → ℝ) :
    J.timeDeriv N s z + opApply (J.aTaylor N z) (J.bTaylor N z) (J.cTaylor N z) (J.kernel N s) z
      = (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
          ∑ p ∈ (range (N + 1) ×ˢ range N).filter (fun p => N ≤ p.1 + p.2),
            term ((p.1 : ℤ) + p.2 - d - 1) (J.step (p.2 + 1) (J.coef p.1)) s z := by
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  set T := fun p : ℕ × ℕ => term ((p.1 : ℤ) + p.2 - d - 1) (J.step (p.2 + 1) (J.coef p.1)) s z
  set L := fun j : ℕ => term ((j : ℤ) - d - 2) (leading ((j : ℝ) / 2) (J.coef j)) s z
  have key : ∀ j : ℕ, term ((j : ℤ) - d - 2)
      ((((j : ℤ) - d : ℤ) / 2 : ℝ) • J.coef j
        - (2⁻¹ : ℝ) • ∑ i, var i * gaussDeriv i (J.coef j)) s z
      + opApply (J.aTaylor N z) (J.bTaylor N z) (J.cTaylor N z)
          (term ((j : ℤ) - d) (J.coef j) s) z
      = L j + ∑ k ∈ range N, T (j, k) := by
    intro j
    rw [opApply_term _ _ _ _ _ hs]
    have ha : ∀ i l, J.aTaylor N z i l * term ((j : ℤ) - d - 2)
          (gaussDeriv i (gaussDeriv l (J.coef j))) s z
        = (if i = l then term ((j : ℤ) - d - 2) (gaussDeriv i (gaussDeriv l (J.coef j))) s z else 0)
          + ∑ k ∈ range N, term ((j : ℤ) + k - d - 1)
              (J.a i l (k + 1) * gaussDeriv i (gaussDeriv l (J.coef j))) s z := by
      intro i l
      rw [Jet.aTaylor, sum_mul, sum_range_succ']
      rw [add_comm]
      congr 1
      · rw [hJ.a_zero]; split <;> simp
      · refine sum_congr rfl fun k _ => ?_
        rw [(hJ.a_homog i l (k + 1)).mul_term _ _ hs]
        congr 1
        push_cast
        ring
    have hb : ∀ i, J.bTaylor N z i * term ((j : ℤ) - d - 1) (gaussDeriv i (J.coef j)) s z
        = ∑ k ∈ range N, term ((j : ℤ) + k - d - 1) (J.b i k * gaussDeriv i (J.coef j)) s z := by
      intro i
      rw [Jet.bTaylor, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [(hJ.b_homog i k).mul_term _ _ hs]
      congr 1
      ring
    have hc : J.cTaylor N z * term ((j : ℤ) - d) (J.coef j) s z
        = ∑ k ∈ range N, term ((j : ℤ) + k - d - 1)
            (if 2 ≤ k + 1 then J.c (k + 1 - 2) * J.coef j else 0) s z := by
      rw [Jet.cTaylor, sum_mul]
      rcases N with _ | N
      · simp
      rw [sum_range_succ', if_neg (by omega),
        show term ((j : ℤ) + (0 : ℕ) - d - 1) (0 : Poly A d) s z = 0 by simp [term, gaussEval],
        add_zero, Nat.add_sub_cancel]
      refine sum_congr rfl fun k _ => ?_
      rw [(hJ.c_homog k).mul_term _ _ hs, if_pos (by omega), show k + 1 + 1 - 2 = k by omega]
      congr 1
      push_cast
      ring
    simp only [ha, hb, hc]
    simp only [T, L, ← termLinear_apply, Jet.step_apply _ (Nat.le_add_left 1 _), ← leading_eq,
      show (((j : ℤ) - d : ℤ) : ℝ) / 2 = (j : ℝ) / 2 - (d : ℝ) / 2 by push_cast; ring,
      map_sub, map_add, map_neg, map_sum, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
      sum_neg_distrib, Nat.add_sub_cancel, neg_add]
    rw [sum_comm (s := range N) (t := univ)]
    simp only [sum_comm (s := range N) (t := univ)]
    abel
  have htot : J.timeDeriv N s z
      + opApply (J.aTaylor N z) (J.bTaylor N z) (J.cTaylor N z) (J.kernel N s) z
      = C • (∑ j ∈ range (N + 1), L j + ∑ p ∈ range (N + 1) ×ˢ range N, T p) := by
    rw [J.opApply_kernel N _ _ _ hs z, Jet.timeDeriv, ← smul_add, ← sum_add_distrib,
      sum_congr rfl fun j _ => key j, sum_add_distrib, sum_product]
  rw [htot]
  congr 1
  rw [← sum_filter_add_sum_filter_not (range (N + 1) ×ˢ range N) (fun p => N ≤ p.1 + p.2) T]
  refine (add_left_comm _ _ _).trans (add_eq_left.2 ?_)
  rw [sum_range_succ', show L 0 = 0 by simp [L, J.leading_coef_zero, term, gaussEval], add_zero]
  have hsplit : ∑ p ∈ (range (N + 1) ×ˢ range N).filter (fun p => ¬N ≤ p.1 + p.2), T p
      = ∑ n ∈ range N, ∑ k ∈ range (n + 1), T (n - k, k) := by
    rw [sum_sigma' (range N) fun n => range (n + 1)]
    refine sum_bij' (fun p _ => (⟨p.1 + p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q _ => (q.1 - q.2, q.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_product, mem_range, mem_sigma, not_le] at h ⊢
      omega
    · rintro ⟨n, k⟩ h
      simp only [mem_filter, mem_product, mem_range, mem_sigma, not_le] at h ⊢
      omega
    · rintro ⟨a, b⟩ _
      simp
    · rintro ⟨n, k⟩ h
      simp only [mem_range, mem_sigma] at h
      simp only [Nat.sub_add_cancel (by omega : k ≤ n)]
    · rintro ⟨a, b⟩ _
      simp
  rw [hsplit, ← sum_add_distrib]
  refine sum_eq_zero fun n _ => ?_
  have hT : ∀ k ∈ range (n + 1), T (n - k, k)
      = termLinear ((n : ℤ) - d - 1) s z (J.step (k + 1) (J.coef (n - k))) := by
    intro k hk
    simp only [T, termLinear_apply]
    congr 1
    rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hk)]
    ring
  have hL : L (n + 1)
      = termLinear ((n : ℤ) - d - 1) s z (leading (((n : ℝ) + 1) / 2) (J.coef (n + 1))) := by
    simp only [L, termLinear_apply]
    push_cast
    ring_nf
  rw [sum_congr rfl hT, hL, ← map_sum, ← map_add, J.leading_coef, map_zero]

end HeatParametrix
