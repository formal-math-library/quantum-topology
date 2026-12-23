/-
The cut off heat parametrix solves the heat equation up to a uniformly small residual.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Formal

/-!
# The residual of the cut off parametrix

The coefficients of a Laplace type operator are given on a ball with their Taylor polynomials and
a bound for the remainders.  The formal parametrix, multiplied by a cutoff supported in the ball,
solves the heat equation up to a residual that is bounded, uniformly in space, by
`K * s ^ (N - 1 - d)` at time `s ^ 2`.  Taking for the coefficient algebra the continuous
functions on a compact set of centres makes the bound uniform in the centre.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

/-- A function of scale and point is of order `s ^ m` on the ball of radius `R`, uniformly for
scales in `(0, 1]`. -/
def IsOrder (R : ℝ) (m : ℤ) (f : ℝ → (Fin d → ℝ) → A) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z, ‖z‖ ≤ R → ‖f s z‖ ≤ K * s ^ m

namespace IsOrder

variable {R : ℝ} {m : ℤ} {f g : ℝ → (Fin d → ℝ) → A}

omit [NormedAlgebra ℝ A] in
/-- The zero function has every order. -/
theorem zero : IsOrder (A := A) (d := d) R m fun _ _ => 0 :=
  ⟨0, le_rfl, fun s _ _ z _ => by simp⟩

omit [NormedAlgebra ℝ A] in
/-- Sums of functions of order `s ^ m`. -/
theorem add (hf : IsOrder R m f) (hg : IsOrder R m g) :
    IsOrder R m fun s z => f s z + g s z := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨K + L, by positivity, fun s h0 h1 z hz => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hf s h0 h1 z hz) (hg s h0 h1 z hz)

omit [NormedAlgebra ℝ A] in
/-- Negatives of functions of order `s ^ m`. -/
theorem neg (hf : IsOrder R m f) : IsOrder R m fun s z => -f s z := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, fun s h0 h1 z hz => (norm_neg _).trans_le (hf s h0 h1 z hz)⟩

omit [NormedAlgebra ℝ A] in
/-- Finite sums of functions of order `s ^ m`. -/
theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → (Fin d → ℝ) → A}
    (hf : ∀ k ∈ S, IsOrder R m (f k)) : IsOrder R m fun s z => ∑ k ∈ S, f k s z := by
  induction S using Finset.cons_induction with
  | empty => simpa using zero
  | cons k S hk ih =>
    simp only [sum_cons]
    exact (hf k (mem_cons_self k S)).add (ih fun l hl => hf l (mem_cons_of_mem hl))

/-- A bounded scalar factor keeps the order. -/
theorem scalar_smul {χ : (Fin d → ℝ) → ℝ} {C : ℝ} (hχ : ∀ z, ‖z‖ ≤ R → |χ z| ≤ C)
    (hf : IsOrder R m f) : IsOrder R m fun s z => χ z • f s z := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨max C 0 * K, by positivity, fun s h0 h1 z hz => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul ((hχ z hz).trans (le_max_left _ _)) (hf s h0 h1 z hz) (norm_nonneg _)
    (le_max_right _ _)

/-- A term times a factor vanishing to order `r` has order `s ^ (l + r)`. -/
theorem mul_term {g : (Fin d → ℝ) → A} {C : ℝ} {r : ℕ}
    (hg : ∀ z, ‖z‖ ≤ R → ‖g z‖ ≤ C * ‖z‖ ^ r) (l : ℤ) (p : Poly A d) (h : m ≤ l + r) :
    IsOrder R m fun s z => g z * term l p s z := by
  obtain ⟨K, hK, hb⟩ := exists_norm_term_le p r h
  refine ⟨max C 0 * K, by positivity, fun s h0 h1 z hz => (norm_mul_le _ _).trans ?_⟩
  calc ‖g z‖ * ‖term l p s z‖ ≤ (max C 0 * ‖z‖ ^ r) * ‖term l p s z‖ := by
        refine mul_le_mul_of_nonneg_right ((hg z hz).trans ?_) (norm_nonneg _)
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * (K * s ^ m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb s h0 h1 z) (le_max_right _ _)
    _ = _ := (mul_assoc _ _ _).symm

end IsOrder

/-- Coefficients of a Laplace type operator with their Taylor jets on a ball: the remainders of
the second, first and zeroth order coefficients vanish to order `N + 1`, `N` and `N - 1`. -/
structure HasExpansion (J : Jet A d) (N : ℕ) (R : ℝ) (a : (Fin d → ℝ) → Fin d → Fin d → A)
    (b : (Fin d → ℝ) → Fin d → A) (c : (Fin d → ℝ) → A) : Prop extends J.IsTaylor where
  /-- The remainder of the second order coefficients. -/
  a_rem : ∃ C, ∀ z, ‖z‖ ≤ R → ∀ i j, ‖a z i j - J.aTaylor N z i j‖ ≤ C * ‖z‖ ^ (N + 1)
  /-- The remainder of the first order coefficients. -/
  b_rem : ∃ C, ∀ z, ‖z‖ ≤ R → ∀ i, ‖b z i - J.bTaylor N z i‖ ≤ C * ‖z‖ ^ N
  /-- The remainder of the zeroth order coefficient. -/
  c_rem : ∃ C, ∀ z, ‖z‖ ≤ R → ‖c z - J.cTaylor N z‖ ≤ C * ‖z‖ ^ (N - 1)

/-- The cut off parametrix. -/
def Jet.approx (J : Jet A d) (N : ℕ) (χ : (Fin d → ℝ) → ℝ) (s : ℝ) (z : Fin d → ℝ) : A :=
  χ z • J.kernel N s z

/-- The residual of the cut off parametrix in the heat equation. -/
def Jet.residual (J : Jet A d) (N : ℕ) (χ : (Fin d → ℝ) → ℝ)
    (a : (Fin d → ℝ) → Fin d → Fin d → A) (b : (Fin d → ℝ) → Fin d → A)
    (c : (Fin d → ℝ) → A) (s : ℝ) (z : Fin d → ℝ) : A :=
  χ z • J.timeDeriv N s z + opApply (a z) (b z) (c z) (J.approx N χ s) z

/-- The partial derivative of the kernel. -/
theorem Jet.partialDeriv_kernel (J : Jet A d) (N : ℕ) (i : Fin d) {s : ℝ} (hs : s ≠ 0) :
    partialDeriv i (J.kernel N s) = fun z =>
      (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
        ∑ j ∈ range (N + 1), term ((j : ℤ) - d - 1) (gaussDeriv i (J.coef j)) s z := by
  funext z
  have h := (HasFDerivAt.fun_sum fun (j : ℕ) (_ : j ∈ range (N + 1)) =>
    hasFDerivAt_term ((j : ℤ) - d) (J.coef j) hs z).fun_const_smul
      ((Real.sqrt (4 * Real.pi))⁻¹ ^ d)
  rw [partialDeriv, show J.kernel N s = fun y => (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
    ∑ j ∈ range (N + 1), term ((j : ℤ) - d) (J.coef j) s y from rfl, h.fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The scalar derivative of a cutoff vanishes outside its support. -/
theorem partialDeriv_eq_zero_of_notMem {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (i : Fin d)
    {u : (Fin d → ℝ) → B} {z : Fin d → ℝ} (h : z ∉ tsupport u) : partialDeriv i u z = 0 := by
  rw [partialDeriv, fderiv_of_notMem_tsupport ℝ h, zero_apply]

/-- The product rule for a scalar factor. -/
theorem partialDeriv_smul (i : Fin d) {χ : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : (Fin d → ℝ) → A} (hu : ContDiff ℝ ∞ u) :
    partialDeriv i (fun y => χ y • u y)
      = fun y => partialDeriv i χ y • u y + χ y • partialDeriv i u y := by
  funext y
  rw [partialDeriv, fderiv_fun_smul (hχ.differentiable (by simp)).differentiableAt
    (hu.differentiable (by simp)).differentiableAt]
  simp [partialDeriv, add_comm]

/-- The operator on a function multiplied by a scalar cutoff. -/
theorem opApply_smul (a : Fin d → Fin d → A) (b : Fin d → A) (c : A)
    {χ : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) {u : (Fin d → ℝ) → A} (hu : ContDiff ℝ ∞ u)
    (z : Fin d → ℝ) :
    opApply a b c (fun y => χ y • u y) z = χ z • opApply a b c u z
      + (-(∑ i, ∑ j, (partialDeriv j χ z • (a i j * partialDeriv i u z)
            + partialDeriv i χ z • (a i j * partialDeriv j u z)
            + partialDeriv i (partialDeriv j χ) z • (a i j * u z)))
        + ∑ i, partialDeriv i χ z • (b i * u z)) := by
  have hadd : ∀ (i : Fin d) (f g : (Fin d → ℝ) → A), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      partialDeriv i (fun y => f y + g y) = fun y => partialDeriv i f y + partialDeriv i g y := by
    intro i f g hf hg
    funext y
    rw [partialDeriv, fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
      (hg.differentiable (by simp)).differentiableAt, add_apply]
    rfl
  have h2 : ∀ i j, partialDeriv i (partialDeriv j fun y => χ y • u y) z
      = partialDeriv j χ z • partialDeriv i u z + partialDeriv i χ z • partialDeriv j u z
        + partialDeriv i (partialDeriv j χ) z • u z
        + χ z • partialDeriv i (partialDeriv j u) z := by
    intro i j
    have h1 : ContDiff ℝ ∞ fun y => partialDeriv j χ y • u y :=
      (contDiff_partialDeriv j hχ).smul hu
    have h2 : ContDiff ℝ ∞ fun y => χ y • partialDeriv j u y :=
      hχ.smul (contDiff_partialDeriv j hu)
    rw [partialDeriv_smul j hχ hu, hadd i _ _ h1 h2,
      partialDeriv_smul i (contDiff_partialDeriv j hχ) hu,
      partialDeriv_smul i hχ (contDiff_partialDeriv j hu)]
    simp only [add_comm, add_left_comm, add_assoc]
  simp only [opApply, h2]
  simp only [partialDeriv_smul _ hχ hu, mul_add, mul_smul_comm, smul_add, smul_neg, smul_sum,
    sum_add_distrib, neg_add]
  abel

/-- The operator on the kernel, split into its Taylor part and the remainders. -/
theorem Jet.opApply_kernel_split (J : Jet A d) (N : ℕ) (a : Fin d → Fin d → A) (b : Fin d → A)
    (c : A) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    opApply a b c (J.kernel N s) z
      = opApply (J.aTaylor N z) (J.bTaylor N z) (J.cTaylor N z) (J.kernel N s) z
        + ∑ j ∈ range (N + 1), (Real.sqrt (4 * Real.pi))⁻¹ ^ d • opApply (a - J.aTaylor N z)
            (b - J.bTaylor N z) (c - J.cTaylor N z) (term ((j : ℤ) - d) (J.coef j) s) z := by
  rw [← smul_sum, ← J.opApply_kernel N _ _ _ hs z, ← opApply_add_coeff, add_sub_cancel,
    add_sub_cancel, add_sub_cancel]

/-- The terms with derivatives of the cutoff, on the kernel. -/
theorem Jet.commutator_kernel (J : Jet A d) (N : ℕ) (a : Fin d → Fin d → A) (b : Fin d → A)
    (χ : (Fin d → ℝ) → ℝ) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    -(∑ i, ∑ j, (partialDeriv j χ z • (a i j * partialDeriv i (J.kernel N s) z)
          + partialDeriv i χ z • (a i j * partialDeriv j (J.kernel N s) z)
          + partialDeriv i (partialDeriv j χ) z • (a i j * J.kernel N s z)))
        + ∑ i, partialDeriv i χ z • (b i * J.kernel N s z)
      = ∑ l ∈ range (N + 1), (Real.sqrt (4 * Real.pi))⁻¹ ^ d •
        (-(∑ i, ∑ j,
            ((partialDeriv j χ z • a i j) * term ((l : ℤ) - d - 1) (gaussDeriv i (J.coef l)) s z
              + (partialDeriv i χ z • a i j) * term ((l : ℤ) - d - 1) (gaussDeriv j (J.coef l)) s z
              + (partialDeriv i (partialDeriv j χ) z • a i j)
                * term ((l : ℤ) - d) (J.coef l) s z))
          + ∑ i, (partialDeriv i χ z • b i) * term ((l : ℤ) - d) (J.coef l) s z) := by
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  have hk : J.kernel N s z = ∑ l ∈ range (N + 1), C • term ((l : ℤ) - d) (J.coef l) s z := smul_sum
  simp only [J.partialDeriv_kernel N _ hs, hk]
  simp only [smul_sum, mul_sum, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg, sum_add_distrib,
    sum_neg_distrib, smul_comm C, sum_comm (s := range (N + 1)) (t := (univ : Finset (Fin d)))]
  simp only [C]

/-- **The residual bound.**  The cut off parametrix solves the heat equation up to a residual of
order `s ^ (N - 1 - d)`, uniformly in space. -/
theorem HasExpansion.exists_norm_residual_le {J : Jet A d} {N : ℕ} {R : ℝ}
    {a : (Fin d → ℝ) → Fin d → Fin d → A} {b : (Fin d → ℝ) → Fin d → A}
    {c : (Fin d → ℝ) → A} (h : HasExpansion J N R a b c) (hN : 1 ≤ N)
    {χ : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {ρ : ℝ} (hρ : 0 < ρ) (hone : ∀ z, ‖z‖ < ρ → χ z = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z,
      ‖J.residual N χ a b c s z‖ ≤ K * s ^ ((N : ℤ) - 1 - d) := by
  set m : ℤ := (N : ℤ) - 1 - d
  obtain ⟨Ca, hCa⟩ := h.a_rem
  obtain ⟨Cb, hCb⟩ := h.b_rem
  obtain ⟨Cc, hCc⟩ := h.c_rem
  have hcomp := isCompact_closedBall (0 : Fin d → ℝ) R
  have hbound : ∀ (f : (Fin d → ℝ) → A),
      Continuous f → ∃ M, ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ M := by
    intro f hf
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun z hz => hM z (by simpa [dist_zero_right] using hz)⟩
  have hboundR : ∀ (f : (Fin d → ℝ) → ℝ),
      Continuous f → ∃ M, ∀ z, ‖z‖ ≤ R → |f z| ≤ M := by
    intro f hf
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun z hz => hM z (by simpa [dist_zero_right] using hz)⟩
  have ha : ∀ i j, ∃ M, ∀ z, ‖z‖ ≤ R → ‖a z i j‖ ≤ M := by
    intro i j
    obtain ⟨M, hM⟩ := hbound (fun z => J.aTaylor N z i j)
      (continuous_finsetSum _ fun m _ => continuous_evalAt _)
    refine ⟨max Ca 0 * R ^ (N + 1) + M, fun z hz => ?_⟩
    rw [← sub_add_cancel (a z i j) (J.aTaylor N z i j)]
    refine (norm_add_le _ _).trans (add_le_add ((hCa z hz i j).trans ?_) (hM z hz))
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
      (le_max_right _ _)
  have hb : ∀ i, ∃ M, ∀ z, ‖z‖ ≤ R → ‖b z i‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hbound (fun z => J.bTaylor N z i)
      (continuous_finsetSum _ fun m _ => continuous_evalAt _)
    refine ⟨max Cb 0 * R ^ N + M, fun z hz => ?_⟩
    rw [← sub_add_cancel (b z i) (J.bTaylor N z i)]
    refine (norm_add_le _ _).trans (add_le_add ((hCb z hz i).trans ?_) (hM z hz))
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
      (le_max_right _ _)
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  -- the coefficient remainders
  have hrem : IsOrder R m fun s z => ∑ j ∈ range (N + 1),
      C • opApply (a z - J.aTaylor N z) (b z - J.bTaylor N z) (c z - J.cTaylor N z)
        (term ((j : ℤ) - d) (J.coef j) s) z := by
    refine IsOrder.sum _ fun j _ => ?_
    have hX : IsOrder R m fun s z =>
        -(∑ i, ∑ k, (a z i k - J.aTaylor N z i k)
          * term ((j : ℤ) - d - 2) (gaussDeriv i (gaussDeriv k (J.coef j))) s z)
        + ∑ i, (b z i - J.bTaylor N z i) * term ((j : ℤ) - d - 1) (gaussDeriv i (J.coef j)) s z
        + (c z - J.cTaylor N z) * term ((j : ℤ) - d) (J.coef j) s z := by
      refine ((IsOrder.sum _ fun i _ => IsOrder.sum _ fun k _ =>
        IsOrder.mul_term (fun z hz => hCa z hz i k) _ _ ?_).neg.add
        (IsOrder.sum _ fun i _ => IsOrder.mul_term (fun z hz => hCb z hz i) _ _ ?_)).add
        (IsOrder.mul_term hCc _ _ ?_)
      all_goals simp only [m]; push_cast [Nat.cast_sub hN]; omega
    obtain ⟨K, hK, hKb⟩ := IsOrder.scalar_smul (χ := fun _ => C) (C := |C|)
      (fun _ _ => le_rfl) hX
    refine ⟨K, hK, fun s h0 h1 z hz => ?_⟩
    simp only [opApply_term _ _ _ _ _ h0.ne', Pi.sub_apply]
    exact hKb s h0 h1 z hz
  -- the pairs of high order
  have hhigh : IsOrder R m fun s z =>
      C • ∑ p ∈ (range (N + 1) ×ˢ range N).filter (fun p => N ≤ p.1 + p.2),
        term ((p.1 : ℤ) + p.2 - d - 1) (J.step (p.2 + 1) (J.coef p.1)) s z := by
    refine IsOrder.scalar_smul (C := |C|) (fun _ _ => le_rfl) (IsOrder.sum _ fun p hp => ?_)
    simp only [mem_filter] at hp
    obtain ⟨K, hK, hb⟩ := exists_norm_term_le (m := (p.1 : ℤ) + p.2 - d - 1) (m₀ := m)
      (J.step (p.2 + 1) (J.coef p.1)) 0 (by simp only [m]; omega)
    exact ⟨K, hK, fun s h0 h1 z _ => by simpa using hb s h0 h1 z⟩
  -- the derivatives of the cutoff
  have hcut : ∀ (g : (Fin d → ℝ) → A) (χ' : (Fin d → ℝ) → ℝ), Continuous χ' →
      (∀ z, ‖z‖ < ρ → χ' z = 0) → (∃ M, ∀ z, ‖z‖ ≤ R → ‖g z‖ ≤ M) → ∀ (l : ℤ) (p : Poly A d),
      IsOrder R m fun s z => (χ' z • g z) * term l p s z := by
    intro g χ' hc h0 ⟨M, hM⟩ l p
    obtain ⟨M', hM'⟩ := hboundR χ' hc
    refine IsOrder.mul_term (C := |M'| * |M| / ρ ^ (m - l).toNat) (r := (m - l).toNat)
      (fun z hz => ?_) l p (by omega)
    rcases lt_or_ge ‖z‖ ρ with hlt | hge
    · rw [h0 z hlt, zero_smul, norm_zero]
      positivity
    rw [norm_smul, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ _)]
    refine mul_le_mul ?_ (pow_le_pow_left₀ hρ.le hge _) (by positivity) (by positivity)
    exact mul_le_mul ((hM' z hz).trans (le_abs_self _)) ((hM z hz).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have hχ0 : ∀ (i : Fin d) z, ‖z‖ < ρ → partialDeriv i χ z = 0 := by
    intro i z hz
    have he : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact hone y hy
    rw [partialDeriv, he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
  have hχ00 : ∀ (i j : Fin d) z, ‖z‖ < ρ → partialDeriv i (partialDeriv j χ) z = 0 := by
    intro i j z hz
    have he : partialDeriv j χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact hχ0 j y hy
    rw [partialDeriv, he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
  have hχc : ∀ i, Continuous (partialDeriv i χ) := fun i => (contDiff_partialDeriv i hχ).continuous
  have hχcc : ∀ i j, Continuous (partialDeriv i (partialDeriv j χ)) := fun i j =>
    (contDiff_partialDeriv i (contDiff_partialDeriv j hχ)).continuous
  have hcomm : IsOrder R m fun s z => ∑ l ∈ range (N + 1), C •
      (-(∑ i, ∑ j,
          ((partialDeriv j χ z • a z i j) * term ((l : ℤ) - d - 1) (gaussDeriv i (J.coef l)) s z
            + (partialDeriv i χ z • a z i j) * term ((l : ℤ) - d - 1) (gaussDeriv j (J.coef l)) s z
            + (partialDeriv i (partialDeriv j χ) z • a z i j)
              * term ((l : ℤ) - d) (J.coef l) s z))
        + ∑ i, (partialDeriv i χ z • b z i) * term ((l : ℤ) - d) (J.coef l) s z) := by
    refine IsOrder.sum _ fun l _ => IsOrder.scalar_smul (C := |C|) (fun _ _ => le_rfl)
      ((IsOrder.sum _ fun i _ => IsOrder.sum _ fun j _ => ?_).neg.add
        (IsOrder.sum _ fun i _ => hcut _ _ (hχc i) (hχ0 i) (hb i) _ _))
    exact ((hcut _ _ (hχc j) (hχ0 j) (ha i j) _ _).add
      (hcut _ _ (hχc i) (hχ0 i) (ha i j) _ _)).add
      (hcut _ _ (hχcc i j) (hχ00 i j) (ha i j) _ _)
  obtain ⟨Cχ, hCχ⟩ := hboundR χ hχ.continuous
  obtain ⟨K, hK, hKb⟩ := (IsOrder.scalar_smul hCχ (hhigh.add hrem)).add hcomm
  refine ⟨K, hK, fun s h0 h1 z => ?_⟩
  rcases le_or_gt ‖z‖ R with hz | hz
  swap
  · have hnot : z ∉ tsupport χ := fun hmem =>
      hz.not_ge (by simpa [dist_zero_right] using hsupp hmem)
    have hev : J.approx N χ s =ᶠ[𝓝 z] fun _ => (0 : A) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
      simp [Jet.approx, image_eq_zero_of_notMem_tsupport hy]
    have hev' : ∀ j, partialDeriv j (J.approx N χ s) =ᶠ[𝓝 z] fun _ => (0 : A) := by
      intro j
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [partialDeriv, hy.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
    have e : J.residual N χ a b c s z = 0 := by
      have e1 : ∀ j, partialDeriv j (J.approx N χ s) z = 0 := fun j => (hev' j).eq_of_nhds
      have e2 : ∀ i j, partialDeriv i (partialDeriv j (J.approx N χ s)) z = 0 := fun i j => by
        rw [partialDeriv, (hev' j).fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
      simp [Jet.residual, opApply, e1, e2, hev.eq_of_nhds, image_eq_zero_of_notMem_tsupport hnot]
    rw [e, norm_zero]
    positivity
  refine le_of_eq_of_le (congrArg _ ?_) (hKb s h0 h1 z hz)
  rw [Jet.residual, show J.approx N χ s = fun y => χ y • J.kernel N s y from rfl,
    opApply_smul _ _ _ hχ (J.contDiff_kernel N s) z, J.opApply_kernel_split N (a z) (b z) (c z) h0.ne' z,
    J.commutator_kernel N (a z) (b z) χ h0.ne' z]
  simp only [C]
  rw [← h.toIsTaylor.timeDeriv_add_opApply N h0.ne' z]
  simp only [smul_add]
  abel

end HeatParametrix
