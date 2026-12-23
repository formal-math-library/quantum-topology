/-
Gaps of weights for operators which are not symmetric.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.BoundedSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGrowth
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Gaps of weights

Let `D` be a diagonal operator on a Hilbert space whose eigenvalues leave every bounded set, and let
`B` be a bounded operator, symmetric or not.  If `D + B` has no imaginary eigenvalue, then the
equation `v' + D v + B v = f` has a Green operator on bounded paths, also after small exponential
weights.

## Main results

* `SemilinearFlow.exists_isEndOperator`: the Green operator.
* `SemilinearFlow.exists_isEndGap`: the gap of weights.
-/

open Asymptotics Filter Set Topology
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

variable {ι S H : Type*} [Countable ι] [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  {i A : S →ₗ[ℝ] H} {e : ι → S} {B : H →L[ℝ] H} {c : ℝ}
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
include hie hAe

omit [Countable ι] [CompleteSpace H] in
private theorem isSolution_of_isWeak {f v : ℝ → H} (h : IsWeak i A (fun _ => B) f v) :
    IsSolution b lam (fun t => f t - B (v t)) v := by
  simpa only [zero_sub, _root_.neg_apply, ← sub_eq_add_neg] using
    (h.change fun _ => 0).isSolution hie hAe

/-- Bounded solutions are unique. -/
theorem eq_zero_of_isWeak (h : IsClear b lam B c) (hc : 0 < c) {v : ℝ →ᵇ H}
    (hv : IsWeak i A (fun _ => B) 0 v) : v = 0 := by
  obtain ⟨C, -, hC⟩ := exists_norm_solution_le h hc
  refine norm_le_zero_iff.1 ((hC 0 v (isSolution_of_isWeak hie hAe hv)).trans_eq ?_)
  rw [norm_zero, mul_zero]

/-- **The Green operator** of an end which is bounded below on the imaginary axis. -/
theorem exists_isEndOperator (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (h : IsClear b lam B c) (hc : 0 < c) :
    ∃ G, IsEndOperator i A B G := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_solution_le h hc
  have hex (f : ℝ →ᵇ H) : ∃ v : ℝ →ᵇ H, IsWeak i A (fun _ => B) f v := by
    obtain ⟨v, hv⟩ := hasBoundedSolution hfin h hc f
    refine ⟨v, ?_⟩
    have h1 := (IsSolution.isWeak hie hAe hsymm
      (f := f - mulOp (BoundedContinuousFunction.const ℝ B) v) hv).change fun _ => B
    simpa using h1
  choose v hv using hex
  have huniq {f : ℝ → H} {v w : ℝ →ᵇ H} (h₁ : IsWeak i A (fun _ => B) f v)
      (h₂ : IsWeak i A (fun _ => B) f w) : v = w := by
    have h3 := h₁.sub h₂
    rw [sub_self] at h3
    exact sub_eq_zero.1 (eq_zero_of_isWeak hie hAe h hc h3)
  set G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := LinearMap.mkContinuous
    { toFun := v
      map_add' := fun f g => huniq (hv (f + g)) ((hv f).add (hv g))
      map_smul' := fun r f => huniq (hv (r • f)) ((hv f).smul r) }
    C fun f => hC f (v f) (isSolution_of_isWeak hie hAe (hv f))
  have hG (f : ℝ →ᵇ H) : IsWeak i A (fun _ => B) f (G f) := hv f
  refine ⟨G, hG, fun v hv => eq_zero_of_isWeak hie hAe h hc hv, fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := (Set.Countable.dense_compl ℝ (countable_range lam)).nonempty
  obtain ⟨G', hG'⟩ := exists_isEndOperator_shift (i := i) (A := A) (b := b) (lam := lam) (B₁ := 0)
    hie (fun k => by simp [hAe]) hsymm (fun x y => by simp) hfin (c := m)
      fun k hk => hm ⟨k, hk⟩
  rw [zero_sub] at hG'
  set T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ContinuousLinearMap.id ℝ _ -
    mulOp (BoundedContinuousFunction.const ℝ (B + m • ContinuousLinearMap.id ℝ H)) ∘L G
  have hGT (f : ℝ →ᵇ H) : G f = G' (T f) := by
    have h1 := ((hG f).change fun _ => -(m • ContinuousLinearMap.id ℝ H)).sub (hG'.isWeak (T f))
    refine sub_eq_zero.1 (hG'.eq_zero _ ?_)
    convert h1 using 1
    · funext t
      simp [T]
      module
    · rfl
  obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ := hG'.exists_low (δ / (‖T‖ + 1)) (by positivity)
  refine ⟨W, |L| * ‖T‖, G₀ ∘L T, hW, fun f t => hmem _ t, ?_, fun f s t => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun f => ?_
    have h1 := (G' - G₀).le_opNorm (T f)
    rw [sub_apply, ← hGT] at h1
    refine h1.trans ((mul_le_mul hclose (T.le_opNorm f) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ.le (norm_nonneg f)]
  · refine (hlip (T f) s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self L) (T.le_opNorm f) (norm_nonneg _) (abs_nonneg L)

/-- **Gaps of weights** where no eigenvalue has its real part. -/
theorem isEndGap_of_isClear (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {μ : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (h : ∀ m, |m| ≤ μ → IsClear b lam (B - m • ContinuousLinearMap.id ℝ H) c) :
    IsEndGap i A B μ := by
  have h' (τ : ℝ) (hτ : |τ| < μ) : IsClear b lam (B + τ • ContinuousLinearMap.id ℝ H) c := by
    have h1 := h (-τ) (by rw [abs_neg]; exact hτ.le)
    rwa [neg_smul, sub_neg_eq_add] at h1
  refine ⟨hμ, fun τ hτ => exists_isEndOperator hie hAe hsymm hfin (h' τ hτ) hc, ?_⟩
  have key {τ σ : ℝ} (hτ : |τ| < μ) (hσ : |σ| < μ) (hle : σ ≤ τ) {g k v w : ℝ →ᵇ H}
      (hv : IsWeak i A (fun _ => B + τ • ContinuousLinearMap.id ℝ H) g v)
      (hw : IsWeak i A (fun _ => B + σ • ContinuousLinearMap.id ℝ H) k w)
      (hgk : ∀ t, k t = Real.exp ((τ - σ) * t) • g t) (t : ℝ) :
      w t = Real.exp ((τ - σ) * t) • v t := by
    set r := τ - σ
    have hr : 0 ≤ r := sub_nonneg.2 hle
    have hd (x : ℝ) : HasDerivAt (fun s => r * s) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have hz : IsWeak i A (fun _ => B + σ • ContinuousLinearMap.id ℝ H) 0
        fun s => w s - Real.exp (r * s) • v s := by
      convert hw.sub ((hv.expSmul hd).change fun _ => B + σ • ContinuousLinearMap.id ℝ H) using 1
      · funext s
        simp [hgk, r]
        module
      · rfl
    have hzb (s : ℝ) : ‖w s - Real.exp (r * s) • v s‖ ≤ ‖w‖ + Real.exp (r * s) * ‖v‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (w.norm_coe_le_norm s) ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm s) (Real.exp_pos _).le
    have hO := isBigO_exp_atTop hie hAe (μ₀ := σ + μ) (μ₁ := σ - μ) (μ := -r) (μ' := 0)
      (B₀ := B + σ • ContinuousLinearMap.id ℝ H) hc (fun m hm => ?_) hz continuous_zero
      (by fun_prop) continuous_const tendsto_const_nhds (isBigO_zero _ _) (.of_bound (‖w‖ + ‖v‖) ?_)
      (by linarith [(abs_lt.1 hτ).2]) (by linarith [(abs_lt.1 hσ).1])
    · obtain ⟨C, hC⟩ := hO.bound
      obtain ⟨T, hT⟩ := eventually_atTop.1 hC
      have hb (s : ℝ) : ‖w s - Real.exp (r * s) • v s‖ ≤ max C (‖w‖ + Real.exp (r * T) * ‖v‖) := by
        obtain hs | hs := le_total T s
        · refine (hT s hs).trans ((le_of_eq ?_).trans (le_max_left _ _))
          simp
        · refine ((hzb s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hr)) (norm_nonneg v)))).trans
              (le_max_right _ _)
      have h0 := eq_zero_of_isWeak hie hAe (h' σ hσ) hc
        (v := BoundedContinuousFunction.ofNormedAddCommGroup _ (by fun_prop) _ hb) hz
      exact sub_eq_zero.1 (DFunLike.congr_fun h0 t)
    · convert h (m - σ) (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩) using 1
      module
    · filter_upwards [eventually_ge_atTop 0] with s hs
      refine (hzb s).trans ?_
      have h1 : 1 ≤ Real.exp (r * s) := Real.one_le_exp (mul_nonneg hr hs)
      rw [neg_neg, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul]
      nlinarith [norm_nonneg w, norm_nonneg v]
  intro τ σ hτ hσ g k v w hv hw hgk t
  obtain hle | hle := le_total σ τ
  · exact key hτ hσ hle hv hw hgk t
  · have hneg (t : ℝ) : Real.exp ((τ - σ) * t) * Real.exp ((σ - τ) * t) = 1 := by
      rw [← Real.exp_add, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, Real.exp_zero]
    rw [key hσ hτ hle hw hv (fun t => by rw [hgk, smul_smul, mul_comm, hneg, one_smul]) t,
      smul_smul, hneg, one_smul]

omit [Countable ι] hie hAe in
/-- **A gap of weights** around zero, if there are no imaginary eigenvalues. -/
theorem exists_isEndGap (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hB : ∀ τ, ¬ IsEigenvalueAt b lam B 0 τ) :
    ∃ μ, IsEndGap (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) B μ := by
  have := countable_of_eigenvalues hfin
  obtain ⟨μ, hμ, h1⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B
  obtain ⟨c, hc, h2⟩ := exists_isClear (b := b) (B := B) hfin (isCompact_Icc (a := -μ) (b := μ))
    fun m hm ω => by
      obtain rfl | hm0 := eq_or_ne m 0
      · exact hB ω
      · exact h1 m ω hm0 (abs_le.2 hm)
  refine ⟨μ, isEndGap_of_isClear (e := fun k => Finsupp.single k 1) (fun k => by simp)
    (fun k => by simp) (fun φ ψ => ?_) hfin hμ hc fun m hm => h2 m (abs_le.1 hm)⟩
  have h3 (φ : ι →₀ ℝ) : IsDiagonal b lam (Finsupp.linearCombination ℝ b φ)
      (Finsupp.linearCombination ℝ (fun k => lam k • b k) φ) := fun k => by
    classical
    have h := orthonormal_iff_ite.1 b.orthonormal
    simp [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right, h, mul_comm]
  exact (h3 φ).inner_eq (h3 ψ)

end SemilinearFlow
