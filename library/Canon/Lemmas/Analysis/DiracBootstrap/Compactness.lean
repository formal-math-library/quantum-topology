/-
Bounds in every local Sobolev norm give bounds on all derivatives and convergent subsequences.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Canon.Lemmas.Analysis.DiracSystem.Smooth
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds in every local Sobolev norm

A family that is bounded in every local Sobolev norm on an open set has all derivatives bounded
on compact subsets, since a function with compact support is bounded by the square mean of its
mixed derivative along a basis.  So on a convex open subset a sequence of such functions has a
subsequence that converges with all derivatives.

## Main results

* `DiracSystem.exists_norm_iteratedFDeriv_le`: the bounds on the derivatives.
* `DiracSystem.exists_subseq_tendsto_of_isBddSobolev`: the subsequence.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {α : Type*} {ι : Type*} [Fintype ι] {b : Module.Basis ι ℝ E} {U : Set E}

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- The derivatives along a list of a bounded family are bounded. -/
theorem IsBddSobolev.isLocBdd_derivList {L : List ι} {k : ℕ} {u : α → E → F}
    (h : IsBddSobolev μ b U k u) (hL : L.length ≤ k) :
    IsLocBdd μ 2 U fun n => derivList b L (u n) := by
  induction L generalizing k u with
  | nil => exact h.isLocBdd
  | cons i L ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 :=
      ⟨k - 1, by simp only [List.length_cons] at hL; omega⟩
    exact ih (h.deriv i) (by simp only [List.length_cons] at hL; omega)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- A bound on every derivative along the vectors of a basis bounds the iterated derivatives. -/
theorem exists_norm_iteratedFDeriv_le_of_derivList (b : Module.Basis ι ℝ E) {u : α → E → F}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (k : ℕ)
    (h : ∀ L : List ι, L.length = k → ∃ C, ∀ n x, ‖derivList b L (u n) x‖ ≤ C) :
    ∃ C, ∀ n x, ‖iteratedFDeriv ℝ k (u n) x‖ ≤ C := by
  induction k generalizing u with
  | zero =>
    obtain ⟨C, hC⟩ := h [] rfl
    exact ⟨C, fun n x => (norm_iteratedFDeriv_zero).trans_le (hC n x)⟩
  | succ k ih =>
    have hd := fun i n => contDiff_fderiv_apply (hu n) (b i)
    choose C hC using fun i => ih (u := fun n x => fderiv ℝ (u n) x (b i)) (hd i)
      fun L hL => h (i :: L) (by simp [hL])
    set T : ι → F →L[ℝ] (E →L[ℝ] F) := fun i =>
      ContinuousLinearMap.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (b.coord i))
    refine ⟨∑ i, ‖T i‖ * C i, fun n x => ?_⟩
    have he : fderiv ℝ (u n) = fun y => ∑ i, T i (fderiv ℝ (u n) y (b i)) := by
      funext y
      refine ContinuousLinearMap.ext fun w => ?_
      conv_lhs => rw [← b.sum_repr w, map_sum]
      simp [T]
    have hs : ∀ i, ContDiff ℝ ∞ fun y => T i (fderiv ℝ (u n) y (b i)) := fun i =>
      (T i).contDiff.comp (hd i n)
    rw [← norm_iteratedFDeriv_fderiv, he,
      iteratedFDeriv_sum fun i _ => (hs i).of_le (by exact_mod_cast le_top), Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC i n x) (norm_nonneg (T i)))
    exact (T i).norm_iteratedFDeriv_comp_left (f := fun y => fderiv ℝ (u n) y (b i))
      (hd i n).contDiffAt (WithTop.coe_le_coe.2 le_top)

omit [FiniteDimensional ℝ F] in
/-- A family bounded in every local Sobolev norm has its derivatives of every order bounded on
each compact subset. -/
theorem exists_norm_iteratedFDeriv_le (hU : IsOpen U) {u : α → E → F}
    (h : ∀ k, IsBddSobolev μ b U k u) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∃ C, ∀ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u n) x‖ ≤ C := by
  obtain ⟨χ, hχ, hχs, hχU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK hU hKU
  have hz : ∀ m, IsBddSobolev μ b U m fun n x => χ x • u n x := fun m =>
    ((h m).clm_apply hU (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.contDiffOn.smul contDiffOn_const)).congr hU fun n x _ => by simp
  have hsm : ∀ n, ContDiff ℝ ∞ fun x => χ x • u n x := fun n =>
    contDiff_smul_of_contDiffOn hU hχ hχU ((h 0).contDiffOn n)
  have hbd : ∀ L : List ι, ∃ C, ∀ n x, ‖derivList b L (fun y => χ y • u n y) x‖ ≤ C := fun L => by
    obtain ⟨C, hC0, hC⟩ := exists_sup_le (F := F) μ b (hχs : IsCompact (tsupport χ))
    have hap : ∀ (L₁ L₂ : List ι) (φ : E → F),
        derivList b L₂ (derivList b L₁ φ) = derivList b (L₁ ++ L₂) φ := fun L₁ => by
      induction L₁ with
      | nil => exact fun L₂ φ => rfl
      | cons i L₁ ih => exact fun L₂ φ => ih L₂ _
    obtain ⟨A, hA⟩ := ((hz _).isLocBdd_derivList (L := L ++ Finset.univ.toList) le_rfl).2
      (tsupport χ) hχs hχU
    refine ⟨C * Real.sqrt A, fun n x => ?_⟩
    have hsub := tsupport_smul_subset_left χ (u n)
    obtain ⟨h1, h2, h3⟩ := contDiff_derivList b L (hsm n) hχs.smul_right
    refine (hC _ h1 (h3.trans hsub) x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC0)
    rw [hap, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hy (hsub
        ((contDiff_derivList b (L ++ Finset.univ.toList) (hsm n) hχs.smul_right).2.2 hm))]
      simp]
    exact hA n
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_derivList b hsm k fun L _ => hbd L
  refine ⟨C, fun n x hx => le_of_eq_of_le ?_ (hC n x)⟩
  have he : u n =ᶠ[𝓝 x] fun y => χ y • u n y :=
    eventually_of_mem (hW.mem_nhds (hKW hx)) fun y hy => by simp [hW1 y hy]
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- On a convex open subset a sequence that is bounded in every local Sobolev norm has a
subsequence that converges to a smooth map with all derivatives, locally uniformly. -/
theorem exists_subseq_tendsto_of_isBddSobolev (hU : IsOpen U) {u : ℕ → E → F}
    (h : ∀ k, IsBddSobolev μ b U k u) {s : Set E} (hs : IsOpen s) (hsc : Convex ℝ s)
    (hsU : s ⊆ U) :
    ∃ (φ : ℕ → ℕ) (w : E → F), StrictMono φ ∧ ContDiffOn ℝ ∞ w s ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) w atTop s ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (u (φ n)))
        (iteratedFDeriv ℝ k w) atTop s := by
  obtain ⟨φ, w, hφ, hw, h0, hk⟩ := FloerAnalysis.exists_subseq_contDiffOn_tendsto hsc
    hs.uniqueDiffOn (f := u) fun x hx => by
      obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
      refine ⟨r, hr, Eventually.of_forall fun n => ((h 0).contDiffOn n).mono
        (inter_subset_left.trans hsU), fun k => ?_⟩
      obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hU h (isCompact_closedBall x r)
        (hrs.trans hsU) k
      refine ⟨C, Eventually.of_forall fun n y hy => ?_⟩
      rw [iteratedFDerivWithin_of_isOpen k hs hy.1]
      exact hC n y (ball_subset_closedBall hy.2)
  exact ⟨φ, w, hφ, hw, h0, fun k => ((hk k).congr fun n => iteratedFDerivWithin_of_isOpen k hs
    ).congr_right (iteratedFDerivWithin_of_isOpen k hs)⟩

end DiracSystem
