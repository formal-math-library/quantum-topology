/-
Compactness of the solutions of split quadratic equations on the scale.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Split
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.SpectralFlow.RegularScale.Precompact

/-!
# Compactness of the solutions of split quadratic equations

Let sections `p n` be bounded in square mean, with a part `P` bounded pointwise in every chart,
and solve in the charts a quadratic equation of split shape with inhomogeneous terms bounded in
every local Sobolev norm.  Then a subsequence converges in every order of the scale to a smooth
section, so with all derivatives of its readings uniformly on compact sets.

## Main results

* `DiracSystem.Readings.IsDirac.exists_subseq_tendsto_embed_of_split`: the subsequence.
* `DiracSystem.Readings.IsDirac.tendstoUniformlyOn_iteratedFDeriv_read`: convergence in every
  order gives uniform convergence of all derivatives of the readings.
-/

open MeasureTheory Module Set Filter UniformSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b)

include h

/-- A sequence that converges in every order converges with all derivatives in every chart,
uniformly on compact sets. -/
theorem tendstoUniformlyOn_iteratedFDeriv_read {α : Type*} {l : Filter α} {p : α → S} {q : S}
    (hp : ∀ m, Tendsto (fun n => h.solvableOperator.embed m (p n)) l
      (𝓝 (h.solvableOperator.embed m q))) (c : κ) (j : ℕ) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ X.domain c) :
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (X.read c (p n)))
      (iteratedFDeriv ℝ j (X.read c q)) l K := by
  obtain ⟨C, hC, hb⟩ := h.exists_norm_iteratedFDeriv_read_le (le_refl (j + Fintype.card ι)) c hK hKU
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 (hp (j + Fintype.card ι)) (ε / (C + 1)) (by positivity)]
    with n hn x hx
  rw [dist_comm, dist_eq_norm, ← map_sub, h.solvableOperator.norm_embed] at hn
  have hd : ∀ r : S, ContDiffAt ℝ j (X.read c r) x := fun r =>
    ((X.contDiffOn_read c r).contDiffAt ((X.isOpen_domain c).mem_nhds (hKU hx))).of_le
      (by exact_mod_cast le_top)
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hd q) (hd (p n)), ← map_sub]
  refine (hb _ x hx).trans_lt ?_
  calc C * ‖(h.solvableOperator.shiftEquiv ^ (j + Fintype.card ι)) (q - p n)‖
      ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hC
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Compactness.**  Solutions of a split quadratic equation that are bounded in square mean,
with their part `P` bounded pointwise, have a subsequence converging in every order to a smooth
section. -/
theorem exists_subseq_tendsto_embed_of_split (hE : finrank ℝ E = 4) {p : ℕ → S}
    (hp : ∃ C, ∀ n, ‖p n‖ ≤ C) (P : κ → F →L[ℝ] F)
    (hPa : ∀ c i, ∀ x ∈ X.domain c, ∀ v, P c (a c i x v) = a c i x (P c v))
    (hPp : ∀ c K, IsCompact K → K ⊆ X.domain c →
      ∃ M, ∀ n, ∀ x ∈ K, ‖P c (X.read c (p n) x)‖ ≤ M)
    {R : κ → ℕ → E → F} (hR : ∀ c k, IsBddSobolev μ bas (X.domain c) k (R c))
    {c₁ : κ → E → F →L[ℝ] F} (h₁ : ∀ c, ContDiffOn ℝ ∞ (c₁ c) (X.domain c))
    {c₂ : κ → E → F →L[ℝ] F →L[ℝ] F} (h₂ : ∀ c, ContDiffOn ℝ ∞ (c₂ c) (X.domain c))
    (hleft : ∀ c, ∀ x ∈ X.domain c, ∀ v w, c₂ c x v w = c₂ c x (P c v) w)
    (hrest : ∀ c, ∀ x ∈ X.domain c, ∀ v, c₂ c x v v - P c (c₂ c x v v) =
      c₂ c x (P c v) (P c v) - P c (c₂ c x (P c v) (P c v)))
    (heq : ∀ c n, ∀ x ∈ X.domain c, X.read c (T (p n)) x =
      R c n x + c₁ c x (X.read c (p n) x) + c₂ c x (X.read c (p n) x) (X.read c (p n) x)) :
    ∃ (φ : ℕ → ℕ) (q : S), StrictMono φ ∧ ∀ m, Tendsto
      (fun n => h.solvableOperator.embed m (p (φ n))) atTop
      (𝓝 (h.solvableOperator.embed m q)) := by
  have hp0 : ∃ C, ∀ n, ‖(h.solvableOperator.shiftEquiv ^ 0) (p n)‖ ≤ C := by simpa using hp
  have hall : ∀ m, ∃ C, ∀ n, ‖(h.solvableOperator.shiftEquiv ^ m) (p n)‖ ≤ C := fun m =>
    h.exists_norm_pow_le_of_read fun c => by
      obtain ⟨g, hg⟩ := h.exists_isDiracSystemOn c
      refine hg.isBddSobolev_of_split hE (h.isBddSobolev_read hp0 c) (hR c) (hPa c) (hPp c)
        (c₁ := fun x => c₁ c x - b c x) ((h₁ c).sub (h.contDiffOn_zeroOrder c)) (h₂ c) (hleft c)
        (hrest c) (fun n x hx => ?_) m
      have := heq c n x hx
      rw [h.read_apply c (p n) x hx, ← eq_sub_iff_add_eq] at this
      simp only [applySystem, sub_apply]
      rw [this]
      abel
  obtain ⟨φ, hφ, hc⟩ := h.solvableOperator.exists_subseq_cauchySeq_embed hall
  obtain ⟨q, hq⟩ := h.exists_tendsto_embed_of_cauchySeq hc
  exact ⟨φ, q, hφ, hq⟩

end DiracSystem.Readings.IsDirac
