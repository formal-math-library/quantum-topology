/-
Sequences of functions which are Cauchy in square mean.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cauchy sequences in square mean

Square integrable functions are Cauchy in square mean when the integrals of the squares of the
norms of their differences tend to zero.  Sums and products with uniformly bounded Cauchy
sequences keep this, the latter as long as each term of the other sequence is bounded.

## Main definitions

* `MeasureTheory.SquareMeanCauchy`: the condition.

## Main results

* `MeasureTheory.SquareMeanCauchy.mono_bound`: domination of the differences.
* `MeasureTheory.SquareMeanCauchy.bilin`: products.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace MeasureTheory

variable {X U V W : Type*} [MeasurableSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure X}

/-- A sequence of square integrable functions which is Cauchy in square mean. -/
structure SquareMeanCauchy (μ : Measure X) (f : ℕ → X → V) : Prop where
  /-- The terms are square integrable. -/
  memLp : ∀ n, MemLp (f n) 2 μ
  /-- The square means of the differences tend to zero. -/
  cauchy : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ x, ‖f n x - f k x‖ ^ 2 ∂μ ≤ ε

namespace SquareMeanCauchy

variable {f : ℕ → X → V}

omit [NormedSpace ℝ V] in
theorem integrable_sub (h : SquareMeanCauchy μ f) (n k : ℕ) :
    Integrable (fun x => ‖f n x - f k x‖ ^ 2) μ :=
  ((h.memLp n).sub (h.memLp k)).norm.integrable_sq

omit [NormedSpace ℝ V] in
/-- A subsequence is Cauchy. -/
theorem comp (h : SquareMeanCauchy μ f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SquareMeanCauchy μ fun n => f (φ n) :=
  ⟨fun _ => h.memLp _, fun ε hε => (h.cauchy ε hε).imp fun _ hN _ hn _ hk =>
    hN _ (hn.trans hφ.le_apply) _ (hk.trans hφ.le_apply)⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- Functions whose differences are dominated by those of a Cauchy sequence are Cauchy. -/
theorem mono_bound (h : SquareMeanCauchy μ f) {g : ℕ → X → W} (hg : ∀ n, MemLp (g n) 2 μ) (C : ℝ)
    (hb : ∀ n k, ∀ᵐ x ∂μ, ‖g n x - g k x‖ ≤ C * ‖f n x - f k x‖) : SquareMeanCauchy μ g := by
  refine ⟨hg, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.cauchy (ε / (C ^ 2 + 1)) (by positivity)
  refine ⟨N, fun n hn k hk => ?_⟩
  refine (integral_mono_ae ((hg n).sub (hg k)).norm.integrable_sq
    ((h.integrable_sub n k).const_mul (C ^ 2)) ?_).trans ?_
  · filter_upwards [hb n k] with x hx
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (mul_pow _ _ _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hN n hn k hk) (sq_nonneg C)).trans ?_
    rw [mul_div, div_le_iff₀ (by positivity)]
    nlinarith

omit [NormedSpace ℝ V] in
/-- Equal almost everywhere sequences are Cauchy together. -/
theorem congr (h : SquareMeanCauchy μ f) {g : ℕ → X → V} (hfg : ∀ n, f n =ᵐ[μ] g n) :
    SquareMeanCauchy μ g :=
  h.mono_bound (fun n => (h.memLp n).ae_eq (hfg n)) 1 fun n k => by
    filter_upwards [hfg n, hfg k] with x h1 h2
    rw [one_mul, h1, h2]

omit [NormedSpace ℝ V] in
/-- A constant sequence is Cauchy. -/
theorem const {f₀ : X → V} (h : MemLp f₀ 2 μ) : SquareMeanCauchy μ fun _ => f₀ :=
  ⟨fun _ => h, fun ε hε => ⟨0, fun n _ k _ => by simpa using hε.le⟩⟩

omit [NormedSpace ℝ V] in
/-- Sums are Cauchy. -/
theorem add (h : SquareMeanCauchy μ f) {g : ℕ → X → V} (hg : SquareMeanCauchy μ g) :
    SquareMeanCauchy μ fun n x => f n x + g n x := by
  refine ⟨fun n => (h.memLp n).add (hg.memLp n), fun ε hε => ?_⟩
  obtain ⟨N₁, h₁⟩ := h.cauchy (ε / 4) (by positivity)
  obtain ⟨N₂, h₂⟩ := hg.cauchy (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn k hk => ?_⟩
  have e₁ := h₁ n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  have e₂ := h₂ n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)
  refine (integral_mono (((h.memLp n).add (hg.memLp n)).sub
      ((h.memLp k).add (hg.memLp k))).norm.integrable_sq
    (((h.integrable_sub n k).const_mul 2).add ((hg.integrable_sub n k).const_mul 2))
    fun x => ?_).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_sub_add_comm]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f n x - f k x) (g n x - g k x)) 2
    nlinarith [sq_nonneg (‖f n x - f k x‖ - ‖g n x - g k x‖)]
  · rw [integral_add' ((h.integrable_sub n k).const_mul 2) ((hg.integrable_sub n k).const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith

/-- Linear images are Cauchy. -/
theorem clm (h : SquareMeanCauchy μ f) (L : V →L[ℝ] W) :
    SquareMeanCauchy μ fun n x => L (f n x) :=
  h.mono_bound (fun n => L.comp_memLp' (h.memLp n)) ‖L‖ fun n k => ae_of_all _ fun x => by
    rw [← map_sub]
    exact L.le_opNorm _

/-- Pairs are Cauchy. -/
theorem prodMk (h : SquareMeanCauchy μ f) {g : ℕ → X → W} (hg : SquareMeanCauchy μ g) :
    SquareMeanCauchy μ fun n x => (f n x, g n x) :=
  ((h.clm (ContinuousLinearMap.inl ℝ V W)).add (hg.clm (ContinuousLinearMap.inr ℝ V W))).congr
    fun n => ae_of_all _ fun x => by simp

/-- Finite families are Cauchy. -/
theorem pi {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℕ → X → V}
    (h : ∀ i, SquareMeanCauchy μ (g i)) : SquareMeanCauchy μ fun n x i => g i n x := by
  have key : ∀ s : Finset ι, SquareMeanCauchy μ fun n x => ∑ i ∈ s, Pi.single i (g i n x) :=
    fun s => s.induction (by simpa using const (μ := μ) (MemLp.zero' (α := X) (ε := ι → V)))
      fun i s hi hs => by
      simp only [Finset.sum_insert hi]
      exact ((h i).clm (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)).add hs
  simpa only [Finset.univ_sum_single] using key Finset.univ

/-- **Products**: a uniformly bounded Cauchy sequence times a Cauchy sequence of bounded functions
is Cauchy. -/
theorem bilin (h : SquareMeanCauchy μ f) {g : ℕ → X → W} (hg : SquareMeanCauchy μ g)
    (B : V →L[ℝ] W →L[ℝ] U) {S : ℝ} (hf : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ S)
    (hgb : ∀ n, ∃ K : ℝ, ∀ᵐ x ∂μ, ‖g n x‖ ≤ K) :
    SquareMeanCauchy μ fun n x => B (f n x) (g n x) := by
  have hm : ∀ n, MemLp (fun x => B (f n x) (g n x)) 2 μ := fun n =>
    MemLp.of_le_mul (c := ‖B‖ * S) (hg.memLp n)
      (B.aestronglyMeasurable_comp₂ (h.memLp n).1 (hg.memLp n).1) (by
        filter_upwards [hf n] with x hx
        exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx B.opNorm_nonneg) (norm_nonneg _)))
  refine ⟨hm, fun ε hε => ?_⟩
  set b := ‖B‖
  obtain ⟨M, hM⟩ := hg.cauchy (ε / (16 * (b ^ 2 * S ^ 2) + 1) / 4) (by positivity)
  obtain ⟨K, hK⟩ := hgb M
  obtain ⟨N, hN⟩ := h.cauchy (ε / (4 * (b ^ 2 * K ^ 2) + 1) / 4) (by positivity)
  refine ⟨max N M, fun n hn k hk => ?_⟩
  have i1 := hg.integrable_sub n k
  have i2 := hg.integrable_sub k M
  have i3 := h.integrable_sub n k
  refine (integral_mono_ae ((hm n).sub (hm k)).norm.integrable_sq
    (((i1.const_mul (2 * (b ^ 2 * S ^ 2))).add (i2.const_mul (16 * (b ^ 2 * S ^ 2)))).add
      (i3.const_mul (4 * (b ^ 2 * K ^ 2)))) ?_).trans ?_
  · filter_upwards [hf n, hf k, hK] with x hn' hk' hK'
    simp only [Pi.add_apply, Pi.sub_apply]
    set p := ‖g n x - g k x‖
    set q := ‖g k x - g M x‖
    set s := ‖f n x - f k x‖
    have hS : 0 ≤ S := (norm_nonneg _).trans hn'
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK'
    have hgk : ‖g k x‖ ≤ q + K := by
      have := norm_sub_norm_le (g k x) (g M x)
      linarith
    have hsS : s ≤ 2 * S := (norm_sub_le _ _).trans (by linarith)
    have key : ‖B (f n x) (g n x) - B (f k x) (g k x)‖ ≤ b * S * p + b * (2 * S * q + s * K) := by
      rw [show B (f n x) (g n x) - B (f k x) (g k x) =
        B (f n x) (g n x - g k x) + B (f n x - f k x) (g k x) by
          simp [map_sub, sub_apply]]
      refine (norm_add_le _ _).trans (add_le_add ((B.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' B.opNorm_nonneg)
          (norm_nonneg _))) ((B.le_opNorm₂ _ _).trans ?_))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ B.opNorm_nonneg
      calc s * ‖g k x‖ ≤ s * q + s * K := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hgk (norm_nonneg _)
        _ ≤ 2 * S * q + s * K :=
            add_le_add (mul_le_mul_of_nonneg_right hsS (norm_nonneg _)) le_rfl
    refine (pow_le_pow_left₀ (norm_nonneg _) key 2).trans ?_
    nlinarith [sq_nonneg (b * S * p - b * (2 * S * q + s * K)),
      sq_nonneg (b * (2 * S * q) - b * (s * K))]
  · rw [integral_add' ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
      integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    have e1 := hM n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)
    have e2 := hM k ((le_max_right _ _).trans hk) M le_rfl
    have e3 := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
    have h0 : 0 ≤ b ^ 2 * S ^ 2 := by positivity
    have h0' : 0 ≤ b ^ 2 * K ^ 2 := by positivity
    have hd : ∀ a c : ℝ, 0 ≤ a → 0 < c → a * (ε / (a * c + 1) / 4) ≤ ε / (4 * c) :=
      fun a c ha hc => by
      rw [div_div, mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have d1 := hd (b ^ 2 * S ^ 2) 16 h0 (by norm_num)
    have d2 := hd (b ^ 2 * K ^ 2) 4 h0' (by norm_num)
    rw [mul_comm (b ^ 2 * S ^ 2) (16 : ℝ)] at d1
    rw [mul_comm (b ^ 2 * K ^ 2) (4 : ℝ)] at d2
    nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_left e2 h0,
      mul_le_mul_of_nonneg_left e3 h0']

end SquareMeanCauchy

end MeasureTheory

end
