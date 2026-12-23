/-
Wave front sets and products of temperate distributions.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Euclidean

/-!
# Wave front sets and products of temperate distributions

The wave front set of a temperate distribution `u` consists of the points and directions in which
no Fourier transform of a product `φ u` with a cut-off `φ` decays rapidly.  Two distributions are
multiplied locally: the Fourier transform of `φ² u v` is the convolution of those of `φ u` and
`φ v`.

## Main definitions

* `TemperateDistribution.localFourier`: the Fourier transform of `φ u`.
* `TemperateDistribution.waveFrontSet`: the wave front set.
* `TemperateDistribution.IsProduct`: the product of two distributions.
-/

noncomputable section

open Complex MeasureTheory
open scoped Real SchwartzMap Topology

namespace TemperateDistribution

variable {ι : Type*} [Fintype ι]

/-- The wave `exp (-2πi ∑ xᵢ ξᵢ)`. -/
def wave (ξ x : ι → ℝ) : ℂ :=
  cexp (-(2 * π * ∑ i, x i * ξ i : ℝ) * I)

theorem hasTemperateGrowth_wave (ξ : ι → ℝ) : (wave ξ).HasTemperateGrowth := by
  have h : ∀ i, (fun x : ι → ℝ => x i).HasTemperateGrowth := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasTemperateGrowth
  have h1 : (fun x : ι → ℝ => -(2 * π * ∑ i, x i * ξ i)).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.sum fun i _ =>
      (h i).mul (Function.HasTemperateGrowth.const _))).neg
  have h2 := ComplementaryLemmas.Weil.hasTemperateGrowth_cexp.comp h1
  rwa [show (fun t : ℝ => cexp (t * I)) ∘ (fun x : ι → ℝ => -(2 * π * ∑ i, x i * ξ i)) = wave ξ
    from funext fun x => by simp [wave]] at h2

theorem wave_zero (x : ι → ℝ) : wave 0 x = 1 := by
  simp [wave]

theorem wave_add_left (ξ η x : ι → ℝ) : wave (ξ + η) x = wave ξ x * wave η x := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem wave_add_right (ξ x y : ι → ℝ) : wave ξ (x + y) = wave ξ x * wave ξ y := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

/-- The Fourier transform of the distribution `φ u`. -/
def localFourier (u : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ) (φ : 𝓢(ι → ℝ, ℂ)) (ξ : ι → ℝ) : ℂ :=
  u (SchwartzMap.smulLeftCLM ℂ (wave ξ) φ)

/-- The function `f` decays like every power in an open cone around `ξ`. -/
def DecaysNear (f : (ι → ℝ) → ℂ) (ξ : ι → ℝ) : Prop :=
  ∃ V : Set (ι → ℝ), IsOpen V ∧ ξ ∈ V ∧ (∀ r : ℝ, 0 < r → ∀ η ∈ V, r • η ∈ V) ∧
    ∀ N : ℕ, ∃ C : ℝ, ∀ η ∈ V, (1 + ‖η‖) ^ N * ‖f η‖ ≤ C

/-- A function that decays like every power of an affine function of `η` decays near the directions
in which the affine function grows. -/
theorem decaysNear_of_forall_le {f : (ι → ℝ) → ℂ} (L : (ι → ℝ) →L[ℝ] ℝ) (d : ℝ) {ξ : ι → ℝ}
    (hξ : L ξ ≠ 0) (hf : ∀ N : ℕ, ∃ C : ℝ, ∀ η, |L η + d| ^ N * ‖f η‖ ≤ C) : DecaysNear f ξ := by
  have hξ0 : ξ ≠ 0 := fun h => hξ (by rw [h, map_zero])
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  set c : ℝ := |L ξ| / (2 * ‖ξ‖) with hc
  have hL : 0 < |L ξ| := abs_pos.2 hξ
  have hc0 : 0 < c := by positivity
  refine ⟨{η | c * ‖η‖ < |L η|}, isOpen_lt (by fun_prop) (by fun_prop), ?_, fun r hr η hη => ?_,
    fun N => ?_⟩
  · change c * ‖ξ‖ < |L ξ|
    have h : c * ‖ξ‖ = |L ξ| / 2 := by
      rw [hc]
      field_simp
    rw [h]
    exact half_lt_self hL
  · change c * ‖r • η‖ < |L (r • η)|
    rw [map_smul, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_lt_mul_of_pos_left hη (abs_pos.2 hr.ne')
  · obtain ⟨C₀, hC₀⟩ := hf 0
    obtain ⟨C, hC⟩ := hf N
    set K : ℝ := 1 + (1 + |d|) / c
    refine ⟨K ^ N * (2 ^ (N - 1) * (C₀ + C)), fun η hη => ?_⟩
    set t := |L η + d|
    have ht : 0 ≤ t := abs_nonneg _
    have h1 : 1 + ‖η‖ ≤ K * (1 + t) := by
      have h2 : |L η| ≤ t + |d| := by simpa using abs_sub (L η + d) d
      have h3 : ‖η‖ ≤ (t + |d|) / c := (le_div_iff₀' hc0).2 (hη.le.trans h2)
      have h4 : (t + |d|) / c ≤ (1 + |d|) * (1 + t) / c := by
        gcongr
        nlinarith [mul_nonneg (abs_nonneg d) ht]
      calc 1 + ‖η‖ ≤ 1 + t + (1 + |d|) * (1 + t) / c := by linarith
        _ = _ := by
          simp only [K]
          ring
    calc (1 + ‖η‖) ^ N * ‖f η‖ ≤ (K * (1 + t)) ^ N * ‖f η‖ := by gcongr
      _ = K ^ N * ((1 + t) ^ N * ‖f η‖) := by rw [mul_pow, mul_assoc]
      _ ≤ K ^ N * (2 ^ (N - 1) * (1 ^ N + t ^ N) * ‖f η‖) := by
        gcongr
        exact add_pow_le zero_le_one ht N
      _ = K ^ N * (2 ^ (N - 1) * (t ^ 0 * ‖f η‖ + t ^ N * ‖f η‖)) := by
        rw [one_pow, pow_zero]
        ring
      _ ≤ _ := by
        gcongr
        exacts [hC₀ η, hC η]

/-- Only functions that are not zero fail to decay. -/
theorem exists_ne_zero_of_not_decaysNear {f : (ι → ℝ) → ℂ} {ξ : ι → ℝ} (h : ¬ DecaysNear f ξ) :
    ∃ η, f η ≠ 0 := by
  by_contra! hf
  exact h ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ => trivial, fun N => ⟨0, fun η _ => by
    simp [hf]⟩⟩

/-- Every point has a cut-off. -/
theorem exists_hasCompactSupport_ne_zero (x : ι → ℝ) :
    ∃ φ : 𝓢(ι → ℝ, ℂ), HasCompactSupport φ ∧ φ x ≠ 0 := by
  obtain ⟨f, -, hf, hf', -, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := x)
    Filter.univ_mem
  have h1 : HasCompactSupport fun y => (f y : ℂ) := hf.comp_left (g := Complex.ofReal) rfl
  refine ⟨h1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf'), h1, ?_⟩
  change ((f x : ℝ) : ℂ) ≠ 0
  rw [hfx]
  simp

/-- The **wave front set** of a temperate distribution: the points `x` with the directions `ξ ≠ 0`
near which no Fourier transform of `φ u` decays rapidly, for cut-offs `φ` with `φ x ≠ 0`. -/
def waveFrontSet (u : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.2 ≠ 0 ∧ ∀ φ : 𝓢(ι → ℝ, ℂ), HasCompactSupport φ → φ p.1 ≠ 0 →
    ¬ DecaysNear (localFourier u φ) p.2}

/-- The functional `w` is the **product** of the distributions `u` and `v`: near every point the
Fourier transform of `φ² w` is the convolution of those of `φ u` and `φ v`, given by absolutely
convergent integrals, for all cut-offs `φ`. -/
def IsProduct (u v : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ) (w : ((ι → ℝ) → ℂ) → ℂ) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∀ φ : 𝓢(ι → ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ U → ∀ ξ,
    Integrable (fun η => localFourier u φ η * localFourier v φ (ξ - η)) ∧
      ∫ η, localFourier u φ η * localFourier v φ (ξ - η) = w fun x => φ x ^ 2 * wave ξ x

end TemperateDistribution

end
