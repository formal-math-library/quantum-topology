/-
The piecewise-linear form of Brieskorn's polynomials.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PLPower
import Canon.Lemmas.StatementNotions.PLTopology.Homogeneous

/-!
# Piecewise-linear Brieskorn maps

A sum of multiples of piecewise-linear powers of the coordinates is a homogeneous piecewise-linear
map.  If the multiples are in general position, it is near each of its zeros except the origin a
linear coordinate along some plane.

## Main definitions

* `PLTopology.plBrieskorn c a`: the map.

## Main results

* `PLTopology.exists_section_plBrieskorn`: the planes, for the exponents `2`, `3` and `5`.
-/

open Set Filter Topology Complex

namespace PLTopology

variable {ι : Type*} [Fintype ι] (c : ι → ℂ) (a : ι → ℕ)

/-- The sum of the piecewise-linear powers of the coordinates with the exponents `a` and the
coefficients `c`, the piecewise-linear form of the polynomial `∑ cᵢ zᵢ ^ aᵢ`. -/
noncomputable def plBrieskorn (z : ι → ℂ) : ℂ := ∑ i, c i * plPow (a i) (z i)

theorem isPLOn_plBrieskorn (s : Set (ι → ℂ)) : IsPLOn (plBrieskorn c a) s := by
  have h : ∀ i, IsPLOn (fun z : ι → ℂ => c i * plPow (a i) (z i)) s := fun i =>
    (isPLOn_of_isLinearMap (LinearMap.mulLeft ℝ (c i)).isLinear univ).comp
      ((isPLOn_plPow (a i) univ).comp (isPLOn_of_isLinearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).isLinear s) fun _ _ => mem_univ _)
      fun _ _ => mem_univ _
  have h' : ∀ t : Finset ι, IsPLOn (fun z : ι → ℂ => ∑ i ∈ t, c i * plPow (a i) (z i)) s := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using isPLOn_const 0 s
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact h' Finset.univ

theorem plBrieskorn_smul {r : ℝ} (hr : 0 < r) (z : ι → ℂ) :
    plBrieskorn c a (r • z) = r • plBrieskorn c a z := by
  simp only [plBrieskorn, Pi.smul_apply, plPow_smul _ hr, Finset.smul_sum, mul_smul_comm]

/-- Moving the coordinates along linear maps that move the summands linearly. -/
theorem eventually_plBrieskorn_add {z : ι → ℂ} (v T : ι → ℂ →ₗ[ℝ] ℂ)
    (h : ∀ i, ∀ᶠ p : ℂ × ℂ in 𝓝 (z i, 0),
      c i * plPow (a i) (p.1 + v i p.2) = c i * plPow (a i) p.1 + T i p.2)
    (hT : ∀ t, ∑ i, T i t = t) :
    ∀ᶠ p : (ι → ℂ) × ℂ in 𝓝 (z, 0),
      plBrieskorn c a (p.1 + LinearMap.pi v p.2) = plBrieskorn c a p.1 + p.2 := by
  have h' : ∀ i, ∀ᶠ p : (ι → ℂ) × ℂ in 𝓝 (z, 0),
      c i * plPow (a i) (p.1 i + v i p.2) = c i * plPow (a i) (p.1 i) + T i p.2 := fun i => by
    have h1 : Tendsto (fun p : (ι → ℂ) × ℂ => (p.1 i, p.2)) (𝓝 (z, 0)) (𝓝 (z i, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact h1.eventually (h i)
  filter_upwards [eventually_all.2 h'] with p hp
  rw [plBrieskorn, plBrieskorn, ← hT p.2, ← Finset.sum_add_distrib, hT]
  exact Finset.sum_congr rfl fun i _ => hp i

/-- The coordinate `zᵢ` alone moves the value where the power of `zᵢ` is not on an axis. -/
theorem exists_section_of_re_ne_zero {z : ι → ℂ} {i : ι} (hc : c i ≠ 0) (ha : a i ≠ 0)
    (hre : (plPow (a i) (z i)).re ≠ 0) (him : (plPow (a i) (z i)).im ≠ 0) :
    ∃ v : ℂ →ₗ[ℝ] ι → ℂ, ∀ᶠ p : (ι → ℂ) × ℂ in 𝓝 (z, 0),
      plBrieskorn c a (p.1 + v p.2) = plBrieskorn c a p.1 + p.2 := by
  classical
  obtain ⟨L, hL⟩ := exists_linearEquiv_plPow ha hre him
  refine ⟨_, eventually_plBrieskorn_add c a
    (Pi.single i (L.symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (c i)⁻¹)) (Pi.single i .id)
    (fun j => ?_) fun t => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · have h1 : Tendsto (fun p : ℂ × ℂ => p.1 + L.symm ((c j)⁻¹ * p.2)) (𝓝 (z j, 0)) (𝓝 (z j)) :=
        Continuous.tendsto' (continuous_fst.add
          (L.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop))) _ _ (by simp)
      filter_upwards [continuousAt_fst.eventually hL, h1.eventually hL] with p hp hp'
      rw [Pi.single_eq_same, Pi.single_eq_same]
      change c j * plPow (a j) (p.1 + L.symm ((c j)⁻¹ * p.2)) = c j * plPow (a j) p.1 + p.2
      rw [hp, hp', map_add, L.apply_symm_apply, mul_add, mul_inv_cancel_left₀ hc]
    · refine .of_forall fun p => ?_
      simp [Pi.single_eq_of_ne hj]
  · rw [Finset.sum_eq_single i, Pi.single_eq_same, LinearMap.id_apply]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, LinearMap.zero_apply]
    · simp

/-- Two coordinates move the value along their rays, if the summands are linearly independent. -/
theorem exists_section_of_det_ne_zero {z : ι → ℂ} {i j : ι} (hij : i ≠ j)
    (h : (c i * plPow (a i) (z i)).re * (c j * plPow (a j) (z j)).im -
      (c i * plPow (a i) (z i)).im * (c j * plPow (a j) (z j)).re ≠ 0) :
    ∃ v : ℂ →ₗ[ℝ] ι → ℂ, ∀ᶠ p : (ι → ℂ) × ℂ in 𝓝 (z, 0),
      plBrieskorn c a (p.1 + v p.2) = plBrieskorn c a p.1 + p.2 := by
  classical
  generalize hp : c i * plPow (a i) (z i) = p at h
  generalize hq : c j * plPow (a j) (z j) = q at h
  set d : ℝ := p.re * q.im - p.im * q.re
  let α : ℂ →ₗ[ℝ] ℝ := d⁻¹ • (q.im • reLm - q.re • imLm)
  let β : ℂ →ₗ[ℝ] ℝ := d⁻¹ • (p.re • imLm - p.im • reLm)
  have hαβ : ∀ t, α t • p + β t • q = t := fun t => by
    simp only [α, β, LinearMap.smul_apply, LinearMap.sub_apply, reLm_coe, imLm_coe, smul_eq_mul,
      Complex.ext_iff, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
    constructor <;> field_simp <;> simp only [d] <;> ring
  let γ : ι → ℂ →ₗ[ℝ] ℝ := Pi.single i α + Pi.single j β
  have hi : γ i = α := by simp [γ, Pi.single_eq_of_ne hij]
  have hj : γ j = β := by simp [γ, Pi.single_eq_of_ne hij.symm]
  refine ⟨_, eventually_plBrieskorn_add c a (fun k => (γ k).smulRight (z k))
    (fun k => (γ k).smulRight (c k * plPow (a k) (z k))) (fun k => ?_) fun t => ?_⟩
  · have h1 : Tendsto (fun p : ℂ × ℂ => (p.1, γ k p.2)) (𝓝 (z k, 0)) (𝓝 (z k, 0)) :=
      Continuous.tendsto' (continuous_fst.prodMk
        ((γ k).continuous_of_finiteDimensional.comp continuous_snd)) _ _ (by simp)
    filter_upwards [h1.eventually (eventually_apply_add_smul (isPLOn_plPow (a k) univ) univ_mem
      fun t ht y => plPow_smul (a k) ht y)] with p hp
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, hp, mul_add, mul_smul_comm]
  · rw [Finset.sum_eq_add i j hij, LinearMap.smulRight_apply, LinearMap.smulRight_apply, hi, hj, hp,
      hq, hαβ]
    · intro k _ hk
      simp [γ, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
    · simp
    · simp

/-- Multiples `x`, `(2 + i) x'` and `(3 + i) x''` of points of the axes have no non-trivial relation
in which the first two are linearly dependent. -/
private theorem eq_zero_of_add_eq_zero {x y x' y' x'' y'' : ℝ} (h : x = 0 ∨ y = 0)
    (h' : x' = 0 ∨ y' = 0) (h'' : x'' = 0 ∨ y'' = 0)
    (h1 : x + (2 * x' - y') + (3 * x'' - y'') = 0)
    (h2 : y + (x' + 2 * y') + (x'' + 3 * y'') = 0)
    (h3 : x * (x' + 2 * y') - y * (2 * x' - y') = 0) :
    (x = 0 ∧ y = 0) ∧ (x' = 0 ∧ y' = 0) ∧ x'' = 0 ∧ y'' = 0 := by
  have h4 : (x = 0 ∧ y = 0) ∨ (x' = 0 ∧ y' = 0) := by
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp at h3 ⊢ <;> tauto
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl <;>
      refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases h with rfl | rfl <;> rcases h'' with rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> linarith

/-- **The map is a linear coordinate along a plane near each of its zeros except the origin.** -/
theorem exists_section_plBrieskorn {z : Fin 3 → ℂ} (hz : z ≠ 0)
    (h : plBrieskorn ![1, 2 + I, 3 + I] ![2, 3, 5] z = 0) :
    ∃ v : ℂ →ₗ[ℝ] Fin 3 → ℂ, ∀ᶠ p : (Fin 3 → ℂ) × ℂ in 𝓝 (z, 0),
      plBrieskorn ![1, 2 + I, 3 + I] ![2, 3, 5] (p.1 + v p.2) =
        plBrieskorn ![1, 2 + I, 3 + I] ![2, 3, 5] p.1 + p.2 := by
  by_cases h1 : ∃ i, (plPow (![2, 3, 5] i) (z i)).re ≠ 0 ∧ (plPow (![2, 3, 5] i) (z i)).im ≠ 0
  · obtain ⟨i, hre, him⟩ := h1
    refine exists_section_of_re_ne_zero _ _ ?_ ?_ hre him
    · fin_cases i <;> simp [Complex.ext_iff]
    · fin_cases i <;> simp
  refine exists_section_of_det_ne_zero _ _ (i := 0) (j := 1) (by decide) fun h2 => hz ?_
  push Not at h1
  have h0 : ∀ i, plPow (![2, 3, 5] i) (z i) = 0 := by
    have h3 : ∀ i, (plPow (![2, 3, 5] i) (z i)).re = 0 ∨ (plPow (![2, 3, 5] i) (z i)).im = 0 :=
      fun i => or_iff_not_imp_left.2 (h1 i)
    rw [plBrieskorn, Fin.sum_univ_three] at h
    generalize hX : (fun i => plPow (![2, 3, 5] i) (z i)) = X
    have hX : ∀ i, plPow (![2, 3, 5] i) (z i) = X i := congrFun hX
    simp only [hX] at h h2 h3 ⊢
    simp [Complex.ext_iff] at h h2
    have h4 := eq_zero_of_add_eq_zero (h3 0) (h3 1) (h3 2) (by linarith) (by linarith)
      (by linarith)
    intro i
    fin_cases i
    exacts [Complex.ext h4.1.1 h4.1.2, Complex.ext h4.2.1.1 h4.2.1.2, Complex.ext h4.2.2.1 h4.2.2.2]
  refine funext fun i => squareNorm_eq_zero.1 ?_
  rw [← squareNorm_plPow (![2, 3, 5] i), h0 i]
  simp [squareNorm]

end PLTopology
