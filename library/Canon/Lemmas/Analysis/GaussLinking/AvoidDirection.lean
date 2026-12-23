/-
Directions avoided by closed curves: where a monopole potential is defined along a whole curve.
-/
import Canon.Lemmas.Analysis.GaussLinking.Monopole
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Directions avoided by curves

A continuously differentiable curve in `ℝ × ℝ × ℝ` minus the origin, seen from the origin, does
not cover all directions: the cone over it has Hausdorff dimension at most `2`.  Hence there is a
unit vector `n` such that the curve stays off the half-line spanned by `-n`, which is where the
monopole potential of `n` is defined (`GaussLinking.exists_good_direction`).

For two disjoint curves `a`, `b`, the first one closed, this applies to each curve
`u ↦ a u - b v`, and a direction that is good for one `v` stays good nearby
(`GaussLinking.exists_good_direction_nhds`).
-/

open Set Module Filter Topology MeasureTheory intervalIntegral

namespace GaussLinking

/-- Countably many continuously differentiable curves in `ℝ × ℝ × ℝ` miss a direction: there is
a vector `p` of Euclidean length `1` that is not a multiple of any point of the curves. -/
theorem exists_avoiding {ι : Type*} [Countable ι] {c : ι → ℝ → ℝ × ℝ × ℝ}
    (hc : ∀ i, ContDiff ℝ 1 (c i)) :
    ∃ p : ℝ × ℝ × ℝ, dot3 p p = 1 ∧ ∀ i (t u : ℝ), t • c i u ≠ p := by
  -- the cones over the curves have dimension at most two
  have hcone : ∀ i, dimH (range fun q : ℝ × ℝ => q.1 • c i q.2) ≤ 2 := by
    intro i
    have h : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 • c i q.2 :=
      contDiff_fst.smul ((hc i).comp contDiff_snd)
    refine h.dimH_range_le.trans ?_
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  have hdim : dimH (⋃ i, range fun q : ℝ × ℝ => q.1 • c i q.2) < finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le hcone) ?_
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    norm_num
  have hdense := dense_compl_of_dimH_lt_finrank hdim
  obtain ⟨z, hz, hz0⟩ := hdense.exists_mem_open (isOpen_ne (x := (0 : ℝ × ℝ × ℝ)))
    ⟨((1 : ℝ), ((0 : ℝ), (0 : ℝ))), fun h => one_ne_zero (congrArg Prod.fst h)⟩
  have hz0' : z ≠ 0 := hz0
  have hpos := dot3_self_pos hz0'
  have hρ : 0 < Real.sqrt (dot3 z z) := Real.sqrt_pos.mpr hpos
  refine ⟨(Real.sqrt (dot3 z z))⁻¹ • z, ?_, ?_⟩
  · have h1 : dot3 ((Real.sqrt (dot3 z z))⁻¹ • z) ((Real.sqrt (dot3 z z))⁻¹ • z)
        = (Real.sqrt (dot3 z z))⁻¹ ^ 2 * dot3 z z := by
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h1, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro i t u h
    apply hz
    refine mem_iUnion.2 ⟨i, ⟨(Real.sqrt (dot3 z z) * t, u), ?_⟩⟩
    simp only
    rw [mul_smul, h, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

/-- If no multiple of the non-zero vector `x` is `-n`, for a unit vector `n`, then
`|x| + n · x > 0`: the monopole potential of `n` is defined at `x`. -/
theorem sqrt_add_dot3_pos {n x : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) (hx : x ≠ 0)
    (h : ∀ t : ℝ, t • x ≠ -n) : 0 < Real.sqrt (dot3 x x) + dot3 n x := by
  have hpos := dot3_self_pos hx
  have hρ : 0 < Real.sqrt (dot3 x x) := Real.sqrt_pos.mpr hpos
  have hρ2 : Real.sqrt (dot3 x x) ^ 2 = dot3 x x := Real.sq_sqrt hpos.le
  set ρ := Real.sqrt (dot3 x x) with hρdef
  -- the vector `x + ρ n` has squared length `2 ρ (ρ + n · x)`
  have hsq : dot3 (x + ρ • n) (x + ρ • n) = 2 * ρ * (ρ + dot3 n x) := by
    have e : dot3 (x + ρ • n) (x + ρ • n) = dot3 x x + 2 * ρ * dot3 n x + ρ ^ 2 * dot3 n n := by
      simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hn, ← hρ2]; ring
  have hne : x + ρ • n ≠ 0 := by
    intro h0
    apply h ρ⁻¹
    have h1 : x = -(ρ • n) := eq_neg_of_add_eq_zero_left h0
    rw [h1, smul_neg, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have h2 := dot3_self_pos hne
  rw [hsq] at h2
  by_contra hcon
  push Not at hcon
  have : 2 * ρ * (ρ + dot3 n x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
  linarith

/-- Two unit vectors with scalar product `1` are equal. -/
theorem eq_of_dot3_eq_one {p m : ℝ × ℝ × ℝ} (hp : dot3 p p = 1) (hm : dot3 m m = 1)
    (h : dot3 p m = 1) : p = m := by
  have e : dot3 (p - m) (p - m) = dot3 p p - 2 * dot3 p m + dot3 m m := by
    simp only [dot3, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hp, hm, h] at e
  by_contra hne
  have := dot3_self_pos (sub_ne_zero.mpr hne)
  rw [e] at this
  norm_num at this

/-- **A good direction.** A continuously differentiable curve `x` without zeros stays off the
half-line spanned by `-n` for some unit vector `n`; moreover `n` can be taken different from the
opposites of two given unit vectors `m₁`, `m₂`. -/
theorem exists_good_direction {x : ℝ → ℝ × ℝ × ℝ} (hx : ContDiff ℝ 1 x) (h0 : ∀ s, x s ≠ 0)
    {m₁ m₂ : ℝ × ℝ × ℝ} (h₁ : dot3 m₁ m₁ = 1) (h₂ : dot3 m₂ m₂ = 1) :
    ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧ (∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n (x s)) ∧
      dot3 m₁ n ≠ -1 ∧ dot3 m₂ n ≠ -1 := by
  -- avoid the curve and the two constant curves `m₁`, `m₂`
  let c : Fin 3 → ℝ → ℝ × ℝ × ℝ := ![x, fun _ => m₁, fun _ => m₂]
  have hc : ∀ i, ContDiff ℝ 1 (c i) := by
    intro i
    fin_cases i
    · exact hx
    · exact contDiff_const
    · exact contDiff_const
  obtain ⟨p, hp, hav⟩ := exists_avoiding hc
  have hnn : dot3 (-p) (-p) = 1 := by rw [dot3_neg_neg, hp]
  refine ⟨-p, hnn, fun s => ?_, ?_, ?_⟩
  · refine sqrt_add_dot3_pos hnn (h0 s) fun t => ?_
    rw [neg_neg]
    exact hav 0 t s
  · intro h
    have h' : dot3 p m₁ = 1 := by
      have e : dot3 m₁ (-p) = -dot3 p m₁ := by
        simp only [dot3, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have := eq_of_dot3_eq_one hp h₁ h'
    exact hav 1 1 0 (by simpa [c] using this.symm)
  · intro h
    have h' : dot3 p m₂ = 1 := by
      have e : dot3 m₂ (-p) = -dot3 p m₂ := by
        simp only [dot3, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have := eq_of_dot3_eq_one hp h₂ h'
    exact hav 2 1 0 (by simpa [c] using this.symm)

/-- **Integrality of the difference of two monopole potentials**, for any two good directions.
Let `x` be a closed continuously differentiable curve in `ℝ × ℝ × ℝ` that stays off the
half-lines spanned by `-n` and by `-n'`, for unit vectors `n`, `n'`.  Then the integrals along `x`
of the monopole potentials of `n` and of `n'` differ by an integer multiple of `4π`. -/
theorem exists_int_integral_monopole_sub {x : ℝ → ℝ × ℝ × ℝ} {T : ℝ} {n n' : ℝ × ℝ × ℝ}
    (hx : ContDiff ℝ 1 x) (hT : x T = x 0) (hn : dot3 n n = 1) (hn' : dot3 n' n' = 1)
    (h1 : ∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n (x s))
    (h2 : ∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n' (x s)) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..T, monopole n (x s) (deriv x s))
      - ∫ s in (0:ℝ)..T, monopole n' (x s) (deriv x s) = k * (4 * Real.pi) := by
  have hd : ∀ s, HasDerivAt x (deriv x s) s := fun s =>
    ((hx.differentiable one_ne_zero) s).hasDerivAt
  have hd' : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have h0 : ∀ s, x s ≠ 0 := by
    intro s h
    have := dot3_self_pos_of_pos (h1 s)
    rw [h] at this
    simp [dot3] at this
  obtain ⟨m, hm, hm0, hmn, hmn'⟩ := exists_good_direction hx h0 hn hn'
  obtain ⟨k₁, hk₁⟩ := exists_int_integral_monopole_sub_of_ne hd hd' hT hn hm hmn h1 hm0
  have hmn'' : dot3 m n' ≠ -1 := by rwa [dot3_comm]
  obtain ⟨k₂, hk₂⟩ := exists_int_integral_monopole_sub_of_ne hd hd' hT hm hn' hmn'' hm0 h2
  refine ⟨k₁ + k₂, ?_⟩
  push_cast
  linarith

/-! ### Nearby parameters -/

/-- A direction that is good for all points `c₁ s - c₂ t₀` of a `T`-periodic curve `c₁` stays
good for `c₁ s - c₂ t` when `t` is near `t₀`; here `c₂` is a continuous map from any topological
space, for instance a second curve or the identity of `ℝ × ℝ × ℝ`. -/
theorem eventually_good_direction {Y : Type*} [TopologicalSpace Y] {c₁ : ℝ → ℝ × ℝ × ℝ}
    {c₂ : Y → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : Continuous c₁) (h₂ : Continuous c₂) (hp₁ : Function.Periodic c₁ T) {n : ℝ × ℝ × ℝ}
    {t₀ : Y}
    (h : ∀ s, 0 < Real.sqrt (dot3 (c₁ s - c₂ t₀) (c₁ s - c₂ t₀)) + dot3 n (c₁ s - c₂ t₀)) :
    ∀ᶠ t in 𝓝 t₀, ∀ s,
      0 < Real.sqrt (dot3 (c₁ s - c₂ t) (c₁ s - c₂ t)) + dot3 n (c₁ s - c₂ t) := by
  have hF : Continuous fun q : Y × ℝ => Real.sqrt (dot3 (c₁ q.2 - c₂ q.1) (c₁ q.2 - c₂ q.1))
      + dot3 n (c₁ q.2 - c₂ q.1) := by
    have hr : Continuous fun q : Y × ℝ => c₁ q.2 - c₂ q.1 :=
      (h₁.comp continuous_snd).sub (h₂.comp continuous_fst)
    exact (Real.continuous_sqrt.comp (continuous_dot3 hr hr)).add
      (continuous_dot3 continuous_const hr)
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0:ℝ) T,
      0 < Real.sqrt (dot3 (c₁ s - c₂ t) (c₁ s - c₂ t)) + dot3 n (c₁ s - c₂ t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    exact hF.continuousAt.eventually (lt_mem_nhds (h s))
  filter_upwards [hev] with t ht s
  obtain ⟨s', hs', k, hk⟩ : ∃ s' ∈ Icc (0:ℝ) T, ∃ k : ℤ, s = s' + k * T := by
    refine ⟨Int.fract (s / T) * T, ⟨mul_nonneg (Int.fract_nonneg _) hT.le, ?_⟩, ⌊s / T⌋, ?_⟩
    · have := (Int.fract_lt_one (s / T)).le
      nlinarith
    · have : Int.fract (s / T) = s / T - ⌊s / T⌋ := rfl
      rw [this]
      field_simp
      ring
  have hper : c₁ s = c₁ s' := by
    rw [hk]
    exact (hp₁.int_mul k) s'
  rw [hper]
  exact ht s' hs'

/-- **A direction that is good near a parameter.** Let `a`, `b` be disjoint curves in
`ℝ × ℝ × ℝ`, `a` continuously differentiable and `T`-periodic, `b` continuous.  For every `v₀`
there is a unit vector `n` such that, for all `v` near `v₀`, the whole curve `u ↦ a u - b v`
stays off the half-line spanned by `-n`. -/
theorem exists_good_direction_nhds {a b : ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ 1 a)
    (hb : Continuous b) {T : ℝ} (hT : 0 < T) (hpa : Function.Periodic a T)
    (hne : ∀ u v, a u ≠ b v) (v₀ : ℝ) :
    ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧ ∃ δ > 0, ∀ v, |v - v₀| < δ → ∀ u,
      0 < Real.sqrt (dot3 (a u - b v) (a u - b v)) + dot3 n (a u - b v) := by
  have e₁ : dot3 ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = 1 := by
    simp [dot3]
  have hx : ContDiff ℝ 1 fun u => a u - b v₀ := ha.sub contDiff_const
  obtain ⟨n, hn, hgood, -, -⟩ := exists_good_direction hx
    (fun u => sub_ne_zero.mpr (hne u v₀)) e₁ e₁
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_good_direction hT ha.continuous hb hpa hgood)
  exact ⟨n, hn, δ, hδ, fun v hv u => h (by rwa [Real.dist_eq]) u⟩

end GaussLinking
