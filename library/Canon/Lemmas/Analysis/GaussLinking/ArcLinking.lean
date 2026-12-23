/-
The linking integral of a closed curve and an arc in `ℝ × ℝ × ℝ`: the Gauss integral of the two
curves, corrected at the two end points of the arc by integrals of monopole potentials.  It is an
integer multiple of `4π` and does not change along families of such pairs.
-/
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Covering

/-!
# The linking integral of a closed curve and an arc

The Gauss integral of a closed curve `β` and an arc `α` is not invariant under deformations: it
changes with the solid angle under which the closed curve is seen from the end points of the arc.
Subtracting the integrals along `β` of two monopole potentials centred at the end points of the
arc gives `GaussLinking.arcLinking`, which is `4π` times the linking number of `β` with the arc
closed up by two half-lines issued from its end points.

* `GaussLinking.exists_int_integral_strip`: integrality of the corrected Gauss integral over a
  strip of the parameter plane.
* `GaussLinking.exists_int_arcLinking`: the linking integral is an integer multiple of `4π`.
* `GaussLinking.arcLinking_eq_of_family`: it is constant along a continuously differentiable
  family of pairs in which the closed curve stays off the arc and off the two half-lines; the
  end points of the arc may move.
* `GaussLinking.arcLinking_congr`, `GaussLinking.arcLinking_comp_arc`,
  `GaussLinking.arcLinking_comp_closed`, `GaussLinking.arcLinking_rescale`: it only depends on
  the part of the arc between the parameters `0` and `1`, and is invariant under
  reparametrisations of the two curves and under monotone rescalings of the first and the third
  coordinate.
* `GaussLinking.arcLinking_eq_zero_of_coplanar`: it vanishes for curves in the plane `y = 0`.

The invariance is deduced from integrality: a continuous function of the parameter with values in
the integer multiples of `4π` is constant.
-/

open MeasureTheory Set

namespace GaussLinking

/-! ### Integrality over a strip -/

/-- **Integrality over a strip.** Let `a` be a closed curve of period `T > 0` and `b` a curve,
both continuously differentiable and disjoint from each other, and let the unit vectors `n₀`,
`n₁` be such that the closed curves `u ↦ a u - b v₀` and `u ↦ a u - b v₁` stay off the half-lines
spanned by `-n₀` and by `-n₁`.  Then the integral of the Gauss integrand over the strip
`[0, T] × [v₀, v₁]`, minus the integral of the monopole potential of `n₁` along the second closed
curve, plus the integral of the potential of `n₀` along the first, is an integer multiple of
`4π`. -/
theorem exists_int_integral_strip {a b : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hT : 0 < T) (hpa : Function.Periodic a T) (hne : ∀ u v, a u ≠ b v)
    {n₀ n₁ : ℝ × ℝ × ℝ} (hn₀ : dot3 n₀ n₀ = 1) (hn₁ : dot3 n₁ n₁ = 1) {v₀ v₁ : ℝ}
    (hg₀ : ∀ u, 0 < Real.sqrt (dot3 (a u - b v₀) (a u - b v₀)) + dot3 n₀ (a u - b v₀))
    (hg₁ : ∀ u, 0 < Real.sqrt (dot3 (a u - b v₁) (a u - b v₁)) + dot3 n₁ (a u - b v₁)) :
    ∃ k : ℤ, (∫ u in (0:ℝ)..T, ∫ v in v₀..v₁, gaussIntegrand (deriv a u) (deriv b v) (a u - b v))
      - (∫ u in (0:ℝ)..T, monopole n₁ (a u - b v₁) (deriv a u))
      + (∫ u in (0:ℝ)..T, monopole n₀ (a u - b v₀) (deriv a u)) = 4 * Real.pi * k := by
  have hKc := continuous_gaussIntegrand_of_contDiff ha hb hne
  have hT₁ : a T = a 0 := by simpa using hpa 0
  choose N hN δ hδ hgood using exists_good_direction_nhds ha hb.continuous hT hpa hne
  set Φ : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..T, ∫ t in v₀..v,
    gaussIntegrand (deriv a u) (deriv b t) (a u - b t) with hΦ
  set c : ℝ × ℝ × ℝ → ℝ → ℝ := fun n v =>
    ∫ u in (0:ℝ)..T, monopole n (a u - b v) (deriv a u) with hc
  -- two potentials defined along the same closed curve differ by a multiple of `4π`
  have hpair : ∀ v n n', dot3 n n = 1 → dot3 n' n' = 1 →
      (∀ u, 0 < Real.sqrt (dot3 (a u - b v) (a u - b v)) + dot3 n (a u - b v)) →
      (∀ u, 0 < Real.sqrt (dot3 (a u - b v) (a u - b v)) + dot3 n' (a u - b v)) →
      ∃ k : ℤ, c n v - c n' v = k * (4 * Real.pi) := by
    intro v n n' hn hn' hg hg'
    have h := exists_int_integral_monopole_sub (x := fun u => a u - b v) (T := T)
      (ha.sub contDiff_const) (by simp only [hT₁]) hn hn' hg hg'
    simpa only [deriv_sub_const] using h
  -- the strip lemma near `w₀`
  have hstrip : ∀ w₀ w, |w - w₀| < δ w₀ → Φ w - Φ w₀ = c (N w₀) w - c (N w₀) w₀ := by
    intro w₀ w hw
    have hint : ∀ x, Continuous fun u => ∫ t in v₀..x,
        gaussIntegrand (deriv a u) (deriv b t) (a u - b t) := fun x =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc v₀ x
    have hKu : ∀ u, Continuous fun t =>
        gaussIntegrand (deriv a u) (deriv b t) (a u - b t) := fun u =>
      hKc.comp (continuous_const.prodMk continuous_id)
    have e1 : Φ w - Φ w₀ = ∫ u in (0:ℝ)..T, ∫ t in w₀..w,
        gaussIntegrand (deriv a u) (deriv b t) (a u - b t) := by
      simp only [hΦ]
      rw [← intervalIntegral.integral_sub ((hint w).intervalIntegrable 0 T)
        ((hint w₀).intervalIntegrable 0 T)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact intervalIntegral.integral_interval_sub_left ((hKu u).intervalIntegrable v₀ w)
        ((hKu u).intervalIntegrable v₀ w₀)
    rw [e1]
    refine integral_gaussIntegrand_strip ha hb hpa hne (hN w₀) fun t ht u => ?_
    refine hgood w₀ t (lt_of_le_of_lt ?_ hw) u
    rcases le_total w₀ w with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
      linarith [ht.2]
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
      linarith [ht.1]
  -- the class of `Φ v - c (N v) v` modulo `4π` is locally constant, hence constant
  set F : ℝ → AddCircle (4 * Real.pi) := fun v => ((Φ v - c (N v) v : ℝ) : AddCircle _) with hF
  have hloc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w₀
    have hball : ∀ᶠ v in nhds w₀, |v - w₀| < δ w₀ := by
      filter_upwards [Metric.ball_mem_nhds w₀ (hδ w₀)] with v hv
      simpa [Real.dist_eq] using hv
    filter_upwards [hball] with v hv
    obtain ⟨k, hk⟩ := hpair v (N w₀) (N v) (hN w₀) (hN v) (hgood w₀ v hv)
      (hgood v v (by simpa using hδ v))
    have hs := hstrip w₀ v hv
    rw [← sub_eq_zero, hF]
    simp only
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  have hconst : F v₁ = F v₀ := hloc.apply_eq_of_preconnectedSpace v₁ v₀
  rw [← sub_eq_zero, hF] at hconst
  simp only at hconst
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hconst
  obtain ⟨k, hk⟩ := hconst
  rw [zsmul_eq_mul] at hk
  have hΦ0 : Φ v₀ = 0 := by simp [hΦ]
  obtain ⟨k₁, hk₁⟩ := hpair v₁ (N v₁) n₁ (hN v₁) hn₁ (hgood v₁ v₁ (by simpa using hδ v₁)) hg₁
  obtain ⟨k₀, hk₀⟩ := hpair v₀ (N v₀) n₀ (hN v₀) hn₀ (hgood v₀ v₀ (by simpa using hδ v₀)) hg₀
  refine ⟨k + k₁ - k₀, ?_⟩
  have hG : (∫ u in (0:ℝ)..T, ∫ v in v₀..v₁, gaussIntegrand (deriv a u) (deriv b v) (a u - b v))
      = Φ v₁ := rfl
  have hc₁ : (∫ u in (0:ℝ)..T, monopole n₁ (a u - b v₁) (deriv a u)) = c n₁ v₁ := rfl
  have hc₀ : (∫ u in (0:ℝ)..T, monopole n₀ (a u - b v₀) (deriv a u)) = c n₀ v₀ := rfl
  rw [hG, hc₁, hc₀]
  rw [hΦ0] at hk
  push_cast
  linarith

/-! ### The linking integral of a closed curve and an arc -/

/-- The linking integral of a closed curve `β` of period `T` and an arc `α`, run over `[0, 1]`:
the Gauss integral of the two curves, corrected by the integrals along `β` of two monopole
potentials centred at the end points of the arc, the potential of the unit vector `n₀` at `α 0`
and that of `n₁` at `α 1`.  It is `4π` times the linking number of `β` with the arc closed up by
the half-lines issued from `α 0` in the direction `-n₀` and from `α 1` in the direction `-n₁`. -/
noncomputable def arcLinking (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ) (β α : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv α v) (β u - α v))
    - (∫ u in (0:ℝ)..T, monopole n₁ (β u - α 1) (deriv β u))
    + ∫ u in (0:ℝ)..T, monopole n₀ (β u - α 0) (deriv β u)

/-- Change of parameter in the arc variable of the Gauss integral: for a map `φ` of `[0, 1]` into
itself fixing `0` and `1`, the arcs `α ∘ φ` and `α` give the same integral against a fixed vector
`a'` at a point `p` off the arc. -/
theorem integral_gaussIntegrand_comp_arc {α : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} (hα : ContDiff ℝ 1 α)
    (hφ : ContDiff ℝ 1 φ) (hφ01 : ∀ v ∈ Icc (0:ℝ) 1, φ v ∈ Icc (0:ℝ) 1) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (a' p : ℝ × ℝ × ℝ) (hp : ∀ v ∈ Icc (0:ℝ) 1, p ≠ α v) :
    ∫ v in (0:ℝ)..1, gaussIntegrand a' (deriv (fun v => α (φ v)) v) (p - α (φ v)) =
      ∫ v in (0:ℝ)..1, gaussIntegrand a' (deriv α v) (p - α v) := by
  have hd : ∀ v, deriv (fun v => α (φ v)) v = deriv φ v • deriv α (φ v) := fun v =>
    ((hα.differentiable one_ne_zero (φ v)).hasDerivAt.scomp v
      (hφ.differentiable one_ne_zero v).hasDerivAt).deriv
  set g : ℝ → ℝ := fun w => gaussIntegrand a' (deriv α w) (p - α w) with hg
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) := by
    have hc : Continuous fun w : ℝ => (a', deriv α w, p - α w) := by
      have := hα.continuous_deriv le_rfl
      have := hα.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp hc.continuousOn fun w hw => sub_ne_zero.2 (hp w hw)
  have e : ∀ v, gaussIntegrand a' (deriv (fun v => α (φ v)) v) (p - α (φ v)) =
      (g ∘ φ) v * deriv φ v := by
    intro v
    rw [hd, gaussIntegrand_smul_right, mul_comm]
    rfl
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := deriv φ) (g := g)
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn, h0, h1]
  refine hgc.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [uIcc_of_le zero_le_one] at hv
  exact hφ01 v hv

/-- **Integrality of the linking integral of a closed curve and an arc.** Let `β` be a closed
curve of period `T > 0` and `α` an arc, both continuously differentiable, such that `β` does not
meet the part of the arc between the parameters `0` and `1` and stays off the half-lines issued
from `α 0` in the direction `-n₀` and from `α 1` in the direction `-n₁`.  Then the linking
integral is an integer multiple of `4π`. -/
theorem exists_int_arcLinking {α β : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hβ : ContDiff ℝ 1 β)
    (hα : ContDiff ℝ 1 α) (hT : 0 < T) (hp : Function.Periodic β T)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) {n₀ n₁ : ℝ × ℝ × ℝ} (hn₀ : dot3 n₀ n₀ = 1)
    (hn₁ : dot3 n₁ n₁ = 1)
    (hg₀ : ∀ u, 0 < Real.sqrt (dot3 (β u - α 0) (β u - α 0)) + dot3 n₀ (β u - α 0))
    (hg₁ : ∀ u, 0 < Real.sqrt (dot3 (β u - α 1) (β u - α 1)) + dot3 n₁ (β u - α 1)) :
    ∃ k : ℤ, arcLinking n₀ n₁ T β α = 4 * Real.pi * k := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ01 : ∀ v, Real.smoothTransition v ∈ Icc (0:ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hb : ContDiff ℝ 1 fun v => α (Real.smoothTransition v) := hα.comp hσ
  obtain ⟨k, hk⟩ := exists_int_integral_strip (b := fun v => α (Real.smoothTransition v))
    (v₀ := 0) (v₁ := 1) hβ hb hT hp (fun u v => hne u _ (hσ01 v)) hn₀ hn₁
    (by simpa only [Real.smoothTransition.zero] using hg₀)
    (by simpa only [Real.smoothTransition.one] using hg₁)
  refine ⟨k, ?_⟩
  rw [← hk, arcLinking]
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact (integral_gaussIntegrand_comp_arc hα hσ (fun v _ => hσ01 v) Real.smoothTransition.zero
    Real.smoothTransition.one (deriv β u) (β u) (hne u)).symm

/-- A continuous real function all of whose values are integer multiples of a positive number is
constant. -/
theorem eq_of_continuous_of_forall_exists_int {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : 0 < c) (h : ∀ u, ∃ k : ℤ, f u = c * k) (u u' : ℝ) : f u = f u' := by
  choose k hk using h
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have e : (fun u => ((k u : ℤ) : ℝ)) = fun u => f u / c := by
      funext u
      rw [hk u, mul_div_cancel_left₀ _ hc.ne']
    show Continuous fun u => ((k u : ℤ) : ℝ)
    rw [e]
    exact hf.div_const c
  have := ((IsLocallyConstant.iff_continuous k).2 hkc).apply_eq_of_preconnectedSpace u u'
  rw [hk u, hk u', this]

/-! ### Invariance along a family -/

/-- The derivative in the second variable of a continuously differentiable map of two real
variables, as a jointly continuous function. -/
theorem exists_continuous_deriv_snd {g : ℝ → ℝ → ℝ × ℝ × ℝ}
    (h : ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2)) :
    ∃ D : ℝ × ℝ → ℝ × ℝ × ℝ, Continuous D ∧ ∀ u s, deriv (g u) s = D (u, s) := by
  refine ⟨fun p => fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) p (0, 1),
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const, fun u s => ?_⟩
  have hl : HasDerivAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) (0, 1) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  have := ((h.differentiable one_ne_zero (u, s)).hasFDerivAt.comp_hasDerivAt s hl)
  exact this.deriv

/-- **Invariance of the linking integral of a closed curve and an arc.** Along a continuously
differentiable family of pairs of a closed curve `g₁ u` of period `T` and an arc `g₂ u`, the
closed curve being disjoint from the part of the arc between the parameters `0` and `1` and
staying off the two half-lines that close up the arc, the linking integral does not depend on
`u`.  The end points of the arc may move. -/
theorem arcLinking_eq_of_family {g₁ g₂ : ℝ → ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ => g₂ p.1 p.2))
    (hp : ∀ u s, g₁ u (s + T) = g₁ u s)
    (hne : ∀ u s, ∀ v ∈ Icc (0:ℝ) 1, g₁ u s ≠ g₂ u v)
    {n₀ n₁ : ℝ × ℝ × ℝ} (hn₀ : dot3 n₀ n₀ = 1) (hn₁ : dot3 n₁ n₁ = 1)
    (hg₀ : ∀ u s, 0 < Real.sqrt (dot3 (g₁ u s - g₂ u 0) (g₁ u s - g₂ u 0))
      + dot3 n₀ (g₁ u s - g₂ u 0))
    (hg₁ : ∀ u s, 0 < Real.sqrt (dot3 (g₁ u s - g₂ u 1) (g₁ u s - g₂ u 1))
      + dot3 n₁ (g₁ u s - g₂ u 1)) (u u' : ℝ) :
    arcLinking n₀ n₁ T (g₁ u) (g₂ u) = arcLinking n₀ n₁ T (g₁ u') (g₂ u') := by
  have hs₁ : ∀ u, ContDiff ℝ 1 (g₁ u) := fun u =>
    h₁.comp (contDiff_const.prodMk contDiff_id)
  have hs₂ : ∀ u, ContDiff ℝ 1 (g₂ u) := fun u =>
    h₂.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨D₁, hD₁c, hD₁⟩ := exists_continuous_deriv_snd h₁
  obtain ⟨D₂, hD₂c, hD₂⟩ := exists_continuous_deriv_snd h₂
  have hc₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2 := h₁.continuous
  have hc₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2 := h₂.continuous
  -- the three parts of the linking integral are continuous in the parameter
  have hclamp : Continuous fun v : ℝ => max 0 (min v 1) := by fun_prop
  have hclamp01 : ∀ v : ℝ, max 0 (min v 1) ∈ Icc (0:ℝ) 1 := fun v =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hK : Continuous fun q : (ℝ × ℝ) × ℝ =>
      gaussIntegrand (D₁ q.1) (D₂ (q.1.1, max 0 (min q.2 1)))
        (g₁ q.1.1 q.1.2 - g₂ q.1.1 (max 0 (min q.2 1))) := by
    have e1 : Continuous fun q : (ℝ × ℝ) × ℝ => D₁ q.1 := hD₁c.comp continuous_fst
    have e2 : Continuous fun q : (ℝ × ℝ) × ℝ => D₂ (q.1.1, max 0 (min q.2 1)) :=
      hD₂c.comp ((continuous_fst.comp continuous_fst).prodMk (hclamp.comp continuous_snd))
    have e3 : Continuous fun q : (ℝ × ℝ) × ℝ => g₁ q.1.1 q.1.2 := hc₁.comp continuous_fst
    have e4 : Continuous fun q : (ℝ × ℝ) × ℝ => g₂ q.1.1 (max 0 (min q.2 1)) :=
      hc₂.comp ((continuous_fst.comp continuous_fst).prodMk (hclamp.comp continuous_snd))
    have hc : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (D₁ q.1, D₂ (q.1.1, max 0 (min q.2 1)),
          g₁ q.1.1 q.1.2 - g₂ q.1.1 (max 0 (min q.2 1))) :=
      e1.prodMk (e2.prodMk (e3.sub e4))
    exact continuousOn_gaussIntegrand.comp_continuous hc fun q =>
      sub_ne_zero.2 (hne _ _ _ (hclamp01 q.2))
  have hA : Continuous fun u => ∫ s in (0:ℝ)..T, ∫ v in (0:ℝ)..1,
      gaussIntegrand (deriv (g₁ u) s) (deriv (g₂ u) v) (g₁ u s - g₂ u v) := by
    have e : ∀ u s, (∫ v in (0:ℝ)..1,
        gaussIntegrand (deriv (g₁ u) s) (deriv (g₂ u) v) (g₁ u s - g₂ u v)) =
        ∫ v in (0:ℝ)..1, gaussIntegrand (D₁ (u, s)) (D₂ (u, max 0 (min v 1)))
          (g₁ u s - g₂ u (max 0 (min v 1))) := by
      intro u s
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le zero_le_one] at hv
      have hv' : max 0 (min v 1) = v := by
        rw [min_eq_left hv.2, max_eq_right hv.1]
      simp only [hv', hD₁, hD₂]
    simp only [e]
    have hI : Continuous fun p : ℝ × ℝ => ∫ v in (0:ℝ)..1,
        gaussIntegrand (D₁ p) (D₂ (p.1, max 0 (min v 1)))
          (g₁ p.1 p.2 - g₂ p.1 (max 0 (min v 1))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) v => gaussIntegrand (D₁ p) (D₂ (p.1, max 0 (min v 1)))
          (g₁ p.1 p.2 - g₂ p.1 (max 0 (min v 1)))) hK 0 1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : ℝ) s => ∫ v in (0:ℝ)..1, gaussIntegrand (D₁ (u, s))
        (D₂ (u, max 0 (min v 1))) (g₁ u s - g₂ u (max 0 (min v 1)))) hI 0 T
  have hB : ∀ (n : ℝ × ℝ × ℝ) (e : ℝ), (∀ u s, 0 < Real.sqrt (dot3 (g₁ u s - g₂ u e)
      (g₁ u s - g₂ u e)) + dot3 n (g₁ u s - g₂ u e)) →
      Continuous fun u => ∫ s in (0:ℝ)..T, monopole n (g₁ u s - g₂ u e) (deriv (g₁ u) s) := by
    intro n e hg
    simp only [hD₁]
    have e5 : Continuous fun p : ℝ × ℝ => g₂ p.1 e :=
      hc₂.comp (continuous_fst.prodMk continuous_const)
    have hm : Continuous fun p : ℝ × ℝ => monopole n (g₁ p.1 p.2 - g₂ p.1 e) (D₁ p) :=
      continuous_monopole (hc₁.sub e5) hD₁c fun p => hg p.1 p.2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : ℝ) s => monopole n (g₁ u s - g₂ u e) (D₁ (u, s))) hm 0 T
  have hJ : Continuous fun u => arcLinking n₀ n₁ T (g₁ u) (g₂ u) :=
    (hA.sub (hB n₁ 1 hg₁)).add (hB n₀ 0 hg₀)
  have hpi : (0:ℝ) < 4 * Real.pi := by positivity
  exact eq_of_continuous_of_forall_exists_int hJ hpi (fun u =>
    exists_int_arcLinking (hs₁ u) (hs₂ u) hT (hp u) (fun s v hv => hne u s v hv) hn₀ hn₁
      (hg₀ u) (hg₁ u)) u u'

/-! ### Changes of the curves that preserve the linking integral -/

/-- The linking integral of a closed curve and an arc only depends on the part of the arc
between the parameters `0` and `1`. -/
theorem arcLinking_congr {α α' : ℝ → ℝ × ℝ × ℝ} (hα : Differentiable ℝ α)
    (hα' : Differentiable ℝ α') (h : EqOn α' α (Icc (0:ℝ) 1)) (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ)
    (β : ℝ → ℝ × ℝ × ℝ) : arcLinking n₀ n₁ T β α' = arcLinking n₀ n₁ T β α := by
  have hd : ∀ v ∈ Icc (0:ℝ) 1, deriv α' v = deriv α v := by
    intro v hv
    have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) v := uniqueDiffOn_Icc zero_lt_one v hv
    rw [← (hα' v).derivWithin hu, ← (hα v).derivWithin hu]
    exact derivWithin_congr h (h hv)
  unfold arcLinking
  rw [h (left_mem_Icc.2 zero_le_one), h (right_mem_Icc.2 zero_le_one)]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  simp only [hd v hv, h hv]

/-- The linking integral of a closed curve and an arc does not change when the arc is
reparametrised by a map of `[0, 1]` into itself that fixes `0` and `1`. -/
theorem arcLinking_comp_arc {α β : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} (hα : ContDiff ℝ 1 α)
    (hφ : ContDiff ℝ 1 φ) (hφ01 : ∀ v ∈ Icc (0:ℝ) 1, φ v ∈ Icc (0:ℝ) 1) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ) :
    arcLinking n₀ n₁ T β (fun v => α (φ v)) = arcLinking n₀ n₁ T β α := by
  unfold arcLinking
  simp only [h0, h1]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact integral_gaussIntegrand_comp_arc hα hφ hφ01 h0 h1 (deriv β u) (β u) (hne u)

/-- A vector `r` with positive scalar product with `n` is off the half-line spanned by `-n`. -/
theorem sqrt_add_dot3_pos_of_dot3_pos {n r : ℝ × ℝ × ℝ} (h : 0 < dot3 n r) :
    0 < Real.sqrt (dot3 r r) + dot3 n r :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) h

/-- The linking integral of a closed curve and an arc does not change when the closed curve is
reparametrised by a map `ψ` of the line with `ψ (s + T) = ψ s + T`. -/
theorem arcLinking_comp_closed {α β : ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hβ : ContDiff ℝ 1 β) (hα : ContDiff ℝ 1 α) (hp : Function.Periodic β T)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) (hψ : ContDiff ℝ 1 ψ)
    (hs : ∀ s, ψ (s + T) = ψ s + T) {n₀ n₁ : ℝ × ℝ × ℝ} (hn₀ : dot3 n₀ n₀ = 1)
    (hn₁ : dot3 n₁ n₁ = 1)
    (hg₀ : ∀ u, 0 < Real.sqrt (dot3 (β u - α 0) (β u - α 0)) + dot3 n₀ (β u - α 0))
    (hg₁ : ∀ u, 0 < Real.sqrt (dot3 (β u - α 1) (β u - α 1)) + dot3 n₁ (β u - α 1)) :
    arcLinking n₀ n₁ T (fun s => β (ψ s)) α = arcLinking n₀ n₁ T β α := by
  have key := arcLinking_eq_of_family (T := T) hT
    (g₁ := fun u s => β (s + u * (ψ s - s))) (g₂ := fun _ v => α v) ?_ ?_ ?_ ?_ hn₀ hn₁ ?_ ?_ 1 0
  · simpa using key
  · exact hβ.comp (contDiff_snd.add (contDiff_fst.mul ((hψ.comp contDiff_snd).sub contDiff_snd)))
  · exact hα.comp contDiff_snd
  · intro u s
    have : s + T + u * (ψ (s + T) - (s + T)) = s + u * (ψ s - s) + T := by rw [hs]; ring
    simp only [this, hp _]
  · intro u s v hv
    exact hne _ v hv
  · intro u s
    exact hg₀ _
  · intro u s
    exact hg₁ _

/-- A non-zero vector `r` with non-negative scalar product with `n` is off the half-line spanned
by `-n`. -/
theorem sqrt_add_dot3_pos_of_nonneg {n r : ℝ × ℝ × ℝ} (hr : r ≠ 0) (h : 0 ≤ dot3 n r) :
    0 < Real.sqrt (dot3 r r) + dot3 n r :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (dot3_self_pos hr)) h

/-- The linking integral of a closed curve and an arc is invariant under a rescaling
`(x, y, z) ↦ (f x, y, g z)` of space by strictly increasing functions, when the arc is closed up
by vertical half-lines and the closed curve lies nowhere above the upper end of the arc, if its
half-line points upwards, nor below the lower end, if its half-line points downwards. -/
theorem arcLinking_rescale {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfm : StrictMono f) (hgm : StrictMono g) {α β : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hβ : ContDiff ℝ 1 β) (hα : ContDiff ℝ 1 α) (hp : Function.Periodic β T)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) {ε₀ ε₁ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hz₀ : ∀ s, 0 ≤ ε₀ * ((β s).2.2 - (α 0).2.2))
    (hz₁ : ∀ s, 0 ≤ ε₁ * ((β s).2.2 - (α 1).2.2)) :
    arcLinking (0, 0, ε₀) (0, 0, ε₁) T (fun s => (f (β s).1, (β s).2.1, g (β s).2.2))
      (fun v => (f (α v).1, (α v).2.1, g (α v).2.2)) =
      arcLinking (0, 0, ε₀) (0, 0, ε₁) T β α := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  -- the family of maps of space joining the identity to the rescaling
  set Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    (p.1 + Real.smoothTransition u * (f p.1 - p.1), p.2.1,
      p.2.2 + Real.smoothTransition u * (g p.2.2 - p.2.2)) with hΦdef
  have hΦ : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) := by
    have hx : ContDiff ℝ 1 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ 1 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hz : ContDiff ℝ 1 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have hu : ContDiff ℝ 1 fun p : ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition p.1 :=
      hσ.comp contDiff_fst
    exact (hx.add (hu.mul ((hf.comp hx).sub hx))).prodMk
      (hy.prodMk (hz.add (hu.mul ((hg.comp hz).sub hz))))
  have hΦinj : ∀ u, Function.Injective (Φ u) := by
    intro u p q hpq
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [hΦdef, Prod.mk.injEq] at hpq
    obtain ⟨hx, hy, hz⟩ := hpq
    have ex := (strictMono_add_mul_sub hfm h0 h1).injective hx
    have ez := (strictMono_add_mul_sub hgm h0 h1).injective hz
    exact Prod.ext ex (Prod.ext hy ez)
  have hn : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → dot3 ((0:ℝ), (0:ℝ), ε) (0, 0, ε) = 1 := by
    rintro ε (rfl | rfl) <;> simp [dot3]
  -- the closed curve stays on the same side of the end points of the arc
  have hside : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ (u : ℝ) (z w : ℝ), 0 ≤ ε * (z - w) →
      0 ≤ ε * ((z + Real.smoothTransition u * (g z - z))
        - (w + Real.smoothTransition u * (g w - w))) := by
    intro ε hε u z w hzw
    have hm := (strictMono_add_mul_sub hgm (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u)).monotone
    rcases hε with rfl | rfl
    · have : w ≤ z := by linarith
      have := hm this
      simp only at this
      linarith
    · have : z ≤ w := by linarith
      have := hm this
      simp only at this
      linarith
  have key := arcLinking_eq_of_family (T := T) hT
    (g₁ := fun u s => Φ u (β s)) (g₂ := fun u v => Φ u (α v))
    (n₀ := (0, 0, ε₀)) (n₁ := (0, 0, ε₁)) ?_ ?_ ?_ ?_ (hn hε₀) (hn hε₁) ?_ ?_ 1 0
  · simpa [hΦdef, Real.smoothTransition.one, Real.smoothTransition.zero] using key
  · exact hΦ.comp (contDiff_fst.prodMk (hβ.comp contDiff_snd))
  · exact hΦ.comp (contDiff_fst.prodMk (hα.comp contDiff_snd))
  · intro u s
    simp only [hp s]
  · intro u s v hv e
    exact hne s v hv (hΦinj u e)
  · intro u s
    refine sqrt_add_dot3_pos_of_nonneg (sub_ne_zero.2 fun e =>
      hne s 0 (left_mem_Icc.2 zero_le_one) (hΦinj u e)) ?_
    have := hside hε₀ u _ _ (hz₀ s)
    simpa [dot3, hΦdef] using this
  · intro u s
    refine sqrt_add_dot3_pos_of_nonneg (sub_ne_zero.2 fun e =>
      hne s 1 (right_mem_Icc.2 zero_le_one) (hΦinj u e)) ?_
    have := hside hε₁ u _ _ (hz₁ s)
    simpa [dot3, hΦdef] using this

/-! ### A vanishing case -/

/-- The velocity of a curve lying in the plane `y = 0` has no component along `y`. -/
theorem deriv_snd_fst_eq_zero {c : ℝ → ℝ × ℝ × ℝ} (hc : ∀ s, (c s).2.1 = 0) (s : ℝ) :
    (deriv c s).2.1 = 0 := by
  by_cases h : DifferentiableAt ℝ c s
  · have h2 := hasDerivAt_c2 h.hasDerivAt
    have h0 : HasDerivAt (fun s => (c s).2.1) 0 s := by
      simp only [hc]
      exact hasDerivAt_const s 0
    exact h2.unique h0
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

/-- The linking integral of a closed curve and an arc that both lie in the plane `y = 0`
vanishes, when the arc is closed up by half-lines of that plane. -/
theorem arcLinking_eq_zero_of_coplanar {α β : ℝ → ℝ × ℝ × ℝ} (hβ : ∀ s, (β s).2.1 = 0)
    (hα : ∀ v, (α v).2.1 = 0) {n₀ n₁ : ℝ × ℝ × ℝ} (h₀ : n₀.2.1 = 0) (h₁ : n₁.2.1 = 0) (T : ℝ) :
    arcLinking n₀ n₁ T β α = 0 := by
  have hdet : ∀ a b d : ℝ × ℝ × ℝ, a.2.1 = 0 → b.2.1 = 0 → d.2.1 = 0 → det3 a b d = 0 := by
    intro a b d ha hb hd
    simp [det3, ha, hb, hd]
  have hK : ∀ u v, gaussIntegrand (deriv β u) (deriv α v) (β u - α v) = 0 := by
    intro u v
    rw [gaussIntegrand, hdet _ _ _ (deriv_snd_fst_eq_zero hβ u) (deriv_snd_fst_eq_zero hα v)
      (by simp [hβ u, hα v]), zero_div]
  have hM : ∀ (n p : ℝ × ℝ × ℝ), n.2.1 = 0 → p.2.1 = 0 → ∀ u,
      monopole n (β u - p) (deriv β u) = 0 := by
    intro n p hn hp u
    rw [monopole, hdet _ _ _ hn (by simp [hβ u, hp]) (deriv_snd_fst_eq_zero hβ u), zero_div]
  simp [arcLinking, hK, hM n₀ (α 0) h₀ (hα 0), hM n₁ (α 1) h₁ (hα 1)]

end GaussLinking
