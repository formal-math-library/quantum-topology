/-
The absence of triple points with three positive crossings is stable under small perturbations of
an isotopy of links.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Reidemeister.ReadOffStability

/-!
# Stability of the absence of positive triple points

An isotopy of links in `ℝ³` satisfies `Diagram.NoPositiveTriple` when, at all times between `0`
and `1`, its vertical projection is immersed and shows no triple point at which the three
crossings are positive, not even in the limit.  This file proves that the condition survives every
perturbation of the isotopy that is small together with its velocities and keeps the heights:
`Diagram.NoPositiveTriple.exists_pos_forall_close`.  Applied to a generic perturbation of the
isotopy, it shows that no triple point event of the perturbed isotopy has three positive
crossings.

The proof is a compactness argument without sequences.  The speed of the projected curves is
bounded below, so the projection of every nearby link is injective on parameter intervals of a
fixed length; three points of a nearby link over one point of the plane, at different heights, are
therefore pairwise far apart on the circles.  On the compact set of such triples of points, with
heights in weakly decreasing order, the sum of the distances of the projected points and of the
negative parts of the three determinants of the original isotopy is positive, hence bounded below,
while a positive triple point of a nearby link makes this sum small.

## Main results

* `Diagram.ne_of_norm_deriv_sub_le`: a curve whose velocity stays close to a fixed nonzero vector
  is injective.
* `Diagram.exists_pos_le_norm_of_periodic_snd`, `Diagram.exists_norm_le_of_periodic_snd`,
  `Diagram.exists_modulus_of_periodic_snd`: bounds and a modulus of continuity, uniform over a
  closed interval of times, for a continuous function of a time and a periodic parameter.
* `Diagram.NoPositiveTriple.exists_pos_forall_close`: the stability statement.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- A differentiable curve whose velocity stays, on an interval, closer to a fixed vector than the
length of this vector takes different values at the two ends of the interval. -/
theorem ne_of_norm_deriv_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℝ → V}
    {v : V} {κ a b : ℝ} (hP : Differentiable ℝ P) (hab : a < b) (hκ : κ < ‖v‖)
    (h : ∀ τ ∈ Set.Icc a b, ‖deriv P τ - v‖ ≤ κ) : P a ≠ P b := by
  intro heq
  have hd : ∀ τ, HasDerivAt (fun τ => P τ - τ • v) (deriv P τ - v) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => τ • v) ((1 : ℝ) • v) τ := (hasDerivAt_id τ).smul_const v
    rw [one_smul] at h1
    exact (hP τ).hasDerivAt.sub h1
  have key : ‖(P b - b • v) - (P a - a • v)‖ ≤ κ * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => P τ - τ • v)
      (fun τ _ => (hd τ).hasDerivWithinAt) (fun τ hτ => h τ hτ) (convex_Icc a b)
      (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le)
  have e : (P b - b • v) - (P a - a • v) = -((b - a) • v) := by
    rw [heq, sub_smul]
    abel
  rw [e, norm_neg, norm_smul] at key
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.ne')
  nlinarith

/-- A continuous function of a time and a parameter that is periodic in the parameter and does not
vanish at the times of a closed interval is bounded away from zero at these times. -/
theorem exists_pos_le_norm_of_periodic_snd {V : Type*} [NormedAddCommGroup V] {g : ℝ × ℝ → V}
    (hg : Continuous g) {T : ℝ} (hT : 0 < T) (hper : ∀ u, Function.Periodic (fun τ => g (u, τ)) T)
    {a b : ℝ} (hne : ∀ u ∈ Set.Icc a b, ∀ τ, g (u, τ) ≠ 0) :
    ∃ c > 0, ∀ u ∈ Set.Icc a b, ∀ τ, c ≤ ‖g (u, τ)‖ := by
  obtain ⟨c, hc, hmin⟩ := Reidemeister.exists_pos_forall_le_of_isCompact
    (K := Set.Icc a b ×ˢ Set.Icc 0 T) (S := Set.Icc a b ×ˢ Set.univ) (g := fun x => ‖g x‖)
    (isCompact_Icc.prod isCompact_Icc) (isClosed_Icc.prod isClosed_univ) hg.norm
    (fun x hx => norm_pos_iff.2 (hne x.1 hx.1 x.2)) (fun x hx => by
      obtain ⟨k, hk⟩ := Reidemeister.exists_int_sub_mem_Ico hT x.2
      refine ⟨(x.1, x.2 - k * T), ⟨⟨hx.1, Set.Ico_subset_Icc_self hk⟩, hx.1, Set.mem_univ _⟩, ?_⟩
      show ‖g (x.1, x.2 - k * T)‖ = ‖g x‖
      rw [(hper x.1).sub_int_mul_eq k])
  exact ⟨c, hc, fun u hu τ => hmin (u, τ) ⟨hu, Set.mem_univ _⟩⟩

/-- A continuous function of a time and a parameter that is periodic in the parameter is bounded
at the times of a closed interval. -/
theorem exists_norm_le_of_periodic_snd {V : Type*} [NormedAddCommGroup V] {g : ℝ × ℝ → V}
    (hg : Continuous g) {T : ℝ} (hT : 0 < T) (hper : ∀ u, Function.Periodic (fun τ => g (u, τ)) T)
    (a b : ℝ) : ∃ M, ∀ u ∈ Set.Icc a b, ∀ τ, ‖g (u, τ)‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := 0) (b := T))
    |>.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun u hu τ => ?_⟩
  obtain ⟨k, hk⟩ := Reidemeister.exists_int_sub_mem_Ico hT τ
  have h1 := hC (u, τ - k * T) ⟨hu, Set.Ico_subset_Icc_self hk⟩
  rwa [(hper u).sub_int_mul_eq k] at h1

/-- A continuous function of a time and a parameter that is periodic in the parameter is uniformly
continuous in the parameter, uniformly over the times of a closed interval. -/
theorem exists_modulus_of_periodic_snd {V : Type*} [NormedAddCommGroup V] {g : ℝ × ℝ → V}
    (hg : Continuous g) {T : ℝ} (hT : 0 < T) (hper : ∀ u, Function.Periodic (fun τ => g (u, τ)) T)
    (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u ∈ Set.Icc a b, ∀ σ τ, |σ - τ| ≤ r → ‖g (u, σ) - g (u, τ)‖ ≤ ε := by
  have huc := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := -T) (b := 2 * T))).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min (δ / 2) T, lt_min (half_pos hδ) hT, fun u hu σ τ hστ => ?_⟩
  obtain ⟨k, hk⟩ := Reidemeister.exists_int_sub_mem_Ico hT σ
  have h1 : |σ - τ| ≤ δ / 2 := hστ.trans (min_le_left _ _)
  have h2 : |σ - τ| ≤ T := hστ.trans (min_le_right _ _)
  have h3 := abs_le.1 h2
  have hσ : σ - k * T ∈ Set.Icc (-T) (2 * T) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hτ : τ - k * T ∈ Set.Icc (-T) (2 * T) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hd : dist ((u, σ - k * T) : ℝ × ℝ) (u, τ - k * T) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have e : σ - k * T - (τ - k * T) = σ - τ := sub_sub_sub_cancel_right _ _ _
    rw [e, max_eq_right (abs_nonneg _)]
    exact h1.trans_lt (half_lt_self hδ)
  have h4 := hδ' (u, σ - k * T) ⟨hu, hσ⟩ (u, τ - k * T) ⟨hu, hτ⟩ hd
  rw [dist_eq_norm, (hper u).sub_int_mul_eq k, (hper u).sub_int_mul_eq k] at h4
  exact h4.le

/-- If two pairs of vectors of the plane are close and the determinant of the second pair is not
negative, the determinant of the first pair is not very negative. -/
theorem neg_planeDet_le_of_close {a b a' b' : EuclideanSpace ℝ (Fin 2)} {M ε : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (ha' : ‖a' - a‖ ≤ ε) (hb' : ‖b' - b‖ ≤ ε) (hε : ε ≤ 1)
    (hd : 0 ≤ planeDet a' b') : -planeDet a b ≤ (2 * M + 1) * ε := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans ha'
  have e : planeDet a' b' - planeDet a b = planeDet (a' - a) b' + planeDet a (b' - b) := by
    simp only [planeDet, PiLp.sub_apply]
    ring
  have hb'' : ‖b'‖ ≤ M + 1 := by
    have h1 : ‖b'‖ ≤ ‖b' - b‖ + ‖b‖ := by
      have := norm_add_le (b' - b) b
      rwa [sub_add_cancel] at this
    linarith
  have h1 : |planeDet (a' - a) b'| ≤ ε * (M + 1) :=
    (Reidemeister.abs_planeDet_le _ _).trans (mul_le_mul ha' hb'' (norm_nonneg _) hε0)
  have h2 : |planeDet a (b' - b)| ≤ M * ε :=
    (Reidemeister.abs_planeDet_le _ _).trans (mul_le_mul ha hb' (norm_nonneg _) hM)
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  nlinarith

/-- **The absence of positive triple points is stable.**  Let `Φ` be a smooth isotopy of links in
`ℝ³` that shows no triple point with three positive crossings between the times `0` and `1`
(`Diagram.NoPositiveTriple`).  Then there is `ε > 0` such that the same holds for every family of
links `G` which, at all times between `0` and `1`, is within `ε` of `Φ` together with its
velocities and has the same heights as `Φ`. -/
theorem NoPositiveTriple.exists_pos_forall_close
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (h : NoPositiveTriple Φ) :
    ∃ ε > 0, ∀ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖G u i t - Φ u i t‖ ≤ ε ∧
        ‖deriv (G u i) t - deriv (Φ u i) t‖ ≤ ε ∧ G u i t 2 = Φ u i t 2) →
      NoPositiveTriple G := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- positions and projected velocities of `Φ`
  have hW : ∀ i, Continuous fun z : ℝ × ℝ => Φ z.1 i z.2 := fun i => (hΦ i).continuous
  have hV : ∀ i, Continuous fun z : ℝ × ℝ => vertProj (deriv (Φ z.1 i) z.2) := fun i =>
    vertProjL.continuous.comp (Reidemeister.continuous_deriv_curve
      (h := fun p : ℝ × ℝ => Φ p.1 i p.2) ((hΦ i).of_le (by simp)))
  have hVper : ∀ i u, Function.Periodic (fun τ => vertProj (deriv (Φ u i) τ)) (2 * Real.pi) :=
    fun i u τ => by
      show vertProj (deriv (Φ u i) (τ + 2 * Real.pi)) = vertProj (deriv (Φ u i) τ)
      rw [Reidemeister.periodic_deriv ((Φ u).periodic i) τ]
  have hdΦ : ∀ u i τ, deriv (fun t => vertProj (Φ u i t)) τ = vertProj (deriv (Φ u i) τ) :=
    fun u i τ => deriv_vertProj_comp (((Φ u).contDiff i).differentiable (by simp) τ)
  -- the speed of the projections is bounded below and above
  have hc : ∀ i, ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ, c ≤ ‖vertProj (deriv (Φ u i) τ)‖ :=
    fun i => exists_pos_le_norm_of_periodic_snd (hV i) hpi (hVper i) fun u hu τ => by
      have := (h u hu).1 i τ
      rwa [hdΦ] at this
  choose c hc hc' using hc
  obtain ⟨c₀, hc₀, hc₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite c hc
  have hM : ∀ i, ∃ M, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ, ‖vertProj (deriv (Φ u i) τ)‖ ≤ M :=
    fun i => exists_norm_le_of_periodic_snd (hV i) hpi (hVper i) 0 1
  choose M hM using hM
  obtain ⟨M₀, hM₀, hM₀'⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ i, M i ≤ M₀ :=
    ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))⟩
  -- a modulus of continuity of the projected velocities
  have hr : ∀ i, ∃ r > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ σ τ, |σ - τ| ≤ r →
      ‖vertProj (deriv (Φ u i) σ) - vertProj (deriv (Φ u i) τ)‖ ≤ c₀ / 4 := fun i =>
    exists_modulus_of_periodic_snd (hV i) hpi (hVper i) 0 1 (by positivity)
  choose r hr hr' using hr
  obtain ⟨r₀, hr₀, hr₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite r hr
  -- the defect of a triple of far apart points with weakly decreasing heights is bounded below
  have hm : ∀ q : Fin n × Fin n × Fin n, ∃ m > 0, ∀ x : ℝ × ℝ × ℝ × ℝ, x.1 ∈ Set.Icc (0 : ℝ) 1 →
      Reidemeister.FarApart (2 * Real.pi) r₀ q.1 q.2.1 x.2.1 x.2.2.1 →
      Reidemeister.FarApart (2 * Real.pi) r₀ q.2.1 q.2.2 x.2.2.1 x.2.2.2 →
      Reidemeister.FarApart (2 * Real.pi) r₀ q.1 q.2.2 x.2.1 x.2.2.2 →
      Φ x.1 q.2.1 x.2.2.1 2 ≤ Φ x.1 q.1 x.2.1 2 → Φ x.1 q.2.2 x.2.2.2 2 ≤ Φ x.1 q.2.1 x.2.2.1 2 →
      m ≤ ‖vertProj (Φ x.1 q.1 x.2.1) - vertProj (Φ x.1 q.2.1 x.2.2.1)‖ +
        ‖vertProj (Φ x.1 q.2.1 x.2.2.1) - vertProj (Φ x.1 q.2.2 x.2.2.2)‖ +
        max (-planeDet (vertProj (deriv (Φ x.1 q.1) x.2.1))
          (vertProj (deriv (Φ x.1 q.2.1) x.2.2.1))) 0 +
        max (-planeDet (vertProj (deriv (Φ x.1 q.1) x.2.1))
          (vertProj (deriv (Φ x.1 q.2.2) x.2.2.2))) 0 +
        max (-planeDet (vertProj (deriv (Φ x.1 q.2.1) x.2.2.1))
          (vertProj (deriv (Φ x.1 q.2.2) x.2.2.2))) 0 := by
    rintro ⟨i, j, k⟩
    have hA : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => Φ x.1 l x.2.1 := fun l =>
      (hW l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1))
    have hB : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => Φ x.1 l x.2.2.1 := fun l =>
      (hW l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1))
    have hC : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => Φ x.1 l x.2.2.2 := fun l =>
      (hW l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2))
    have hA' : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => vertProj (deriv (Φ x.1 l) x.2.1) :=
      fun l => (hV l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1))
    have hB' : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => vertProj (deriv (Φ x.1 l) x.2.2.1) :=
      fun l => (hV l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1))
    have hC' : ∀ l, Continuous fun x : ℝ × ℝ × ℝ × ℝ => vertProj (deriv (Φ x.1 l) x.2.2.2) :=
      fun l => (hV l).comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2))
    have hz : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hp : Continuous vertProj := vertProjL.continuous
    have key : ∃ m > 0, ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        Reidemeister.FarApart (2 * Real.pi) r₀ i j x.2.1 x.2.2.1 ∧
        Reidemeister.FarApart (2 * Real.pi) r₀ j k x.2.2.1 x.2.2.2 ∧
        Reidemeister.FarApart (2 * Real.pi) r₀ i k x.2.1 x.2.2.2 ∧
        Φ x.1 j x.2.2.1 2 ≤ Φ x.1 i x.2.1 2 ∧ Φ x.1 k x.2.2.2 2 ≤ Φ x.1 j x.2.2.1 2},
        m ≤ ‖vertProj (Φ x.1 i x.2.1) - vertProj (Φ x.1 j x.2.2.1)‖ +
        ‖vertProj (Φ x.1 j x.2.2.1) - vertProj (Φ x.1 k x.2.2.2)‖ +
        max (-planeDet (vertProj (deriv (Φ x.1 i) x.2.1))
          (vertProj (deriv (Φ x.1 j) x.2.2.1))) 0 +
        max (-planeDet (vertProj (deriv (Φ x.1 i) x.2.1))
          (vertProj (deriv (Φ x.1 k) x.2.2.2))) 0 +
        max (-planeDet (vertProj (deriv (Φ x.1 j) x.2.2.1))
          (vertProj (deriv (Φ x.1 k) x.2.2.2))) 0 := by
      refine Reidemeister.exists_pos_forall_le_of_isCompact
        (K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ
          Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))) ?_ ?_ ?_ ?_
      · -- the set is closed
        refine (isClosed_Icc.preimage continuous_fst).inter
          (((Reidemeister.isClosed_setOf_farApart (2 * Real.pi) r₀ i j).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.1, x.2.2.1))).inter
          (((Reidemeister.isClosed_setOf_farApart (2 * Real.pi) r₀ j k).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.2.1, x.2.2.2))).inter
          (((Reidemeister.isClosed_setOf_farApart (2 * Real.pi) r₀ i k).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.1, x.2.2.2))).inter
          ((isClosed_le (hz.comp (hB j)) (hz.comp (hA i))).inter
            (isClosed_le (hz.comp (hC k)) (hz.comp (hB j)))))))
      · -- the defect is continuous
        exact ((((((hp.comp (hA i)).sub (hp.comp (hB j))).norm.add
          ((hp.comp (hB j)).sub (hp.comp (hC k))).norm).add
          ((Reidemeister.continuous_planeDet_comp (hA' i) (hB' j)).neg.max continuous_const)).add
          ((Reidemeister.continuous_planeDet_comp (hA' i) (hC' k)).neg.max continuous_const)).add
          ((Reidemeister.continuous_planeDet_comp (hB' j) (hC' k)).neg.max continuous_const))
      · -- the defect is positive
        rintro ⟨u, s, t, q⟩ ⟨hu, h12, h23, h13, hz1, hz2⟩
        simp only at hu h12 h23 h13 hz1 hz2 ⊢
        by_contra hnot
        push Not at hnot
        have n1 := norm_nonneg (vertProj (Φ u i s) - vertProj (Φ u j t))
        have n2 := norm_nonneg (vertProj (Φ u j t) - vertProj (Φ u k q))
        have n3 := le_max_right
          (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u j) t))) 0
        have n4 := le_max_right
          (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u k) q))) 0
        have n5 := le_max_right
          (-planeDet (vertProj (deriv (Φ u j) t)) (vertProj (deriv (Φ u k) q))) 0
        have n3' := le_max_left
          (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u j) t))) 0
        have n4' := le_max_left
          (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u k) q))) 0
        have n5' := le_max_left
          (-planeDet (vertProj (deriv (Φ u j) t)) (vertProj (deriv (Φ u k) q))) 0
        have e1 : vertProj (Φ u i s) = vertProj (Φ u j t) :=
          sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
        have e2 : vertProj (Φ u j t) = vertProj (Φ u k q) :=
          sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
        have hs1 : Φ u j t 2 < Φ u i s 2 := by
          rcases hz1.lt_or_eq with h' | h'
          · exact h'
          · exfalso
            obtain ⟨hij, z, hz'⟩ := (Φ u).injective (eq_of_vertProj_eq_of_apply_two_eq e1 h'.symm)
            rcases h12 with h12 | h12
            · exact h12 hij
            · have := h12 z
              rw [hz', sub_self, abs_zero] at this
              exact hr₀.not_ge this
        have hs2 : Φ u k q 2 < Φ u j t 2 := by
          rcases hz2.lt_or_eq with h' | h'
          · exact h'
          · exfalso
            obtain ⟨hij, z, hz'⟩ := (Φ u).injective (eq_of_vertProj_eq_of_apply_two_eq e2 h'.symm)
            rcases h23 with h23 | h23
            · exact h23 hij
            · have := h23 z
              rw [hz', sub_self, abs_zero] at this
              exact hr₀.not_ge this
        refine (h u hu).2 i j k s t q e1 e2 hs1 hs2 ⟨?_, ?_, ?_⟩
        · rw [hdΦ, hdΦ]
          linarith
        · rw [hdΦ, hdΦ]
          linarith
        · rw [hdΦ, hdΦ]
          linarith
      · -- reduction to one period
        rintro ⟨u, s, t, q⟩ ⟨hu, h12, h23, h13, hz1, hz2⟩
        simp only at hu h12 h23 h13 hz1 hz2
        obtain ⟨a, ha⟩ := Reidemeister.exists_int_sub_mem_Ico hpi s
        obtain ⟨b, hb⟩ := Reidemeister.exists_int_sub_mem_Ico hpi t
        obtain ⟨d, hd⟩ := Reidemeister.exists_int_sub_mem_Ico hpi q
        have pΦ : ∀ (l : Fin n) (x : ℝ) (z : ℤ), Φ u l (x - z * (2 * Real.pi)) = Φ u l x :=
          fun l x z => ((Φ u).periodic l).sub_int_mul_eq z
        have pD : ∀ (l : Fin n) (x : ℝ) (z : ℤ),
            deriv (Φ u l) (x - z * (2 * Real.pi)) = deriv (Φ u l) x :=
          fun l x z => (Reidemeister.periodic_deriv ((Φ u).periodic l)).sub_int_mul_eq z
        refine ⟨(u, s - a * (2 * Real.pi), t - b * (2 * Real.pi), q - d * (2 * Real.pi)),
          ⟨⟨hu, Set.Ico_subset_Icc_self ha, Set.Ico_subset_Icc_self hb,
            Set.Ico_subset_Icc_self hd⟩, hu, h12.sub_int_mul a b, h23.sub_int_mul b d,
            h13.sub_int_mul a d, ?_, ?_⟩, ?_⟩
        · show Φ u j (t - b * (2 * Real.pi)) 2 ≤ Φ u i (s - a * (2 * Real.pi)) 2
          rw [pΦ, pΦ]
          exact hz1
        · show Φ u k (q - d * (2 * Real.pi)) 2 ≤ Φ u j (t - b * (2 * Real.pi)) 2
          rw [pΦ, pΦ]
          exact hz2
        · simp only [pΦ, pD]
    obtain ⟨m, hm, hmin⟩ := key
    exact ⟨m, hm, fun x h1 h2 h3 h4 h5 h6 => hmin x ⟨h1, h2, h3, h4, h5, h6⟩⟩
  choose m hm hm' using hm
  obtain ⟨m₀, hm₀, hm₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite m hm
  have hden : 0 < 6 * M₀ + 8 := by linarith
  refine ⟨min (c₀ / 4) (min 1 (m₀ / (6 * M₀ + 8))),
    lt_min (by positivity) (lt_min one_pos (div_pos hm₀ hden)), fun G hG u hu => ?_⟩
  set ε := min (c₀ / 4) (min 1 (m₀ / (6 * M₀ + 8))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min one_pos (div_pos hm₀ hden))
  have hε1 : ε ≤ c₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε * (6 * M₀ + 8) ≤ m₀ := by
    have : ε ≤ m₀ / (6 * M₀ + 8) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hden] at this
  -- the projections of `G` and their velocities are close to those of `Φ`
  have hdG : ∀ i τ, deriv (fun t => vertProj (G u i t)) τ = vertProj (deriv (G u i) τ) :=
    fun i τ => deriv_vertProj_comp (((G u).contDiff i).differentiable (by simp) τ)
  have hclose : ∀ i τ, ‖vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) τ)‖ ≤ ε :=
    fun i τ => by
      have e : vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) τ) =
          vertProj (deriv (G u i) τ - deriv (Φ u i) τ) := (vertProjL.map_sub _ _).symm
      rw [e]
      exact (Reidemeister.norm_vertProj_le _).trans (hG u hu i τ).2.1
  have hclose0 : ∀ i τ, ‖vertProj (G u i τ) - vertProj (Φ u i τ)‖ ≤ ε := fun i τ => by
    have e : vertProj (G u i τ) - vertProj (Φ u i τ) = vertProj (G u i τ - Φ u i τ) :=
      (vertProjL.map_sub _ _).symm
    rw [e]
    exact (Reidemeister.norm_vertProj_le _).trans (hG u hu i τ).1
  -- the projections of `G` are injective on short intervals
  have hloc : ∀ i a b, a < b → b - a ≤ r₀ → vertProj (G u i a) ≠ vertProj (G u i b) := by
    intro i a b hab hba
    refine ne_of_norm_deriv_sub_le (P := fun t => vertProj (G u i t))
      (v := vertProj (deriv (Φ u i) a)) (κ := c₀ / 2) ?_ hab ?_ ?_
    · exact fun τ => vertProjL.differentiableAt.comp τ
        (((G u).contDiff i).differentiable (by simp) τ)
    · have := (hc₀' i).trans (hc' i u hu a)
      linarith
    · intro τ hτ
      rw [hdG]
      have h1 := hclose i τ
      have h2 := hr' i u hu τ a (by
        rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
        linarith [hτ.2, hr₀' i])
      calc ‖vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) a)‖
          ≤ ‖vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) τ)‖ +
            ‖vertProj (deriv (Φ u i) τ) - vertProj (deriv (Φ u i) a)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c₀ / 2 := by linarith
  -- two points of `G` over one point of the plane at different heights are far apart
  have hfar : ∀ i j s t, vertProj (G u i s) = vertProj (G u j t) → G u i s 2 ≠ G u j t 2 →
      Reidemeister.FarApart (2 * Real.pi) r₀ i j s t := by
    intro i j s t hst hne
    by_cases hij : i = j
    · subst hij
      refine Or.inr fun z => ?_
      by_contra hlt
      push Not at hlt
      have hper : G u i (t + z * (2 * Real.pi)) = G u i t := ((G u).periodic i).int_mul z t
      have hlt' := abs_lt.1 hlt
      rcases lt_trichotomy s (t + z * (2 * Real.pi)) with h1 | h1 | h1
      · exact hloc i s (t + z * (2 * Real.pi)) h1 (by linarith) (by rw [hper]; exact hst)
      · exact hne (by rw [h1, hper])
      · exact hloc i (t + z * (2 * Real.pi)) s h1 (by linarith) (by rw [hper]; exact hst.symm)
    · exact Or.inl hij
  refine ⟨fun i τ => ?_, fun i j k s t q e1 e2 hs1 hs2 hd => ?_⟩
  · rw [hdG]
    intro h0
    have h1 := hclose i τ
    rw [h0, zero_sub, norm_neg] at h1
    have h2 := (hc₀' i).trans (hc' i u hu τ)
    linarith
  · rw [hdG, hdG, hdG] at hd
    obtain ⟨hd1, hd2, hd3⟩ := hd
    have hz : ∀ l τ, G u l τ 2 = Φ u l τ 2 := fun l τ => (hG u hu l τ).2.2
    have f12 := hfar i j s t e1 hs1.ne'
    have f23 := hfar j k t q e2 hs2.ne'
    have f13 := hfar i k s q (e1.trans e2) (hs2.trans hs1).ne'
    have key := hm' (i, j, k) (u, s, t, q) hu f12 f23 f13
      (by rw [← hz, ← hz]; exact hs1.le) (by rw [← hz, ← hz]; exact hs2.le)
    simp only at key
    have b1 : ‖vertProj (Φ u i s) - vertProj (Φ u j t)‖ ≤ 2 * ε := by
      have e : vertProj (Φ u i s) - vertProj (Φ u j t) =
          (vertProj (G u j t) - vertProj (Φ u j t)) -
            (vertProj (G u i s) - vertProj (Φ u i s)) := by
        rw [e1]
        abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [hclose0 i s, hclose0 j t])
    have b2 : ‖vertProj (Φ u j t) - vertProj (Φ u k q)‖ ≤ 2 * ε := by
      have e : vertProj (Φ u j t) - vertProj (Φ u k q) =
          (vertProj (G u k q) - vertProj (Φ u k q)) -
            (vertProj (G u j t) - vertProj (Φ u j t)) := by
        rw [e2]
        abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [hclose0 j t, hclose0 k q])
    have hMi : ∀ l τ, ‖vertProj (deriv (Φ u l) τ)‖ ≤ M₀ := fun l τ =>
      (hM l u hu τ).trans (hM₀' l)
    have b3 : max (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u j) t))) 0 ≤
        (2 * M₀ + 1) * ε :=
      max_le (neg_planeDet_le_of_close (hMi i s) (hMi j t) (hclose i s) (hclose j t) hε2 hd1)
        (by positivity)
    have b4 : max (-planeDet (vertProj (deriv (Φ u i) s)) (vertProj (deriv (Φ u k) q))) 0 ≤
        (2 * M₀ + 1) * ε :=
      max_le (neg_planeDet_le_of_close (hMi i s) (hMi k q) (hclose i s) (hclose k q) hε2 hd2)
        (by positivity)
    have b5 : max (-planeDet (vertProj (deriv (Φ u j) t)) (vertProj (deriv (Φ u k) q))) 0 ≤
        (2 * M₀ + 1) * ε :=
      max_le (neg_planeDet_le_of_close (hMi j t) (hMi k q) (hclose j t) (hclose k q) hε2 hd3)
        (by positivity)
    have hmm := hm₀' (i, j, k)
    nlinarith

end Diagram
