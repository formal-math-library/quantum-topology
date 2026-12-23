/-
Rounding a polygon together with the rays from it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.TubeRays
import Canon.Diagram.MoveBound.Proofs.Tower.AmbientHomeomorph
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedFamily

/-!
# Rounding a polygon together with the rays from it

Near a vertex the rays lie in the plane there and do not change along the polygon, so a push along
the difference of the two edge vectors that keeps that plane rounds the corner and carries the rays
along.  The pushes at all vertices together take the short rays from the polygon onto those from
its rounding.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.roundLoop`: a rounded component, read on the circle.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_homeomorph_roundLoop_rays`.
-/

open Set Filter Reidemeister
open scoped Topology Real

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ}

/-- A component of the rounded polygon, read on the circle. -/
def roundLoop (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)) (e : ℝ) (i : Fin k) (z : Circle) :
    EuclideanSpace ℝ (Fin 3) :=
  roundedCurve e v i (Complex.arg (z : ℂ) * (n / (2 * π)))

/-- It is the rounded polygon at the rescaled parameter. -/
theorem roundLoop_exp (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)) (e : ℝ) (i : Fin k)
    (θ : ℝ) : roundLoop v e i (Circle.exp θ) = roundedCurve e v i (θ * (n / (2 * π))) := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [roundLoop, hj, ← (periodic_roundedCurve e v i).int_mul j (θ * (n / (2 * π)))]
  congr 1
  field_simp

/-- The velocities of the rays are bounded. -/
theorem exists_norm_rayVel_le [NeZero n]
    (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ∃ C, ∀ i p, ‖rayVel o i p‖ ≤ C := by
  choose C hC using fun i => isCompact_univ.exists_bound_of_continuousOn
    (continuous_rayVel o i).continuousOn
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨M, fun i p => (hC i p (mem_univ p)).trans (hM ⟨i, rfl⟩)⟩

/-- **Rounding with the rays.**  For all small roundings a homeomorphism takes the short rays from
the polygon onto the rays from the rounded polygon. -/
theorem exists_homeomorph_roundLoop_rays [NeZero n]
    {v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)} (hv : IsEmbedded (cyclicNext (Fin k) n) v)
    {ν : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        ∀ i z u, ∀ s ∈ Icc 0 s₀, H (coreLoop v i z + s • rayVel o i (z, u)) =
          roundLoop v e i z + s • rayVel o i (z, u) := by
  set next := cyclicNext (Fin k) n with hnext
  obtain ⟨r, hr, hsep, hnear⟩ := exists_radius_of_isEmbedded hv
  set prev : Fin k × ZMod n → Fin k × ZMod n := fun a => (a.1, a.2 - 1) with hprev
  have hnp : ∀ a, next (prev a) = a := fun a => by simp [hnext, hprev, cyclicNext]
  have hin : ∀ a, 0 < ν a (v a - v (prev a)) := fun a => by simpa [hnp] using hfr.into (prev a)
  let νc : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun a =>
    LinearMap.toContinuousLinearMap (ν a)
  choose ε₀ hε₀ hpush using fun a => exists_corner_push (v a) (e := v a - v (prev a))
    (f := v (next a) - v a) (νc a) (hin a) (hfr.out a) (half_pos hr)
  obtain ⟨C, hC⟩ := exists_norm_rayVel_le o
  -- bounds for the functionals at the neighbouring corners
  have hK : ∀ a, ∃ K, (∀ j, |ν a (o (next a) j)| ≤ K) ∧ ∀ j, |ν a (o (prev a) j)| ≤ K := fun a => by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => |ν a (o (next a) j)| + |ν a (o (prev a) j)|
    exact ⟨_, fun l => (le_add_of_nonneg_right (abs_nonneg _)).trans (hj l),
      fun l => (le_add_of_nonneg_left (abs_nonneg _)).trans (hj l)⟩
  choose K hK1 hK2 using hK
  set μ : Fin k × ZMod n → ℝ := fun a => min (ν a (v a - v (prev a))) (ν a (v (next a) - v a))
  have hμ : ∀ a, 0 < μ a := fun a => lt_min (hin a) (hfr.out a)
  have hs0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |s| * C < r / 4 ∧ ∀ a, |s| * (4 * K a) < μ a :=
    (eventually_mul_lt (by positivity)).and (eventually_all.2 fun a => eventually_mul_lt (hμ a))
  obtain ⟨s₀, ⟨hs0C, hs0K⟩, hs0p⟩ := (hs0.and self_mem_nhdsWithin).exists
  have hs0' : 0 < s₀ := hs0p
  rw [abs_of_pos hs0'] at hs0C
  simp only [abs_of_pos hs0'] at hs0K
  refine ⟨s₀, hs0', ?_⟩
  set M := ∑ a, ‖v (next a) - v a‖ with hM
  have hedge : ∀ a, ‖v (next a) - v a‖ ≤ M := fun a =>
    Finset.single_le_sum (f := fun a => ‖v (next a) - v a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  filter_upwards [eventually_all.2 fun a => Filter.eventually_of_mem (Ioo_mem_nhdsGT (hε₀ a))
      fun e he => he,
    eventually_mul_lt (K := 1) (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_mul_lt (K := M) (show 0 < r / 4 by positivity),
    eventually_all.2 fun a => eventually_mul_lt
      (K := 8 * max (ν a (v a - v (prev a))) (ν a (v (next a) - v a))) (hμ a),
    self_mem_nhdsWithin] with e he he4 heM heν hepos
  have he0 : 0 < e := hepos
  rw [abs_of_pos he0, mul_one] at he4
  rw [abs_of_pos he0] at heM
  simp only [abs_of_pos he0] at heν
  choose Ha hout hfix harc using fun a => hpush a e (he a)
  have hr2 : 2 * (r / 2) = r := by ring
  simp only [hr2] at hout
  obtain ⟨H, hH, hHid⟩ := exists_homeomorph_forall_apply Ha
    (B := fun a => Metric.ball (v a) r)
    (fun a p hp => hout a p (by rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hp))
    fun a b hab => Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep a b hab])
  refine ⟨H, fun i z u s hs => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [coreLoop_exp, roundLoop_exp]
  set x := θ * (n / (2 * π)) with hxdef
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hvel : rayVel o i (Circle.exp θ, u) = rayDir o (i, (⌊x⌋ : ℤ)) (Int.fract x) u :=
    edgewise_exp _ i θ u
  have hsC : ‖s • rayVel o i (Circle.exp θ, u)‖ < r / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 (hC i _) (norm_nonneg _) hs0'.le).trans_lt hs0C
  set F := rayVel o i (Circle.exp θ, u) with hF
  rcases le_or_gt e |x - round x| with hx | hx
  · rw [roundedCurve_eq_polyCurve he0 v i hx]
    by_cases hball : ∀ a, polyCurve v i x + s • F ∉ Metric.ball (v a) r
    · exact hHid _ hball
    obtain ⟨a, ha⟩ := not_forall_not.1 hball
    rw [hH a _ ha]
    rw [Metric.mem_ball, dist_eq_norm] at ha
    set t := Int.fract x with ht
    have hfr' : e ≤ t ∧ e ≤ 1 - t := by rwa [← le_min_iff, ← abs_sub_round_eq_min]
    have hclose : ‖edgePoint next v (i, (⌊x⌋ : ℤ)) t - v a‖ < 2 * r := by
      rw [hnext, ← polyCurve_eq_edgePoint]
      have := norm_sub_le (polyCurve v i x + s • F - v a) (s • F)
      rw [show polyCurve v i x + s • F - v a - s • F = polyCurve v i x - v a by abel] at this
      linarith
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    obtain ⟨hT0, hT1, hT⟩ : 0 ≤ unitRamp (2 * t - 1 / 2) ∧ unitRamp (2 * t - 1 / 2) ≤ 2 * t ∧
        1 - unitRamp (2 * t - 1 / 2) ≤ 2 * (1 - t) := by
      have h := heightBlend_mem htI 0
      rw [heightBlend_of_le_quarter (by norm_num)] at h
      exact ⟨h.1.1, h.2⟩
    have hT2 : unitRamp (2 * t - 1 / 2) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hg := planeGauge_unitWeightPoint u
    rw [polyCurve_eq_edgePoint, ← hnext, ← ht]
    rcases hnear a _ t htI hclose with ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [hb] at hvel ⊢
      have hpt : edgePoint next v a t + s • F = v a + t • (v a - v (prev a)) +
          max t 0 • ((v (next a) - v a) - (v a - v (prev a))) + s • F := by
        rw [edgePoint_eq_add, max_eq_left htI.1]; module
      rcases le_or_gt t (1 / 4) with h4 | h4
      · rw [hpt, harc a t (s • F) ?_ fun h => absurd h
          (by rw [abs_of_nonneg htI.1]; exact not_lt.2 hfr'.1), cornerArc_of_ge he0 hfr'.1,
          max_eq_left htI.1]
        · module
        · show ν a (s • F) = 0
          simp [hvel, rayDir_of_le o h4, hfr.flat]
      · refine hfix a _ ?_
        show e * max (ν a _) (ν a _) ≤ |ν a _|
        rw [edgePoint_eq_add, show v a + t • (v (next a) - v a) + s • F - v a =
          t • (v (next a) - v a) + s • F by abel, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
        have hb' : |ν a F| ≤ unitRamp (2 * t - 1 / 2) * K a := by
          rw [hvel, rayDir]
          refine (abs_map_rayOffset_le (ν a) (K := 0) (fun j => by rw [hfr.flat, abs_zero])
            (hK1 a) ⟨hT0, hT2⟩ hg.le).trans (le_of_eq ?_)
          rw [hg]; ring
        have hK0 : 0 ≤ K a := (abs_nonneg _).trans (hK1 a 0)
        have h1 : s * |ν a F| ≤ t * (μ a / 2) := by
          have := mul_le_mul hs.2 (hb'.trans (mul_le_mul_of_nonneg_right hT1 hK0))
            (abs_nonneg _) hs0'.le
          nlinarith [hs0K a, htI.1]
        refine le_trans ?_ (le_abs_self _)
        have h2 := neg_abs_le (ν a F)
        have h3 := min_le_right (ν a (v a - v (prev a))) (ν a (v (next a) - v a))
        nlinarith [heν a, mul_le_mul_of_nonneg_left h2 hs.1, hμ a]
    · have hb' : (i, ((⌊x⌋ : ℤ) : ZMod n)) = prev a := by
        rw [← hb]; simp [hprev, cyclicNext]
      rw [hb'] at hvel ⊢
      have hpt : edgePoint next v (prev a) t + s • F = v a + (t - 1) • (v a - v (prev a)) +
          max (t - 1) 0 • ((v (next a) - v a) - (v a - v (prev a))) + s • F := by
        rw [edgePoint_eq_add', hnp, max_eq_right (by linarith [htI.2])]; module
      rcases le_or_gt (3 / 4) t with h4 | h4
      · rw [hpt, harc a (t - 1) (s • F) ?_ fun h => absurd h
          (by rw [abs_of_nonpos (by linarith [htI.2])]; linarith [hfr'.2]),
          cornerArc_of_le he0 (by linarith [hfr'.2]), max_eq_right (by linarith [htI.2])]
        · module
        · show ν a (s • F) = 0
          simp [hvel, rayDir_of_ge o h4, ← hnext, hnp, hfr.flat]
      · refine hfix a _ ?_
        show e * max (ν a _) (ν a _) ≤ |ν a _|
        rw [edgePoint_eq_add', hnp, show v a + (1 - t) • (v (prev a) - v a) + s • F - v a =
          s • F + (-(1 - t)) • (v a - v (prev a)) by module, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
        have hb'' : |ν a F| ≤ (1 - unitRamp (2 * t - 1 / 2)) * K a := by
          rw [hvel, rayDir, ← hnext, hnp]
          refine (abs_map_rayOffset_le (ν a) (K' := 0) (hK2 a)
            (fun j => by rw [hfr.flat, abs_zero]) ⟨hT0, hT2⟩ hg.le).trans (le_of_eq ?_)
          rw [hg]; ring
        have hK0 : 0 ≤ K a := (abs_nonneg _).trans (hK2 a 0)
        have h1 : s * |ν a F| ≤ (1 - t) * (μ a / 2) := by
          have := mul_le_mul hs.2 (hb''.trans (mul_le_mul_of_nonneg_right hT hK0))
            (abs_nonneg _) hs0'.le
          nlinarith [hs0K a, htI.2]
        refine le_trans ?_ (neg_le_abs _)
        have h2 := le_abs_self (ν a F)
        have h3 := min_le_left (ν a (v a - v (prev a))) (ν a (v (next a) - v a))
        nlinarith [heν a, mul_le_mul_of_nonneg_left h2 hs.1, hμ a]
  · -- at the nearest vertex
    set a : Fin k × ZMod n := (i, ((round x : ℤ) : ZMod n)) with ha
    have hn' : next a = (i, ((round x + 1 : ℤ) : ZMod n)) := by simp [hnext, ha, cyclicNext]
    have hp : prev a = (i, ((round x - 1 : ℤ) : ZMod n)) := by simp [hprev, ha]
    set t := x - round x with ht
    have hM' : ‖v a - v (prev a)‖ ≤ M := by
      have := hedge (prev a)
      rwa [hnp] at this
    have key : polyCurve v i x = v a + t • (v a - v (prev a)) +
        max t 0 • ((v (next a) - v a) - (v a - v (prev a))) ∧ ν a F = 0 ∧
        ‖t • (v a - v (prev a)) + max t 0 • ((v (next a) - v a) - (v a - v (prev a)))‖ ≤ r / 4 := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at hx
        have hxK : x = (round x : ℤ) + t := by simp [ht]
        refine ⟨?_, ?_, ?_⟩
        · conv_lhs => rw [hxK]
          rw [polyCurve_intCast_add v i (round x) ⟨h, by linarith⟩, edgePoint_eq_add, ← hnext,
            ← ha, max_eq_left h]
          module
        · rw [hF, show θ = ((round x : ℤ) + t) * (2 * π / n) by
            rw [← hxK, hxdef]; field_simp]
          rw [rayVel, edgewise_exp_of_mem (f := fun a q => rayDir o a q.1 q.2) (fun b y => by
            rw [rayDir_of_ge o (by norm_num), rayDir_of_le o (by norm_num)]) i (round x)
            ⟨h, by linarith⟩, rayDir_of_le o (by linarith), ← ha]
          simp [hfr.flat]
        · rw [max_eq_left h, show t • (v a - v (prev a)) + t • ((v (next a) - v a) -
            (v a - v (prev a))) = t • (v (next a) - v a) by module, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg h]
          nlinarith [hedge a, norm_nonneg (v (next a) - v a)]
      · rw [abs_of_nonpos h] at hx
        have hxK : x = ((round x - 1 : ℤ) : ℝ) + (t + 1) := by simp [ht]
        refine ⟨?_, ?_, ?_⟩
        · conv_lhs => rw [hxK]
          rw [polyCurve_intCast_add v i (round x - 1) ⟨by linarith, by linarith⟩,
            edgePoint_eq_add', ← hnext, ← hp, hnp, max_eq_right h]
          module
        · rw [hF, show θ = (((round x - 1 : ℤ) : ℝ) + (t + 1)) * (2 * π / n) by
            rw [← hxK, hxdef]; field_simp]
          rw [rayVel, edgewise_exp_of_mem (f := fun a q => rayDir o a q.1 q.2) (fun b y => by
            rw [rayDir_of_ge o (by norm_num), rayDir_of_le o (by norm_num)]) i (round x - 1)
            ⟨by linarith, by linarith⟩, rayDir_of_ge o (by linarith), ← hp, ← hnext, hnp]
          simp [hfr.flat]
        · rw [max_eq_right h, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonpos h]
          nlinarith [norm_nonneg (v a - v (prev a))]
    obtain ⟨hpt, hflat, hnorm⟩ := key
    have hnorm' : ‖t • (v a - v (prev a)) + max t 0 • ((v (next a) - v a) - (v a - v (prev a))) +
        s • F‖ ≤ r / 2 := by linarith [norm_add_le (t • (v a - v (prev a)) +
          max t 0 • ((v (next a) - v a) - (v a - v (prev a)))) (s • F)]
    have hball : polyCurve v i x + s • F ∈ Metric.ball (v a) r := by
      rw [Metric.mem_ball, dist_eq_norm, hpt]
      calc _ = ‖t • (v a - v (prev a)) + max t 0 • ((v (next a) - v a) - (v a - v (prev a))) +
            s • F‖ := by congr 1; abel
        _ < r := by linarith
    rw [hH a _ hball, hpt, harc a t (s • F) (by show ν a (s • F) = 0; simp [hflat])
      fun _ => hnorm', roundedCurve, ← ha, ← hn', ← hp]

end LowDimensionalTopology.Tower.Tube
