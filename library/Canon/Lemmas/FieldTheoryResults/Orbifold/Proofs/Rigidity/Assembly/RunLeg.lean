/-
Legs of pieces from framed curves that start and end as they should.
-/
import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Squeeze
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.LegVectors
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Piece

/-!
# Curves run anew as legs of pieces

A framed curve that starts in the prism along a leg, ends along the leg of the model and satisfies
the open conditions of a leg is, run anew and with its framing changed by positive multiples and
multiples of the velocity, a leg of a piece: it has the directions of the curve at each point.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsLegRun`: such curves.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_progress`: a run with given beginning and end.
* `FieldTheoryResults.Orbifold.Rigidity.IsLegRun.exists_isPieceLeg`: the leg of a piece.
-/

open Set Filter Function MeasureTheory RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A smooth function with positive derivative runs from `0` to `1` over `[0, v₀]` as given
functions do near the two ends. -/
theorem exists_progress {v₀ : ℝ} (hv₀ : 0 < v₀) {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hp0 : p 0 = 0) (hp' : 0 < deriv p 0) (hq0 : q v₀ = 1)
    (hq' : 0 < deriv q v₀) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ (∀ v, 0 < deriv U v) ∧ U =ᶠ[𝓝 0] p ∧ U =ᶠ[𝓝 v₀] q := by
  have hpc : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.1 hp).2
  have hqc : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.1 hq).2
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.mem_nhds_iff.1
    (hpc.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp'))
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.mem_nhds_iff.1
    (hqc.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq'))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpc.continuous.continuousOn (s := Icc 0 v₀))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hqc.continuous.continuousOn (s := Icc 0 v₀))
  set M := max M₁ 0 + max M₂ 0 + 1 with hM
  have hMpos : 0 < M := by linarith [le_max_right M₁ 0, le_max_right M₂ 0]
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃, hd₄⟩ : ∃ δ > 0, 2 * δ ≤ δ₁ ∧ 2 * δ ≤ δ₂ ∧ 8 * δ ≤ v₀ ∧
      4 * δ * M < 1 := by
    refine ⟨min (min δ₁ δ₂ / 2) (min (v₀ / 8) (1 / (8 * M))), by positivity, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (min δ₁ δ₂ / 2) (min (v₀ / 8) (1 / (8 * M))), min_le_left δ₁ δ₂]
    · linarith [min_le_left (min δ₁ δ₂ / 2) (min (v₀ / 8) (1 / (8 * M))), min_le_right δ₁ δ₂]
    · linarith [min_le_right (min δ₁ δ₂ / 2) (min (v₀ / 8) (1 / (8 * M))),
        min_le_left (v₀ / 8) (1 / (8 * M))]
    · have h : min (min δ₁ δ₂ / 2) (min (v₀ / 8) (1 / (8 * M))) ≤ 1 / (8 * M) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      linarith
  let b₁ : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  let b₂ : ContDiffBump v₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  set F : ℝ → ℝ := fun v => b₁ v * deriv p v + b₂ v * deriv q v
  set K : ℝ → ℝ := fun v => 1 - b₁ v - b₂ v
  have hF : ContDiff ℝ ∞ F := (b₁.contDiff.mul hpc).add (b₂.contDiff.mul hqc)
  have hK : ContDiff ℝ ∞ K := (contDiff_const.sub b₁.contDiff).sub b₂.contDiff
  have hz₁ : ∀ v, 2 * δ ≤ |v| → b₁ v = 0 := fun v hv =>
    b₁.zero_of_le_dist (by simpa [Real.dist_eq] using hv)
  have hz₂ : ∀ v, 2 * δ ≤ |v - v₀| → b₂ v = 0 := fun v hv =>
    b₂.zero_of_le_dist (by simpa [Real.dist_eq] using hv)
  have hone₁ : ∀ v, |v| ≤ δ → b₁ v = 1 := fun v hv =>
    b₁.one_of_mem_closedBall (by simpa [Real.dist_eq] using hv)
  have hone₂ : ∀ v, |v - v₀| ≤ δ → b₂ v = 1 := fun v hv =>
    b₂.one_of_mem_closedBall (by simpa [Real.dist_eq] using hv)
  -- only one bump at a time
  have hsep : ∀ v, |v| ≤ 4 * δ → b₂ v = 0 := fun v hv => hz₂ v (by
    rw [abs_le] at hv
    rw [abs_of_nonpos (by linarith)]
    linarith)
  have hsep' : ∀ v, |v - v₀| ≤ 4 * δ → b₁ v = 0 := fun v hv => hz₁ v (by
    rw [abs_le] at hv
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hK0 : ∀ v, 0 ≤ K v := fun v => by
    simp only [K]
    by_cases h : |v| ≤ 4 * δ
    · linarith [hsep v h, b₁.le_one (x := v)]
    · linarith [hz₁ v (by linarith), b₂.le_one (x := v)]
  -- the two masses
  have hA : ∫ v in (0 : ℝ)..v₀, F v < 1 := by
    have hf₁ : ∀ v ∈ Icc 0 v₀, F v ≤ M * (b₁ v + b₂ v) := fun v hv => by
      have e₁ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM₁ v hv))
      have e₂ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM₂ v hv))
      have := mul_le_mul_of_nonneg_left
        (show deriv p v ≤ M by linarith [le_max_left M₁ 0, le_max_right M₂ 0]) (b₁.nonneg (x := v))
      have := mul_le_mul_of_nonneg_left
        (show deriv q v ≤ M by linarith [le_max_left M₂ 0, le_max_right M₁ 0]) (b₂.nonneg (x := v))
      simp only [F]
      linarith
    have hb : ∀ v ∈ Icc 0 v₀, b₁ v + b₂ v ≤
        (Icc 0 (2 * δ) ∪ Icc (v₀ - 2 * δ) v₀).indicator (fun _ => (1 : ℝ)) v := fun v hv => by
      by_cases h : v ∈ Icc 0 (2 * δ) ∪ Icc (v₀ - 2 * δ) v₀
      · rw [indicator_of_mem h]
        linarith [hK0 v]
      · rw [indicator_of_notMem h]
        simp only [mem_union, mem_Icc, not_or, not_and, not_le] at h
        rw [hz₁ v (by rw [abs_of_nonneg hv.1]; linarith [h.1 hv.1]), hz₂ v (by
          rw [abs_of_nonpos (by linarith [hv.2])]
          by_contra hlt
          linarith [h.2 (by linarith), hv.2]), add_zero]
    have hint : IntervalIntegrable (fun v => M * (b₁ v + b₂ v)) volume 0 v₀ :=
      (continuous_const.mul (b₁.continuous.add b₂.continuous)).intervalIntegrable _ _
    refine lt_of_le_of_lt (intervalIntegral.integral_mono_on hv₀.le
      (hF.continuous.intervalIntegrable _ _) hint hf₁) ?_
    rw [intervalIntegral.integral_const_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (a := M) ?_ hMpos.le)
      (show M * (4 * δ) < 1 by linarith)
    have hI : ∀ a b, IntervalIntegrable (fun v => b₁ v + b₂ v) volume a b := fun a b =>
      (b₁.continuous.add b₂.continuous).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (2 * δ)) (hI (2 * δ) v₀),
      ← intervalIntegral.integral_add_adjacent_intervals (hI (2 * δ) (v₀ - 2 * δ))
        (hI (v₀ - 2 * δ) v₀)]
    have hmid : ∫ v in (2 * δ)..(v₀ - 2 * δ), b₁ v + b₂ v = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hv
      show b₁ v + b₂ v = 0
      rw [hz₁ v (by rw [abs_of_nonneg (by linarith [hv.1])]; exact hv.1),
        hz₂ v (by rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.2]), add_zero]
    have h1 : ∀ a, a + 2 * δ ≤ v₀ → ∫ v in a..(a + 2 * δ), b₁ v + b₂ v ≤ 2 * δ := fun a _ => by
      refine (intervalIntegral.integral_mono_on (by linarith) (hI _ _) intervalIntegrable_const
        fun v _ => (show b₁ v + b₂ v ≤ 1 by linarith [hK0 v])).trans ?_
      simp
    have := h1 0 (by linarith)
    have := h1 (v₀ - 2 * δ) (by linarith)
    simp only [zero_add, sub_add_cancel] at *
    linarith
  have hB : 0 < ∫ v in (0 : ℝ)..v₀, K v := by
    refine intervalIntegral.integral_pos hv₀ hK.continuous.continuousOn (fun v _ => hK0 v)
      ⟨v₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [K]
    rw [hz₁ _ (by rw [abs_of_nonneg (by linarith)]; linarith),
      hz₂ _ (by rw [abs_of_nonpos (by linarith)]; linarith)]
    norm_num
  set m := (1 - ∫ v in (0 : ℝ)..v₀, F v) / ∫ v in (0 : ℝ)..v₀, K v
  have hm : 0 < m := div_pos (by linarith) hB
  set g : ℝ → ℝ := fun v => F v + m * K v
  have hg : ContDiff ℝ ∞ g := hF.add (contDiff_const.mul hK)
  have hgpos : ∀ v, 0 < g v := fun v => by
    simp only [g, F, K]
    by_cases h : |v| ≤ 4 * δ
    · rw [hsep v h]
      rcases (b₁.nonneg (x := v)).lt_or_eq with hb | hb
      · have hv : 0 < deriv p v := h₁ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          by_contra hlt
          rw [hz₁ v (by linarith)] at hb
          exact lt_irrefl _ hb)
        nlinarith [mul_pos hb hv, b₁.le_one (x := v)]
      · rw [← hb]
        linarith
    · rw [hz₁ v (by linarith)]
      rcases (b₂.nonneg (x := v)).lt_or_eq with hb | hb
      · have hv : 0 < deriv q v := h₂ (by
          rw [Metric.mem_ball, Real.dist_eq]
          by_contra hlt
          rw [hz₂ v (by linarith)] at hb
          exact lt_irrefl _ hb)
        nlinarith [mul_pos hb hv, b₂.le_one (x := v)]
      · rw [← hb]
        linarith
  set U : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hU : ∀ x, HasDerivAt U (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hU0 : U 0 = 0 := intervalIntegral.integral_same
  have hU1 : U v₀ = 1 := by
    simp only [U, g]
    have hI : IntervalIntegrable (fun v => m * K v) volume 0 v₀ :=
      (continuous_const.mul hK.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hF.continuous.intervalIntegrable _ _) hI,
      intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hB.ne']
    ring
  have hUeq : ∀ (r : ℝ → ℝ) (z : ℝ), ContDiff ℝ ∞ r → U z = r z →
      (∀ v, |v - z| ≤ δ → g v = deriv r v) → U =ᶠ[𝓝 z] r := fun r z hr hz he => by
    filter_upwards [Metric.closedBall_mem_nhds z hδ] with v hv
    refine (convex_closedBall z δ).is_const_of_fderivWithin_eq_zero (f := fun x => U x - r x)
      (fun x _ => ((hU x).differentiableAt.sub
        (hr.differentiable (by simp) x)).differentiableWithinAt) (fun x hx => ?_) hv
      (Metric.mem_closedBall_self hδ.le) |>.trans (sub_eq_zero.2 hz) |> sub_eq_zero.1
    have hd : HasDerivAt (fun x => U x - r x) 0 x :=
      ((hU x).sub (hr.differentiable (by simp) x).hasDerivAt).congr_deriv
        (sub_eq_zero.2 (he x (by simpa [Real.dist_eq] using hx)))
    have h := hd.hasFDerivAt.hasFDerivWithinAt (s := Metric.closedBall z δ)
    rw [h.fderivWithin (uniqueDiffOn_convex (convex_closedBall z δ)
      ⟨z, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds z hδ)⟩ x hx)]
    simp
  refine ⟨U, contDiff_infty_iff_deriv.2 ⟨fun x => (hU x).differentiableAt,
    by rw [show deriv U = g from funext fun x => (hU x).deriv]; exact hg⟩,
    fun v => (hU v).deriv.symm ▸ hgpos v, hUeq p 0 hp (hU0.trans hp0.symm) fun v hv => ?_,
    hUeq q v₀ hq (hU1.trans hq0.symm) fun v hv => ?_⟩
  · rw [sub_zero] at hv
    simp only [g, F, K, hone₁ v hv, hsep v (by linarith)]
    ring
  · simp only [g, F, K, hone₂ v hv, hsep' v (by linarith)]
    ring

/-- A framed curve on `[0, v₀]`, smooth around it, that starts straight in the prism over `β`,
ends as the leg `j` of the model and is in between as a leg of a piece is. -/
structure IsLegRun (β : ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (z ν : ℝ → ℝ × ℝ × ℝ) (v₀ : ℝ) :
    Prop where
  /-- The curve has a length. -/
  pos : 0 < v₀
  /-- Curve and framing are smooth around the interval. -/
  smooth : ∃ V : Set ℝ, IsOpen V ∧ Icc 0 v₀ ⊆ V ∧ ContDiffOn ℝ ∞ z V ∧ ContDiffOn ℝ ∞ ν V
  /-- It starts straight in the prism, framed by the front up to the velocity. -/
  start : ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p 0 = 0 ∧ 0 < deriv p 0 ∧ ∀ᶠ v in 𝓝[≥] (0 : ℝ),
    z v = prism β (portLine j (p v)) ∧ ∃ b > (0 : ℝ), ∃ c : ℝ, ν v = b • front 0 + c • deriv z v
  /-- It ends as the leg of the model, framed as it up to the velocity. -/
  finish : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ q v₀ = 1 ∧ 0 < deriv q v₀ ∧ ∀ᶠ v in 𝓝[≤] v₀,
    z v = leg j (q v) ∧ ∃ b > (0 : ℝ), ∃ c : ℝ, ν v = b • legFraming j (q v) + c • deriv z v
  /-- It stays in the open tetrahedron until its end. -/
  mem : ∀ v ∈ Ico 0 v₀, z v ∈ openTetrahedron
  /-- It stays in its quarter. -/
  quarter : ∀ v ∈ Icc 0 v₀, 0 < (legCoord j (z v)).1 ∧ 0 < (legCoord j (z v)).2.1
  /-- It approaches its face. -/
  approach : ∀ v ∈ Icc 0 v₀, deriv (fun x => (legCoord j (z x)).2.2) v < 0
  /-- Where it is seen on the square it is at the port or nearer to its face. -/
  beside : ∀ v ∈ Icc 0 v₀, ∀ q ∈ unitSquare, frontView (z v) = frontView (β q) →
    (v = 0 ∧ q = portPoint j) ∨
      ∀ q' ∈ unitSquare, (legCoord j (z v)).2.2 < (legCoord j (β q')).2.2
  /-- The framing never points against that at the face. -/
  framed : ∀ v ∈ Icc 0 v₀, ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (fun x => legCoord j (z x)) v,
      (1 - r) • fderiv ℝ (legCoord j) (z v) (ν v) + r • faceFraming j]
  /-- At the port the front is up. -/
  frontUp :
    outward (isUpper j) * det3 (deriv (fun x => legCoord j (z x)) 0) (sheet j)
      (0, 0, faceSide j / 4) < 0

variable {β : ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {z ν : ℝ → ℝ × ℝ × ℝ} {v₀ : ℝ}

/-- **A run is a leg of a piece**, at each point with the directions of the run. -/
theorem IsLegRun.exists_isPieceLeg (h : IsLegRun β j z ν v₀) :
    ∃ (γ f : ℝ → ℝ × ℝ × ℝ) (θ : ℝ → ℝ), IsPieceLeg β j γ f ∧
      (∀ u ∈ Ico (0 : ℝ) 1, θ u ∈ Ico 0 v₀ ∧ γ u = z (θ u) ∧
        (∃ μ > (0 : ℝ), deriv γ u = μ • deriv z (θ u)) ∧
        ∃ b > (0 : ℝ), ∃ c : ℝ, f u = b • ν (θ u) + c • deriv z (θ u)) ∧
      ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = v₀ := by
  have hv₀ := h.pos
  obtain ⟨V, hV, hIV, hzV, hνV⟩ := h.smooth
  obtain ⟨p, hp, hp0, hp', hps⟩ := h.start
  obtain ⟨q, hq, hq0, hq', hqf⟩ := h.finish
  obtain ⟨U, hU, hU', hUp, hUq⟩ := exists_progress hv₀ hp hq hp0 hp' hq0 hq'
  obtain ⟨θ, hθ, hθs⟩ := exists_leftInverse_of_deriv_pos hU hU'
  have hmono : StrictMono U := strictMono_of_deriv_pos hU'
  have hU0 : U 0 = 0 := hUp.self_of_nhds.trans hp0
  have hU1 : U v₀ = 1 := hUq.self_of_nhds.trans hq0
  -- the parameters and their images
  obtain ⟨η, hη, hηV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := v₀)).exists_thickening_subset_open
    hV hIV
  have hsubV : Ioo (-η) (v₀ + η) ⊆ V := fun x hx => hηV (Metric.mem_thickening_iff.2 (by
    rcases le_total x 0 with h0 | h0
    · exact ⟨0, left_mem_Icc.2 hv₀.le, by
        rw [Real.dist_eq, sub_zero, abs_of_nonpos h0]; linarith [hx.1]⟩
    rcases le_total x v₀ with h1 | h1
    · exact ⟨x, ⟨h0, h1⟩, by simpa using hη⟩
    · exact ⟨v₀, right_mem_Icc.2 hv₀.le, by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hx.2]⟩))
  set O := Ioo (U (-η)) (U (v₀ + η))
  have hsurj : ∀ u ∈ O, ∃ v ∈ Ioo (-η) (v₀ + η), U v = u := fun u hu => by
    obtain ⟨v, -, e⟩ := intermediate_value_Icc (by linarith : -η ≤ v₀ + η)
      hU.continuous.continuousOn (Ioo_subset_Icc_self hu)
    exact ⟨v, ⟨hmono.lt_iff_lt.1 (e ▸ hu.1), hmono.lt_iff_lt.1 (e ▸ hu.2)⟩, e⟩
  have hIO : Icc (0 : ℝ) 1 ⊆ O := fun u hu =>
    ⟨lt_of_lt_of_le (hU0 ▸ hmono (by linarith : -η < 0)) hu.1,
      lt_of_le_of_lt hu.2 (hU1 ▸ hmono (by linarith : v₀ < v₀ + η))⟩
  have hθO : ∀ u ∈ O, θ u ∈ V ∧ U (θ u) = u ∧ ContDiffAt ℝ ∞ θ u := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := hsurj u hu
    exact ⟨(hθ v).symm ▸ hsubV hv, by rw [hθ], hθs v⟩
  have hθI : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Icc 0 v₀ := fun u hu => by
    have e := (hθO u (hIO hu)).2.1
    exact ⟨hmono.le_iff_le.1 (by rw [hU0, e]; exact hu.1),
      hmono.le_iff_le.1 (by rw [hU1, e]; exact hu.2)⟩
  have hθ' : ∀ u ∈ O, 0 < deriv θ u := fun u hu => by
    obtain ⟨-, he, hd⟩ := hθO u hu
    have h1 := (hU.differentiable (by simp) (θ u)).hasDerivAt.comp u
      (hd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (U ∘ θ) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun x hx => (hθO x hx).2.1)
    exact pos_of_mul_pos_right ((h1.unique h2).symm ▸ zero_lt_one) (hU' _).le
  have hzd : ∀ v ∈ V, HasDerivAt z (deriv z v) v := fun v hv =>
    ((hzV.differentiableOn (by simp) v hv).differentiableAt (hV.mem_nhds hv)).hasDerivAt
  -- the curve run anew
  have hθc : ContDiffOn ℝ ∞ θ O := fun u hu => (hθO u hu).2.2.contDiffWithinAt
  obtain ⟨γ, hγ, hγe⟩ := Germs.exists_extension (f := z ∘ θ) isOpen_Ioo
    (hzV.comp hθc fun u hu => (hθO u hu).1) isCompact_Icc hIO
  have hγev : ∀ u ∈ Icc (0 : ℝ) 1, γ =ᶠ[𝓝 u] z ∘ θ := fun u hu =>
    Filter.Eventually.filter_mono (nhds_le_nhdsSet hu) hγe
  have hγd : ∀ u ∈ Icc (0 : ℝ) 1, deriv γ u = deriv θ u • deriv z (θ u) := fun u hu => by
    refine (((hzd _ (hθO u (hIO hu)).1).scomp u
      ((hθO u (hIO hu)).2.2.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
        (hγev u hu)).deriv
  -- the framing, prescribed near the ends
  obtain ⟨ε₁, hε₁, hs⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem hps (nhdsWithin_le_nhds hUp))
  obtain ⟨ε₂, hε₂, hf⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem hqf (nhdsWithin_le_nhds hUq))
  obtain ⟨w, hw, hw₁, hw₂, hw₃⟩ : ∃ w > 0, 2 * w ≤ min ε₁ (1 : ℝ) ∧ 2 * w ≤ ε₂ ∧ 4 * w < v₀ :=
    ⟨min (min ε₁ 1) (min ε₂ v₀) / 8, by positivity,
      by linarith [min_le_left (min ε₁ 1) (min ε₂ v₀), lt_min hε₁ (zero_lt_one (α := ℝ))],
      by linarith [min_le_right (min ε₁ 1) (min ε₂ v₀), min_le_left ε₂ v₀],
      by linarith [min_le_right (min ε₁ 1) (min ε₂ v₀), min_le_right ε₂ v₀]⟩
  let r₁ : ContDiffBump (0 : ℝ) := ⟨w, 2 * w, hw, by linarith⟩
  let r₂ : ContDiffBump v₀ := ⟨w, 2 * w, hw, by linarith⟩
  set F : ℝ → ℝ × ℝ × ℝ := fun u => r₁ (θ u) • front 0 + r₂ (θ u) • legFraming j u +
    (1 - r₁ (θ u) - r₂ (θ u)) • ν (θ u)
  have hFc : ContDiffOn ℝ ∞ F O := by
    refine (((r₁.contDiff.comp_contDiffOn hθc).smul contDiffOn_const).add
      ((r₂.contDiff.comp_contDiffOn hθc).smul (contDiff_legFraming j).contDiffOn)).add ?_
    exact ((contDiffOn_const.sub (r₁.contDiff.comp_contDiffOn hθc)).sub
      (r₂.contDiff.comp_contDiffOn hθc)).smul (hνV.comp hθc fun u hu => (hθO u hu).1)
  obtain ⟨f, hfc, hfe⟩ := Germs.exists_extension (f := F) isOpen_Ioo hFc isCompact_Icc hIO
  have hfev : ∀ u ∈ Icc (0 : ℝ) 1, f =ᶠ[𝓝 u] F := fun u hu =>
    Filter.Eventually.filter_mono (nhds_le_nhdsSet hu) hfe
  -- the framing at a point
  have hcomb : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ b > (0 : ℝ), ∃ c : ℝ, f u = b • ν (θ u) + c • deriv z (θ u) := fun u hu => by
    rw [(hfev u hu).self_of_nhds]
    have hv := hθI u hu
    have hUv := (hθO u (hIO hu)).2.1
    have h1 : ∀ {v}, |v| ≥ 2 * w → r₁ v = 0 := fun hv =>
      r₁.zero_of_le_dist (by simpa [Real.dist_eq] using hv)
    have h2 : ∀ {v}, |v - v₀| ≥ 2 * w → r₂ v = 0 := fun hv =>
      r₂.zero_of_le_dist (by simpa [Real.dist_eq] using hv)
    by_cases hn : θ u < 2 * w
    · obtain ⟨⟨-, b, hb, c, e⟩, -⟩ := hs ⟨show θ u ∈ Metric.ball 0 ε₁ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
        linarith [min_le_left ε₁ 1], hv.1⟩
      have hz := h2 (v := θ u) (by rw [abs_of_nonpos (by linarith)]; linarith)
      refine ⟨r₁ (θ u) / b + (1 - r₁ (θ u)), ?_, -(r₁ (θ u) / b * c), ?_⟩
      · rcases (r₁.le_one (x := θ u)).lt_or_eq with hlt | heq
        · linarith [div_nonneg (r₁.nonneg (x := θ u)) hb.le]
        · rw [heq]
          have := one_div_pos.2 hb
          linarith
      · simp only [F, hz, e]
        match_scalars <;> field_simp <;> ring
    · rw [not_lt] at hn
      have hz := h1 (v := θ u) (by rw [abs_of_nonneg hv.1]; exact hn)
      by_cases hn' : v₀ - 2 * w < θ u
      · obtain ⟨⟨-, b, hb, c, e⟩, eU⟩ := hf ⟨show θ u ∈ Metric.ball v₀ ε₂ by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hv.2])]
          linarith, hv.2⟩
        rw [show q (θ u) = u from eU.symm.trans hUv] at e
        refine ⟨r₂ (θ u) / b + (1 - r₂ (θ u)), ?_, -(r₂ (θ u) / b * c), ?_⟩
        · rcases (r₂.le_one (x := θ u)).lt_or_eq with hlt | heq
          · linarith [div_nonneg (r₂.nonneg (x := θ u)) hb.le]
          · rw [heq]
            have := one_div_pos.2 hb
            linarith
        · simp only [F, hz, e]
          match_scalars <;> field_simp <;> ring
      · refine ⟨1, one_pos, 0, ?_⟩
        rw [not_lt] at hn'
        simp [F, hz, h2 (v := θ u) (by rw [abs_of_nonpos (by linarith)]; linarith)]
  have hco : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun x => legCoord j (γ x)) u =
      deriv θ u • deriv (fun x => legCoord j (z x)) (θ u) := fun u hu => by
    rw [deriv_legCoord_comp j (hγ.differentiable (by simp) u), hγd u hu, map_smul,
      deriv_legCoord_comp j (hzd _ (hθO u (hIO hu)).1).differentiableAt]
  have hθ0 : θ 0 = 0 := by rw [← hU0, hθ, hU0]
  have hθ1 : θ 1 = v₀ := by rw [← hU1, hθ]
  refine ⟨γ, f, θ, ⟨hγ, hfc, ?_, ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu r hr => ?_, ?_⟩, fun u hu => ?_, hθc.continuousOn.mono hIO,
    fun u hu u' hu' hlt => hmono.lt_iff_lt.1 ?_, hθ0, hθ1⟩
  · -- near the port
    have h0 : Tendsto θ (𝓝 0) (𝓝 0) := by
      simpa [hθ0] using (hθO 0 (hIO ⟨le_rfl, zero_le_one⟩)).2.2.continuousAt.tendsto
    filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGE zero_lt_one,
      nhdsWithin_le_nhds (h0 (Metric.ball_mem_nhds 0 hw))] with u hu hu1 hθu
    have hv := hθI u hu1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1] at hθu
    obtain ⟨⟨e, -⟩, eU⟩ := hs ⟨show θ u ∈ Metric.ball 0 ε₁ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [min_le_left ε₁ 1], hv.1⟩
    rw [(hγev u hu1).self_of_nhds, (hfev u hu1).self_of_nhds]
    refine ⟨?_, ?_⟩
    · rw [comp_apply, e]
      exact congrArg _ (congrArg _ (eU.symm.trans (hθO u (hIO hu1)).2.1))
    · simp only [F, r₁.one_of_mem_closedBall (x := θ u) (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact hθu.le),
        r₂.zero_of_le_dist (x := θ u) (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; show 2 * w ≤ _; linarith)]
      simp
  · -- near the face
    have h1 : Tendsto θ (𝓝 1) (𝓝 v₀) := by
      simpa [hθ1] using (hθO 1 (hIO ⟨zero_le_one, le_rfl⟩)).2.2.continuousAt.tendsto
    filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsLE zero_lt_one,
      nhdsWithin_le_nhds (h1 (Metric.ball_mem_nhds v₀ hw))] with u hu hu1 hθu
    have hv := hθI u hu1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hv.2])] at hθu
    obtain ⟨⟨e, -⟩, eU⟩ := hf ⟨show θ u ∈ Metric.ball v₀ ε₂ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hv.2])]
      linarith, hv.2⟩
    rw [(hγev u hu1).self_of_nhds, (hfev u hu1).self_of_nhds]
    refine ⟨?_, ?_⟩
    · rw [comp_apply, e]
      exact congrArg _ (eU.symm.trans (hθO u (hIO hu1)).2.1)
    · simp only [F, r₁.zero_of_le_dist (x := θ u) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; show 2 * w ≤ _; linarith),
        r₂.one_of_mem_closedBall (x := θ u) (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith [hv.2])]
          show _ ≤ w
          linarith)]
      simp
  · have hu' := Ico_subset_Icc_self hu
    rw [(hγev u hu').self_of_nhds]
    refine h.mem _ ⟨(hθI u hu').1, hmono.lt_iff_lt.1 ?_⟩
    rw [(hθO u (hIO hu')).2.1, hU1]
    exact hu.2
  · rw [(hγev u hu).self_of_nhds]
    exact h.quarter _ (hθI u hu)
  · rw [show (fun v => (legCoord j (γ v)).2.2) = (fun x => (legCoord j x).2.2) ∘ γ from rfl,
      ((hγev u hu).fun_comp fun x => (legCoord j x).2.2).deriv_eq]
    have hd : HasDerivAt (fun x => (legCoord j (z x)).2.2)
        (deriv (fun x => (legCoord j (z x)).2.2) (θ u)) (θ u) :=
      (((contDiff_legCoord j).snd.snd.differentiable (by simp) _).comp _
        (hzd _ (hθO u (hIO hu)).1).differentiableAt).hasDerivAt
    rw [show deriv ((fun x => (legCoord j x).2.2) ∘ (z ∘ θ)) u = _ from
      (hd.comp u ((hθO u (hIO hu)).2.2.differentiableAt (by simp)).hasDerivAt).deriv]
    exact mul_neg_of_neg_of_pos (h.approach _ (hθI u hu)) (hθ' u (hIO hu))
  · intro q' hq'' he
    rw [(hγev u hu).self_of_nhds, comp_apply] at he ⊢
    refine (h.beside _ (hθI u hu) q' hq'' he).imp_left (And.imp_left fun e => ?_)
    rw [← (hθO u (hIO hu)).2.1, e, hU0]
  · rw [hco u hu]
    obtain ⟨b, hb, c, e⟩ := hcomb u hu
    rw [(hγev u hu).self_of_nhds, comp_apply, e, map_add, map_smul, map_smul,
      show fderiv ℝ (legCoord j) (z (θ u)) (deriv z (θ u)) =
        deriv (fun x => legCoord j (z x)) (θ u) by
        rw [deriv_legCoord_comp j (hzd _ (hθO u (hIO hu)).1).differentiableAt,
          (hasFDerivAt_legCoord j _).fderiv]; rfl]
    set δ' := deriv (fun x => legCoord j (z x)) (θ u)
    set n := fderiv ℝ (legCoord j) (z (θ u)) (ν (θ u))
    have hpos : 0 < (1 - r) * b + r := by
      rcases hr.1.lt_or_eq with h0 | h0
      · linarith [mul_nonneg (sub_nonneg.2 hr.2) hb.le]
      · rw [← h0]
        linarith
    have hr' : r / ((1 - r) * b + r) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hpos.le,
      (div_le_one hpos).2 (by linarith [mul_nonneg (sub_nonneg.2 hr.2) hb.le])⟩
    have hli := h.framed _ (hθI u hu) _ hr'
    have key := (LinearIndependent.pair_iff.1 hli)
    refine LinearIndependent.pair_iff.2 fun s t e' => ?_
    obtain ⟨h1, h2⟩ := key (s * deriv θ u + t * (1 - r) * c) (t * ((1 - r) * b + r)) (by
      rw [← e']
      match_scalars <;> field_simp
      ring)
    have ht : t = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
    subst ht
    simp only [zero_mul, add_zero] at h1
    exact ⟨(mul_eq_zero.1 h1).resolve_right (hθ' u (hIO hu)).ne', rfl⟩
  · rw [hco 0 ⟨le_rfl, zero_le_one⟩, hθ0]
    have h3 := mul_neg_of_pos_of_neg (hθ' 0 (hIO ⟨le_rfl, zero_le_one⟩)) h.frontUp
    refine lt_of_eq_of_lt ?_ h3
    simp [det3]
    ring
  · have hu' := Ico_subset_Icc_self hu
    refine ⟨⟨(hθI u hu').1, hmono.lt_iff_lt.1 ?_⟩, (hγev u hu').self_of_nhds,
      ⟨_, hθ' u (hIO hu'), hγd u hu'⟩, hcomb u hu'⟩
    rw [(hθO u (hIO hu')).2.1, hU1]
    exact hu.2
  · rw [(hθO u (hIO hu)).2.1, (hθO u' (hIO hu')).2.1]
    exact hlt

end FieldTheoryResults.Orbifold.Rigidity

end
