/-
Shears of the plane which straighten transversal arcs near a few points.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Shear
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SlabLift
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# Straightening arcs by shears

A curve of the plane which leaves a horizontal line transversally is near its start a graph over
the height.  A diffeomorphism of the plane which keeps the heights and moves only points near
given ones carries finitely many such graphs near their heights to given ones.

## Main results

* `DefectTQFT.Plane.exists_graph`: transversal curves are graphs.
* `DefectTQFT.Plane.exists_shear`: the shear.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Plane

open FRS (heightCutoff contDiff_heightCutoff heightCutoff_of_abs_le heightCutoff_of_le_abs)

/-- The values of the cut-off lie in the unit interval. -/
theorem heightCutoff_mem (a b t : ℝ) : heightCutoff a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The derivative of a cut-off is bounded. -/
theorem exists_bound_deriv_heightCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ M, ∀ t, |deriv (heightCutoff a b) t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    ((contDiff_heightCutoff a b).continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-b) b
  · exact (hM t ht).trans (le_max_left _ _)
  · have hb : b < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
      · exact lt_of_lt_of_le h (le_abs_self t)
    have hev : heightCutoff a b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds hb)] with u hu
      exact heightCutoff_of_le_abs ha.le hab hu.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- **A curve leaving a height transversally is a graph over the height** near its start. -/
theorem exists_graph {f : ℝ → ℝ × ℝ} {σ : ℝ} (hσ : 0 < σ) (hf : ContDiffOn ℝ ∞ f (Icc 0 σ))
    (hd : (derivWithin f (Icc 0 σ) 0).2 ≠ 0) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c (f 0).2 = (f 0).1 ∧
      ∃ η ∈ Ioc 0 σ, ∀ s ∈ Icc 0 η, (f s).1 = c (f s).2 := by
  obtain ⟨g₁, hg₁, e₁⟩ := Skein.KRel.exists_contDiff_extension_Icc hσ
    (f := fun s => (f s).1) (contDiff_fst.comp_contDiffOn hf)
  obtain ⟨g₂, hg₂, e₂⟩ := Skein.KRel.exists_contDiff_extension_Icc hσ
    (f := fun s => (f s).2) (contDiff_snd.comp_contDiffOn hf)
  have h0 : (0 : ℝ) ∈ Icc 0 σ := left_mem_Icc.2 hσ.le
  have hne : deriv g₂ 0 ≠ 0 := by
    have h1 : HasDerivWithinAt (fun s => (f s).2) (derivWithin f (Icc 0 σ) 0).2 (Icc 0 σ) 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        ((hf.differentiableOn (by simp) 0 h0).hasDerivWithinAt)
    have h2 : HasDerivWithinAt (fun s => (f s).2) (deriv g₂ 0) (Icc 0 σ) 0 :=
      (((hg₂.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt).congr
        (fun s hs => (e₂ s hs).symm) (e₂ 0 h0).symm
    rwa [(uniqueDiffOn_Icc hσ 0 h0).eq_deriv _ h2 h1]
  obtain ⟨Γ, hΓ0, -, hΓg, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (isOpen_univ (X := ℝ)) (mem_univ (0 : ℝ)) hg₂.contDiffOn
    (A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne))
    ((hg₂.differentiable (by simp) 0).hasDerivAt.hasFDerivAt_equiv hne)
  set y₀ := (f 0).2 with hy₀
  have hy : g₂ 0 = y₀ := e₂ 0 h0
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 Γ.open_target y₀ (hy ▸ hΓg 0 ▸ Γ.map_source hΓ0)
  set χ : ℝ → ℝ := fun y => heightCutoff (r / 4) (r / 2) (y - y₀)
  have hχ : ContDiff ℝ ∞ χ := (contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)
  set c : ℝ → ℝ := fun y => (f 0).1 + χ y * (g₁ (Γ.symm y) - (f 0).1)
  refine ⟨c, contDiff_iff_contDiffAt.2 fun y => ?_, ?_, ?_⟩
  · by_cases hyr : y ∈ Metric.ball y₀ r
    · exact contDiffAt_const.add (hχ.contDiffAt.mul ((hg₁.contDiffAt.comp y
        (hΓ'.contDiffAt (Γ.open_target.mem_nhds (hrT hyr)))).sub contDiffAt_const))
    · have hev : c =ᶠ[𝓝 y] fun _ => (f 0).1 := by
        have hlt : r / 2 < |y - y₀| := by
          rw [Metric.mem_ball, Real.dist_eq, not_lt] at hyr
          linarith
        filter_upwards [((continuous_id.sub continuous_const).abs.tendsto y).eventually
          (lt_mem_nhds hlt)] with u hu
        simp only [c, χ]
        rw [heightCutoff_of_le_abs (by linarith) (by linarith) (show r / 2 ≤ |u - y₀| from hu.le),
          zero_mul, add_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have e0 : Γ.symm y₀ = 0 := by rw [← hy, ← hΓg 0, Γ.left_inv hΓ0]
    simp only [c]
    rw [e0, e₁ 0 h0, sub_self, mul_zero, add_zero]
  · have hev : ∀ᶠ s in 𝓝[Icc 0 σ] (0 : ℝ), s ∈ Γ.source ∧ |g₂ s - y₀| < r / 4 := by
      refine nhdsWithin_le_nhds ((Γ.open_source.eventually_mem hΓ0).and ?_)
      have : Tendsto (fun s => |g₂ s - y₀|) (𝓝 0) (𝓝 0) := by
        simpa [hy] using ((hg₂.continuous.sub (continuous_const (y := y₀))).abs.tendsto (0 : ℝ))
      exact this.eventually (gt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ε / 2) σ, ⟨lt_min (half_pos hε) hσ, min_le_right _ _⟩, fun s hs => ?_⟩
    have hsσ : s ∈ Icc 0 σ := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    obtain ⟨hsrc, hlt⟩ := hεs ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (ε / 2) σ], hsσ⟩
    have hfs : (f s).2 = Γ s := by rw [hΓg, e₂ s hsσ]
    have hone : χ (f s).2 = 1 := heightCutoff_of_abs_le (by linarith) (by linarith)
      (by rw [← e₂ s hsσ]; exact hlt.le)
    simp only [c]
    rw [hone, hfs, Γ.left_inv hsrc, e₁ s hsσ]
    ring

/-- Two points at distinct places keep a distance. -/
theorem exists_separation {ι : Type*} [Finite ι] (e : ι → ℝ) :
    ∃ d > 0, ∀ i j, e i ≠ e j → d ≤ |e i - e j| := by
  classical
  cases nonempty_fintype ι
  set S := (Finset.univ (α := ι × ι)).filter fun p => e p.1 ≠ e p.2
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨1, one_pos, fun i j h => absurd (show (i, j) ∈ S by simp [S, h]) (by simp [hS])⟩
  · exact ⟨S.inf' hS fun p => |e p.1 - e p.2|,
      (Finset.lt_inf'_iff hS).2 fun p hp => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2),
      fun i j h => Finset.inf'_le (f := fun p : ι × ι => |e p.1 - e p.2|)
        (b := (i, j)) (by simp [S, h])⟩

/-- **Shears carry graphs to graphs.**  The graphs of `c i` and `l i` cross the height `e i` at
the place `x i`, and places of one height are at least `2 ρ` apart: a diffeomorphism of the plane,
the identity off the strips of half width `ρ` at the places, keeps all heights and carries the one
graph to the other near that height. -/
theorem exists_shear {ι : Type*} [Finite ι] {e x : ι → ℝ} {c l : ι → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hce : ∀ i, c i (e i) = x i)
    (hle : ∀ i, l i (e i) = x i) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j, i ≠ j → e i = e j → 2 * ρ ≤ |x i - x j|) :
    ∃ H H' : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H' ∧ LeftInverse H' H ∧
      RightInverse H' H ∧ (∀ p, (H p).2 = p.2) ∧ (∀ b, StrictMono fun a => (H (a, b)).1) ∧
      (∀ p : ℝ × ℝ, (∀ i, c i p.2 = l i p.2 ∨ ρ ≤ |p.1 - x i|) → H p = p) ∧
      ∃ η > 0, ∀ i, ∀ b, |b - e i| < η → H (c i b, b) = (l i b, b) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨d, hd, hdsep⟩ := exists_separation e
  set χ : ℝ → ℝ := heightCutoff (ρ / 2) ρ
  obtain ⟨M, hM⟩ := exists_bound_deriv_heightCutoff (half_pos hρ) (half_lt_self hρ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set N : ℝ := (Fintype.card ι : ℝ) + 1
  -- the height of the strips
  obtain ⟨η, hη, hηd, hsmall⟩ : ∃ η > 0, η * 3 ≤ d ∧ ∀ i b, |b - e i| ≤ 2 * η →
      |l i b - c i b| ≤ 1 / (2 * N * (M + 1)) ∧ |c i b - x i| ≤ ρ / 2 := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i b, |b - e i| ≤ 2 * η →
        |l i b - c i b| ≤ 1 / (2 * N * (M + 1)) ∧ |c i b - x i| ≤ ρ / 2 := by
      refine eventually_all.2 fun i => ?_
      have h1 : ∀ᶠ b in 𝓝 (e i), |l i b - c i b| ≤ 1 / (2 * N * (M + 1)) := by
        have : Tendsto (fun b => |l i b - c i b|) (𝓝 (e i)) (𝓝 0) := by
          simpa [hce i, hle i] using
            (((hl i).continuous.sub (hc i).continuous).abs.tendsto (e i))
        exact this.eventually (ge_mem_nhds (by positivity))
      have h2 : ∀ᶠ b in 𝓝 (e i), |c i b - x i| ≤ ρ / 2 := by
        have : Tendsto (fun b => |c i b - x i|) (𝓝 (e i)) (𝓝 0) := by
          simpa [hce i] using
            (((hc i).continuous.sub (continuous_const (y := x i))).abs.tendsto (e i))
        exact this.eventually (ge_mem_nhds (half_pos hρ))
      obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by linarith)] with η hη b hb
      exact hεs (show dist b (e i) < ε from lt_of_le_of_lt hb (by linarith [hη.2]))
    obtain ⟨η, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < d / 3 by linarith))).exists
    exact ⟨η, h2.1, by linarith [h2.2], h1⟩
  set om : ι → ℝ → ℝ := fun i b => heightCutoff η (2 * η) (b - e i) * (l i b - c i b) with hom
  set δ : ℝ × ℝ → ℝ := fun p => ∑ i, χ (p.1 - x i) * om i p.2 with hδdef
  have homs : ∀ i, ContDiff ℝ ∞ (om i) := fun i =>
    ((contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)).mul ((hl i).sub (hc i))
  have hδ : ContDiff ℝ ∞ δ := ContDiff.sum fun i _ =>
    ((contDiff_heightCutoff _ _).comp (contDiff_fst.sub contDiff_const)).mul
      ((homs i).comp contDiff_snd)
  have homb : ∀ i b, |om i b| ≤ 1 / (2 * N * (M + 1)) := by
    intro i b
    by_cases hb : |b - e i| ≤ 2 * η
    · rw [hom, abs_mul, abs_of_nonneg (heightCutoff_mem _ _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (heightCutoff_mem _ _ _).2).trans
        (hsmall i b hb).1
    · rw [hom]
      simp only
      rw [heightCutoff_of_le_abs hη.le (by linarith) (not_le.1 hb).le, zero_mul, abs_zero]
      positivity
  -- the derivative along the heights is small
  have hmono : ∀ u y, -1 < deriv (fun u : ℝ => δ (u, y)) u := by
    intro u y
    have h1 : HasDerivAt (fun u : ℝ => δ (u, y)) (∑ i, deriv χ (u - x i) * om i y) u := by
      show HasDerivAt (fun u : ℝ => ∑ i, χ (u - x i) * om i y) _ _
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ _
      have hd' : HasDerivAt χ (deriv χ (u - x i)) (u - x i) :=
        ((contDiff_heightCutoff _ _).differentiable (by simp) _).hasDerivAt
      exact HasDerivAt.comp_sub_const u (x i) hd'
    have h2 : |∑ i, deriv χ (u - x i) * om i y| ≤ 1 / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |deriv χ (u - x i) * om i y| ≤ ∑ _i : ι, M * (1 / (2 * N * (M + 1))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hM _) (homb i _) (abs_nonneg _) hM0
        _ = (Fintype.card ι : ℝ) * M / (2 * N * (M + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            ring
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]
            have : (Fintype.card ι : ℝ) * M ≤ N * (M + 1) :=
              mul_le_mul (by simp [N]) (by linarith) hM0 (by positivity)
            linarith
    rw [h1.deriv]
    linarith [(abs_le.1 h2).1]
  have hzero : ∀ p : ℝ × ℝ, (∀ i, om i p.2 = 0 ∨ ρ ≤ |p.1 - x i|) → δ p = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => by
      rcases hp i with h | h
      · rw [h, mul_zero]
      · rw [show χ (p.1 - x i) = 0 from
          heightCutoff_of_le_abs (half_pos hρ).le (half_lt_self hρ) h, zero_mul]
  obtain ⟨S, hS, hSout⟩ : ∃ S : Set (ℝ × ℝ), IsCompact S ∧ ∀ p ∉ S, δ p = 0 := by
    refine ⟨⋃ i, Icc (x i - ρ) (x i + ρ) ×ˢ Icc (e i - 2 * η) (e i + 2 * η),
      isCompact_iUnion fun i => isCompact_Icc.prod isCompact_Icc, fun p hp => hzero p fun i => ?_⟩
    have hi := fun h => hp (mem_iUnion.2 ⟨i, h⟩)
    by_cases h1 : p.1 ∈ Icc (x i - ρ) (x i + ρ)
    · have h2 : p.2 ∉ Icc (e i - 2 * η) (e i + 2 * η) := fun h2 => hi ⟨h1, h2⟩
      refine Or.inl ?_
      simp only [hom]
      rw [heightCutoff_of_le_abs hη.le (by linarith) ?_, zero_mul]
      rw [mem_Icc, not_and_or, not_le, not_le] at h2
      rcases h2 with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    · refine Or.inr ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at h1
      rcases h1 with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨ψ, -, hψ, hψm⟩ := FRS.exists_shearX hδ hS hSout hmono
  have hH : ∀ p, ψ.toFun 1 p = (p.1 + δ p, p.2) := fun p => by
    rw [hψ]
    simp [Real.smoothTransition.one_of_one_le le_rfl]
  refine ⟨ψ.toFun 1, ψ.invFun 1, (ψ.contMDiff 1).contDiff, (ψ.contMDiff_inv 1).contDiff,
    ψ.left_inv 1, ψ.right_inv 1, fun p => by rw [hH],
    fun b => by simpa [hH, Real.smoothTransition.one_of_one_le le_rfl] using hψm 1 b,
    fun p hp => ?_, η, hη, fun i b hb => ?_⟩
  · rw [hH, hzero p fun i => (hp i).imp_left fun h => by simp [hom, h], add_zero]
  · rw [hH]
    refine Prod.ext ?_ rfl
    show c i b + δ (c i b, b) = l i b
    have hbi : |b - e i| ≤ 2 * η := by linarith
    rw [hδdef]
    simp only
    rw [Finset.sum_eq_single i ?_ (by simp)]
    · rw [show χ (c i b - x i) = 1 from heightCutoff_of_abs_le (half_pos hρ).le
        (half_lt_self hρ) (hsmall i b hbi).2, hom]
      simp only
      rw [heightCutoff_of_abs_le hη.le (by linarith) hb.le]
      ring
    · intro j _ hji
      by_cases he : e j = e i
      · have h2 := hsep j i hji he
        have h3 : ρ ≤ |c i b - x j| := by
          have := abs_sub_le (x j) (c i b) (x i)
          rw [abs_sub_comm (x j) (c i b)] at this
          linarith [(hsmall i b hbi).2]
        rw [show χ (c i b - x j) = 0 from
          heightCutoff_of_le_abs (half_pos hρ).le (half_lt_self hρ) h3, zero_mul]
      · have h2 := hdsep j i he
        have h3 : 2 * η ≤ |b - e j| := by
          have := abs_sub_le (e j) b (e i)
          rw [abs_sub_comm (e j) b] at this
          linarith
        simp only [hom]
        rw [heightCutoff_of_le_abs hη.le (by linarith) h3, zero_mul, mul_zero]

end DefectTQFT.Plane

end
