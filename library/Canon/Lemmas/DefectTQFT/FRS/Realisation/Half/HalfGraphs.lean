/-
The arcs across the rim of a half disc as graphs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfCoord

/-!
# Arcs across the rim of a half disc

A closed set of the plane crosses a half circle about a point of the line in finitely many points
and is, near the ends of the half circle, only the line.  In the coordinates of the half disc it
keeps away from the gap, and near the rim it consists of finitely many graphs over the height.

## Main results

* `DefectTQFT.FRS.exists_halfGraphs`: the graphs.
-/

open Set Filter Metric Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir)

variable {c : Plane} {r σ : ℝ}

/-- The coordinates of the fractional linear map with the gap on the line: the first one. -/
theorem discMap_half_zero (hσ : σ ^ 2 = 1) (w : ℝ × ℝ) :
    (discMap c r (σ * (Real.pi / 2)) σ w - c) 0 = -(2 * r * w.1 / discDenom w) := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> rw [discMap_zero] <;> simp [neg_mul] <;> ring

/-- The gap is on the line and on the circle. -/
theorem gap_mem (hc : c 0 = 0) (hr : 0 ≤ r) (hσ : σ ^ 2 = 1) :
    (c + r • dir (σ * (Real.pi / 2))) 0 = 0 ∧ c + r • dir (σ * (Real.pi / 2)) ∈ sphere c r := by
  refine ⟨?_, by simp [norm_smul, abs_of_nonneg hr]⟩
  rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp [hc, neg_mul]

/-- A point of the open upper half disc has coordinates `(v, t)`, `v < 0` and `t ≤ 0`. -/
theorem exists_halfMap_eq_of_upper (hc : c 0 = 0) (hr : 0 < r) (hσ : σ ^ 2 = 1) {z : Plane}
    (hz : dist z c ≤ r) (hz0 : 0 < z 0) :
    ∃ w : ℝ × ℝ, w.1 < 0 ∧ w.2 ≤ 0 ∧ (w.2 = 0 ↔ dist z c = r) ∧
      discMap c r (σ * (Real.pi / 2)) σ w = z := by
  have hne : z ≠ c + r • dir (σ * (Real.pi / 2)) := fun e =>
    hz0.ne' (e ▸ (gap_mem hc hr.le hσ).1)
  set w := discInv c r (σ * (Real.pi / 2)) σ z with hw
  have hM : discMap c r (σ * (Real.pi / 2)) σ w = z := discMap_discInv hr.ne' hσ hne
  have h2 : w.2 ≤ 0 := discInv_nonpos hr hz
  obtain ⟨-, hlt, heq⟩ := dist_discMap_le (c := c) (φ := σ * (Real.pi / 2)) hr hσ h2
  rw [hM] at hlt heq
  refine ⟨w, ?_, h2, ⟨heq, fun e => h2.eq_or_lt.resolve_right fun h => (hlt h).ne e⟩, hM⟩
  have h0 := discMap_half_zero (c := c) (r := r) hσ w
  rw [hM] at h0
  have hD := discDenom_pos (h2.trans_lt one_pos)
  have h1 : z 0 = -(2 * r * w.1 / discDenom w) := by
    rw [← h0]
    simp [hc]
  by_contra hge
  have : 0 ≤ 2 * r * w.1 / discDenom w :=
    div_nonneg (mul_nonneg (by linarith) (not_lt.1 hge)) hD.le
  linarith

/-- **The arcs across the half circle as graphs over the height**, and a bound away from the
gap. -/
theorem exists_halfGraphs {G : Set Plane} (hG : IsClosed G) (hc : c 0 = 0) (hr : 0 < r)
    (hσ : σ ^ 2 = 1) (hfin : (G ∩ sphere c r ∩ {z | 0 < z 0}).Finite)
    (hcross : ∀ p ∈ G ∩ sphere c r ∩ {z | 0 < z 0}, ∃ γ : ℝ → Plane, γ 0 = p ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧ 0 < ⟪deriv γ 0, p - c⟫ ∧
      ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z)
    (hends : ∀ e ∈ sphere c r, e 0 = 0 → ∀ᶠ z in 𝓝 e, 0 ≤ z 0 → z ∈ G → z 0 = 0) (B : ℝ) :
    ∃ (L : ℝ) (n : ℕ) (b : Fin n → ℝ) (h : Fin n → ℝ → ℝ) (δ : ℝ),
      0 < L ∧ B ≤ L ∧ StrictMono b ∧ (∀ i, b i < 0 ∧ -L ≤ b i) ∧
      (∀ i, ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (h i) t) ∧ (∀ i, h i 0 = b i) ∧ 0 < δ ∧
      (∀ v t, v < 0 → t < 1 →
        discMap c r (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * v, t) ∈ G →
          1 - t ≤ L ∧ -v * (1 - t) ^ 2 ≤ L) ∧
      ∀ v t, v < 0 → |t| < δ →
        (discMap c r (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * v, t) ∈ G ↔ ∃ i, v = h i t) := by
  classical
  set φ := σ * (Real.pi / 2) with hφ
  set M := discMap c r φ σ with hMdef
  have hr0 := hr.ne'
  have hM0 : ∀ w : ℝ × ℝ, w.2 < 1 → w.1 < 0 → 0 < M w 0 := fun w h2 h1 => by
    have h := discMap_half_zero (c := c) (r := r) hσ w
    have : 0 < -(2 * r * w.1 / discDenom w) :=
      neg_pos.2 (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) h1) (discDenom_pos h2))
    rw [← h] at this
    simpa [hc] using this
  obtain ⟨η, hη, hgap⟩ := Metric.mem_nhds_iff.1
    (hends _ (gap_mem hc hr.le hσ).2 (gap_mem hc hr.le hσ).1)
  set L₀ := max (max (2 * r / η) B) 1 with hL₀
  have hL₀1 : 1 ≤ L₀ := le_max_right _ _
  have hbound : ∀ w : ℝ × ℝ, w.2 < 1 → w.1 < 0 → M w ∈ G → -w.1 ≤ L₀ ∧ 1 - w.2 ≤ L₀ := by
    intro w hw hw1 hwG
    have hD := discDenom_pos hw
    have h1 : η ≤ dist (M w) (c + r • dir φ) := le_of_not_gt fun h =>
      (hM0 w hw hw1).ne' (hgap h (hM0 w hw hw1).le hwG)
    have h2 : η ^ 2 * discDenom w ≤ 4 * r ^ 2 := by
      have h := pow_le_pow_left₀ hη.le h1 2
      rw [hMdef, dist_sq_discMap_gap hσ hw, ← mul_div_assoc, le_div_iff₀ hD] at h
      linarith
    have h3 : discDenom w ≤ L₀ ^ 2 := by
      have h4 : discDenom w ≤ (2 * r / η) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        linarith
      exact h4.trans (pow_le_pow_left₀ (by positivity)
        ((le_max_left _ _).trans (le_max_left _ _)) 2)
    rw [discDenom] at h3
    constructor <;> nlinarith [sq_nonneg (w.2 - 1), sq_nonneg w.1]
  -- the places on the rim
  set A := hfin.toFinset.image fun z => (discInv c r φ σ z).1 with hA
  set b := A.orderEmbOfFin rfl with hb
  have hrim : ∀ y : ℝ, dist (M (y, 0)) c = r := fun y =>
    (dist_discMap_le (c := c) (φ := φ) hr hσ (w := (y, (0 : ℝ))) le_rfl).2.2 rfl
  have hrange : ∀ y, y ∈ range b ↔ y < 0 ∧ M (y, 0) ∈ G := fun y => by
    rw [show range b = A from A.range_orderEmbOfFin rfl, hA, Finset.coe_image, hfin.coe_toFinset]
    constructor
    · rintro ⟨z, ⟨⟨hzG, hzs⟩, hz0⟩, rfl⟩
      obtain ⟨⟨y', t'⟩, hw1, -, hw3, hw⟩ :=
        exists_halfMap_eq_of_upper hc hr hσ (mem_sphere.1 hzs).le hz0
      obtain rfl : t' = 0 := hw3.2 (mem_sphere.1 hzs)
      have e : (discInv c r φ σ z).1 = y' := by
        rw [← hw, ← hφ, discInv_discMap hr0 hσ (w := (y', 0)) one_pos]
      show (discInv c r φ σ z).1 < 0 ∧ M ((discInv c r φ σ z).1, 0) ∈ G
      rw [e]
      exact ⟨hw1, by rw [hMdef, hφ, hw]; exact hzG⟩
    · rintro ⟨hy, hyG⟩
      exact ⟨M (y, 0), ⟨⟨hyG, mem_sphere.2 (hrim y)⟩, hM0 (y, 0) one_pos hy⟩,
        congrArg Prod.fst (discInv_discMap (w := (y, (0 : ℝ))) hr0 hσ one_pos)⟩
  have hbi : ∀ i, b i < 0 ∧ M (b i, 0) ∈ G := fun i => (hrange _).1 ⟨i, rfl⟩
  -- the graphs
  have hgraph : ∀ i, ∃ h : ℝ → ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ h t) ∧ h 0 = b i ∧
      ∀ᶠ w in 𝓝 (b i, (0 : ℝ)), M w ∈ G ↔ w.1 = h w.2 := fun i => by
    obtain ⟨γ, hγ0, hγ, hout, η₀, hη₀, hloc⟩ := hcross _
      ⟨⟨(hbi i).2, mem_sphere.2 (hrim _)⟩, hM0 (b i, 0) one_pos (hbi i).1⟩
    exact exists_graph_of_crossing hr0 hσ hγ hγ0 (hγ0 ▸ hout) hη₀ (hγ0 ▸ hloc)
  choose h hh hh0 hhG using hgraph
  have hcover : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-L₀) 0, y < 0 → M (y, t) ∈ G →
      ∃ i, y = h i t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hMc : ContinuousAt (fun z : ℝ × ℝ => M (z.2, z.1)) (0, y) :=
      ContinuousAt.comp (g := M) (discMap_area hr0 (w := (y, 0)) one_pos).1.continuousAt
        continuous_swap.continuousAt
    rcases eq_or_lt_of_le hy.2 with rfl | hy0
    · have he : M (0, 0) 0 = 0 := by
        have := discMap_half_zero (c := c) (r := r) hσ ((0 : ℝ), (0 : ℝ))
        simpa [hc] using this
      filter_upwards [hMc.preimage_mem_nhds (hends _ (mem_sphere.2 (hrim 0)) he),
        continuousAt_fst.eventually_lt continuousAt_const
          (show ((0 : ℝ), (0 : ℝ)).1 < 1 from one_pos)] with z hz hz1 hz2 hzG
      exact absurd (hz (hM0 (z.2, z.1) hz1 hz2).le hzG) (hM0 (z.2, z.1) hz1 hz2).ne'
    by_cases hyb : y ∈ range b
    · obtain ⟨i, rfl⟩ := hyb
      have := (continuous_swap.tendsto ((0 : ℝ), b i)).eventually (hhG i)
      exact this.mono fun z hz _ hzG => ⟨i, hz.1 hzG⟩
    · filter_upwards [hMc.preimage_mem_nhds
        (hG.isOpen_compl.mem_nhds fun hyG => hyb ((hrange y).2 ⟨hy0, hyG⟩))] with z hz _ hzG
      exact absurd hzG hz
  have harcs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, M (h i t, t) ∈ G ∧ h i t < 0 := by
    refine eventually_all.2 fun i => ?_
    have hc' : ContinuousAt (fun t => (h i t, t)) 0 :=
      (hh i).self_of_nhds.continuousAt.prodMk continuousAt_id
    have := hc'.tendsto.eventually (hh0 i ▸ hhG i)
    exact (this.mono fun t ht => ht.2 rfl).and
      ((hh i).self_of_nhds.continuousAt.eventually_lt continuousAt_const (hh0 i ▸ (hbi i).1))
  obtain ⟨δ, hδ, hband⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcover.and harcs).and ((continuousAt_id.eventually_lt continuousAt_const
      (show (0 : ℝ) < 1 from one_pos))))
  have hflat : ∀ v t : ℝ, t < 1 → ((1 - t) ^ 2 * v < 0 ↔ v < 0) := fun v t ht =>
    ⟨fun h => neg_of_mul_neg_right h (sq_nonneg _),
      fun h => mul_neg_of_pos_of_neg (by nlinarith) h⟩
  refine ⟨L₀, A.card, b, fun i t => h i t / (1 - t) ^ 2, δ, by linarith,
    (le_max_right _ _).trans (le_max_left _ _), b.strictMono,
    fun i => ⟨(hbi i).1, by linarith [(hbound _ one_pos (hbi i).1 (hbi i).2).1]⟩, fun i => ?_,
    fun i => by simp [hh0], hδ, fun v t hv ht hG' => ?_, fun v t hv ht => ?_⟩
  · filter_upwards [hh i, continuousAt_id.eventually_lt continuousAt_const
      (show (0 : ℝ) < 1 from one_pos)] with t ht ht1
    exact ht.div ((contDiffAt_const.sub contDiffAt_id).pow 2)
      (pow_ne_zero 2 (sub_pos.2 ht1).ne')
  · obtain ⟨h1, h2⟩ := hbound _ ht ((hflat v t ht).2 hv) hG'
    exact ⟨h2, by linarith⟩
  · obtain ⟨⟨hcov, harc⟩, ht1⟩ := hband t (by simpa using ht)
    have hy := (hflat v t ht1).2 hv
    constructor
    · intro hG'
      obtain ⟨i, hi⟩ := hcov _ ⟨by linarith [(hbound _ ht1 hy hG').1], hy.le⟩ hy hG'
      refine ⟨i, ?_⟩
      show v = h i t / (1 - t) ^ 2
      rw [← hi, mul_div_cancel_left₀ v (pow_ne_zero 2 (sub_pos.2 (show t < 1 from ht1)).ne')]
    · rintro ⟨i, rfl⟩
      show M ((1 - t) ^ 2 * (h i t / (1 - t) ^ 2), t) ∈ G
      rw [mul_div_cancel₀ (h i t) (pow_ne_zero 2 (sub_pos.2 (show t < 1 from ht1)).ne')]
      exact (harc i).1

end DefectTQFT.FRS

end
