/-
Discs in which a cut is a radius.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Pullback
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Disc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Cut

/-!
# Straightened cuts

A cut of an annulus is continued beyond both circles without meeting more of two closed sets, and a
twist of the coordinates makes it a radius.

## Main definitions

* `DefectTQFT.Net.Disc.openRing`: the points between two circles around the centre.

## Main results

* `DefectTQFT.Net.eq_polar_of_slit`: the points of the slit.
* `DefectTQFT.Net.exists_clamp`: smooth clamps of an interval.
* `DefectTQFT.Net.Disc.exists_straight`: the disc with twisted coordinates.
-/

open Set Metric Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

/-- The slit points to the angle `α`. -/
theorem eq_polar_of_slit {c : Plane} {α : ℝ} {z : Plane}
    (h : dist z c + slitFrame c α z 0 ≤ 0) : z = polar c (dist z c) α := by
  have hs := sq_slitFrame (c := c) (α := α) z
  have h1 : slitFrame c α z 1 = 0 := by
    have h0 := dist_nonneg (x := z) (y := c)
    nlinarith [sq_nonneg (slitFrame c α z 1)]
  have h0 : slitFrame c α z 0 = -dist z c := by
    have := dist_nonneg (x := z) (y := c)
    rw [h1] at hs
    nlinarith
  conv_lhs => rw [← turn_slitFrame (c := c) (α := α) z]
  rw [polar, add_right_inj]
  ext i
  fin_cases i <;> simp [turn, h0, h1, cos_add_pi, sin_add_pi] <;> ring

/-- The frame of a point in polar coordinates. -/
theorem slitFrame_polar (c : Plane) (α ρ a : ℝ) :
    slitFrame c α (polar c ρ a) = ρ • dir (a - α - π) := by
  rw [slitFrame, polar, add_sub_cancel_left, turn_smul_dir]
  congr 2
  ring

/-- **A clamp**: a smooth map of the line onto an interval, near the identity on it. -/
theorem exists_clamp {a b δ : ℝ} (hδ : 0 < δ) (hab : a + δ ≤ b - δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ ρ, σ ρ ∈ Icc a b) ∧ (∀ ρ ≤ a, σ ρ = a) ∧
      (∀ ρ, b ≤ ρ → σ ρ = b) ∧ (∀ ρ ∈ Icc (a + δ) (b - δ), σ ρ = ρ) ∧
      ∀ ρ ∈ Icc a b, |σ ρ - ρ| ≤ δ := by
  have hu0 : ∀ ρ ≤ a, smoothTransition ((ρ - a) / δ) = 0 := fun ρ hρ =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hu1 : ∀ ρ, a + δ ≤ ρ → smoothTransition ((ρ - a) / δ) = 1 := fun ρ hρ =>
    smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have hv0 : ∀ ρ, b ≤ ρ → smoothTransition ((b - ρ) / δ) = 0 := fun ρ hρ =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hv1 : ∀ ρ ≤ b - δ, smoothTransition ((b - ρ) / δ) = 1 := fun ρ hρ =>
    smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  refine ⟨fun ρ => smoothTransition ((b - ρ) / δ) *
    (a + (ρ - a) * smoothTransition ((ρ - a) / δ)) + (1 - smoothTransition ((b - ρ) / δ)) * b,
    ?_, fun ρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have hu : ContDiff ℝ ∞ fun ρ => smoothTransition ((ρ - a) / δ) :=
      smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
    have hv : ContDiff ℝ ∞ fun ρ => smoothTransition ((b - ρ) / δ) :=
      smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
    exact (hv.mul (contDiff_const.add ((contDiff_id.sub contDiff_const).mul hu))).add
      ((contDiff_const.sub hv).mul contDiff_const)
  · have h0 := smoothTransition.nonneg ((b - ρ) / δ)
    have h1 := smoothTransition.le_one ((b - ρ) / δ)
    have h2 := smoothTransition.nonneg ((ρ - a) / δ)
    have h3 := smoothTransition.le_one ((ρ - a) / δ)
    rcases le_or_gt ρ a with h | h
    · simp only [hu0 ρ h, hv1 ρ (by linarith)]
      constructor <;> linarith
    rcases le_or_gt b ρ with h' | h'
    · simp only [hv0 ρ h']
      constructor <;> linarith
    · have h4 : (ρ - a) * smoothTransition ((ρ - a) / δ) ∈ Icc 0 (b - a) :=
        ⟨mul_nonneg (by linarith) h2, (mul_le_of_le_one_right (by linarith) h3).trans (by linarith)⟩
      constructor <;> nlinarith [h4.1, h4.2]
  · simp [hu0 ρ hρ, hv1 ρ (by linarith)]
  · simp [hv0 ρ hρ]
  · simp [hu1 ρ hρ.1, hv1 ρ hρ.2]
  · rcases le_or_gt ρ (b - δ) with h | h
    · simp only [hv1 ρ h, one_mul, sub_self, zero_mul, add_zero]
      rcases le_or_gt (a + δ) ρ with h' | h'
      · simp [hu1 ρ h', hδ.le]
      · have h2 := smoothTransition.nonneg ((ρ - a) / δ)
        have h3 := smoothTransition.le_one ((ρ - a) / δ)
        rw [abs_le]
        constructor <;> nlinarith [hρ.1]
    · simp only [hu1 ρ (by linarith), mul_one, add_sub_cancel]
      have h0 := smoothTransition.nonneg ((b - ρ) / δ)
      have h1 := smoothTransition.le_one ((b - ρ) / δ)
      rw [abs_le]
      constructor <;> nlinarith [hρ.2]

variable {c : Plane} {α r R : ℝ} {G G' : Set Plane} {p : Plane}

/-- The condition at a point of the boundary is local. -/
theorem IsSlitCrossing.congr_set (h : IsSlitCrossing G c α r R p)
    (he : ∀ᶠ z in 𝓝 p, z ∈ G' ↔ z ∈ G) : IsSlitCrossing G' c α r R p := by
  obtain ⟨γ, h1, h2, ⟨η₀, hη, h3⟩, h4⟩ := h
  exact ⟨γ, h1, h2, ⟨η₀, hη, fun η hη' => by
    filter_upwards [he, h3 η hη'] with z e1 e2 using e1.trans e2⟩, h4⟩

/-- A point off the slit. -/
theorem pos_dist_add_slitFrame {z : Plane} (hz : z ≠ polar c (dist z c) α) :
    0 < dist z c + slitFrame c α z 0 :=
  not_le.1 fun h => hz (eq_polar_of_slit h)

/-- A ray crosses the circles. -/
theorem isSlitCrossing_ray {β ρ : ℝ} (hβ : dir β ≠ dir α) (hρ : 0 < ρ) (hρrR : ρ = r ∨ ρ = R)
    (hev : ∀ᶠ z in 𝓝 (polar c ρ β), z ∈ G ↔ z = polar c (dist z c) β) :
    IsSlitCrossing G c α r R (polar c ρ β) := by
  have hd : ∀ s, -ρ < s → dist (polar c (ρ + s) β) c = ρ + s := fun s hs => by
    rw [dist_polar, abs_of_nonneg (by linarith)]
  have hd0 : dist (polar c ρ β) c = ρ := by rw [dist_polar, abs_of_pos hρ]
  refine ⟨fun s => polar c (ρ + s) β, by simp, Eventually.of_forall fun s => ?_,
    ⟨ρ, hρ, fun η hη => ?_⟩, Or.inl ⟨by rw [hd0]; exact hρrR, ?_, ?_⟩⟩
  · exact (contDiff_const.add ((contDiff_const.add contDiff_id).smul contDiff_const)).contDiffAt
  · have hdc : ContinuousAt (fun z : Plane => dist z c) (polar c ρ β) := by fun_prop
    have hnear : ∀ᶠ z in 𝓝 (polar c ρ β), |dist z c - ρ| < η ∧ 0 < dist z c := by
      have h1 := hdc.preimage_mem_nhds (Metric.ball_mem_nhds _ (lt_min hη.1 hρ))
      filter_upwards [h1] with z hz
      rw [mem_preimage, mem_ball, Real.dist_eq, hd0, lt_min_iff] at hz
      exact ⟨hz.1, by linarith [(abs_lt.1 hz.2).1]⟩
    filter_upwards [hev, hnear] with z he hz
    rw [he]
    constructor
    · intro e
      exact ⟨dist z c - ρ, hz.1, by rw [add_sub_cancel]; exact e.symm⟩
    · rintro ⟨s, hs, rfl⟩
      rw [hd s (by linarith [(abs_lt.1 hs).1, hη.2])]
  · refine pos_dist_add_slitFrame fun e => hβ ?_
    rw [hd0, polar, polar, add_right_inj] at e
    exact smul_right_injective _ hρ.ne' e
  · have he : (fun s => dist (polar c (ρ + s) β) c) =ᶠ[𝓝 0] fun s => ρ + s := by
      filter_upwards [Ioi_mem_nhds (show -ρ < 0 by linarith)] with s hs using hd s hs
    rw [he.deriv_eq]
    simp

/-- Near a point other than the centre the angles are near. -/
theorem eventually_angle_near {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (polar c ρ t), ∃ a, |a - t| < η ∧ polar c (dist z c) a = z := by
  obtain ⟨a, hc, h0, hev⟩ := exists_angle_near (c := c) (t := t) hρ
  filter_upwards [hev, hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)] with z hz hz'
  rw [mem_preimage, mem_ball, Real.dist_eq, h0] at hz'
  exact ⟨a z, hz', hz⟩

/-- A circle around the centre crosses the slit. -/
theorem isSlitCrossing_circle {ρ : ℝ} (hρ : 0 < ρ) (hρrR : ρ ∈ Ioo r R)
    (hev : ∀ᶠ z in 𝓝 (polar c ρ α), z ∈ G ↔ dist z c = ρ) :
    IsSlitCrossing G c α r R (polar c ρ α) := by
  have hd : ∀ s, dist (polar c ρ s) c = ρ := fun s => by rw [dist_polar, abs_of_pos hρ]
  refine ⟨fun s => polar c ρ (α + s), by simp, Eventually.of_forall fun s => ?_,
    ⟨1, one_pos, fun η hη => ?_⟩, Or.inr ⟨by rw [hd]; exact hρrR, ?_, ?_⟩⟩
  · have h : ContDiff ℝ ∞ fun s : ℝ => dir (α + s) :=
      contDiff_dir.comp (contDiff_const.add contDiff_id)
    exact (contDiff_const.add (h.const_smul ρ)).contDiffAt
  · filter_upwards [hev, eventually_angle_near hρ α hη.1] with z he hz
    rw [he]
    constructor
    · intro e
      obtain ⟨a, ha, e'⟩ := hz
      exact ⟨a - α, ha, by rw [add_sub_cancel, ← e, e']⟩
    · rintro ⟨s, -, rfl⟩
      exact hd _
  · rw [hd, slitFrame_polar]
    simp
  · have he : (fun s => slitFrame c α (polar c ρ (α + s)) 1) = fun s => -(ρ * Real.sin s) := by
      funext s
      rw [slitFrame_polar]
      simp [Real.sin_sub_pi]
    rw [he]
    simp [hρ.ne']

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The points between two circles around the centre of a disc. -/
def Disc.openRing (W : Disc X) (a b : ℝ) : Set X :=
  W.chart.source ∩ W.coord ⁻¹' {z | dist z W.centre ∈ Ioo a b}

/-- Open rings are open. -/
theorem Disc.isOpen_openRing (W : Disc X) (a b : ℝ) : IsOpen (W.openRing a b) := by
  have h := W.chart.continuousOn_extend (I := 𝓡∂ 2)
  rw [W.chart.extend_source] at h
  exact h.isOpen_inter_preimage W.chart.open_source
    (isOpen_Ioo.preimage (f := fun z : Plane => dist z W.centre) (by fun_prop))

/-- A slit ring is in its ring. -/
theorem Disc.slitRegion_subset_openRing (W : Disc X) (α r R : ℝ) :
    W.slitRegion α r R ⊆ W.openRing r R :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

/-- A point of the ring off the slit ring is on the slit. -/
theorem Disc.eq_of_notMem_slitRegion (W : Disc X) {α r R : ℝ} {x : X} (hx : x ∈ W.openRing r R)
    (hn : x ∉ W.slitRegion α r R) :
    x = W.coord.symm (polar W.centre (dist (W.coord x) W.centre) α) := by
  rw [← eq_polar_of_slit (not_lt.1 fun h => hn ⟨hx.1, hx.2, h⟩),
    W.coord.left_inv (by rw [W.coord_source]; exact hx.1)]

variable [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]

/-- **Twisted coordinates.** For an angle supported in `(0, W.radius)` each smaller concentric disc
has coordinates turned by this angle on each circle. -/
theorem Disc.exists_straight (W : Disc X) (hW : W.radius < W.centre 0) {a b R : ℝ} (ha : 0 < a)
    (hb : b < W.radius) (hR : 0 < R) (hRW : R < W.radius) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ ρ ∉ Icc a b, f ρ = 0) :
    ∃ D : Disc X, D.centre = W.centre ∧ D.radius = R ∧ D.radius < D.centre 0 ∧
      D.carrier = (W.shrink R hR hRW.le).carrier ∧
      ∀ x ∈ D.carrier, D.coord x = twist W.centre f (W.coord x) := by
  obtain ⟨ψ, hψs, hψ⟩ := W.exists_twist hW ha hb hf h0
  set g := ψ.toFun 1 with hgdef
  have hg : ∀ x ∈ W.openPart, g x ∈ W.chart.source ∧
      W.coord (g x) = twist W.centre f (W.coord x) := by
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_polar_eq W.centre (W.coord x)
    have hρ : dist (W.coord x) W.centre ∈ Ico 0 W.radius := ⟨dist_nonneg, mem_ball.1 hx.2⟩
    have hmem : W.coord.symm (polar W.centre (dist (W.coord x) W.centre) θ) = x := by
      rw [hθ]
      exact W.coord.left_inv (by rw [W.coord_source]; exact hx.1)
    have h1 := hψ _ hρ θ
    rw [hmem] at h1
    obtain ⟨h2, h3⟩ := Disc.polar_point hW (Ico_subset_Icc_self hρ)
      (θ + f (dist (W.coord x) W.centre))
    refine ⟨h1 ▸ h2.1, ?_⟩
    rw [h1, h3]
    conv_rhs => rw [← hθ]
    rw [twist_polar _ hρ.1]
  have hback : ∀ x, g x ∈ W.openPart → x ∈ W.openPart := fun x hx => by
    by_cases hs : x ∈ ψ.support
    · rw [hψs] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      have hzt := (W.parametrisation hW).2.1 (closedBall_subset_ball hb hz.1)
      refine ⟨W.coord_source ▸ W.coord.map_target hzt, ?_⟩
      rw [mem_preimage, W.coord.right_inv hzt]
      exact closedBall_subset_ball hb hz.1
    · rwa [hgdef, ψ.fixed 1 x hs] at hx
  have hsurj : Function.Surjective g := (ψ.diffeo 1).surjective
  obtain ⟨D, hc, hr, -, hco, hcar, -, -⟩ := Disc.exists_pullback (f := g) (ψ.contMDiff 1)
    (ψ.diffeo 1).injective (fun x => ((ψ.diffeo 1).mfderivToContinuousLinearEquiv (by simp)
      x).injective) W hW (A := id) (fun _ => rfl) contDiff_id (fun _ _ => rfl)
    (fun x hx => iff_of_true (range_eq_univ.2 hsurj ▸ mem_univ x) (W.coord_nonneg hx.1))
    (Or.inr hW.le) hR hRW
  refine ⟨D, hc, hr, by rw [hr, hc]; exact hRW.trans hW, ?_, fun x hx => ?_⟩
  · rw [hcar]
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hxo := hback x ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hRW)⟩
      refine ⟨hxo.1, mem_closedBall.2 ?_⟩
      have h1 := mem_closedBall.1 hx.2
      change dist (W.coord (g x)) W.centre ≤ R at h1
      rwa [(hg x hxo).2, dist_twist] at h1
    · have hxo : x ∈ W.openPart := ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hRW)⟩
      refine ⟨(hg x hxo).1, mem_closedBall.2 ?_⟩
      show dist (W.coord (g x)) W.centre ≤ R
      rw [(hg x hxo).2, dist_twist]
      exact mem_closedBall.1 hx.2
  · have hxo : x ∈ W.openPart := by
      rw [hcar] at hx
      exact hback x ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hRW)⟩
    rw [hco x hx.1, id, (hg x hxo).2]

end DefectTQFT.Net

end
