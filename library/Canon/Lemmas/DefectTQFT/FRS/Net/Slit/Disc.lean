/-
The disc of a slit ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Crossing
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Level
import Canon.Lemmas.DefectTQFT.FRS.Net.StraightDisc

/-!
# The disc of a slit ring

In the coordinates of an interior disc, a large disc of the chart of a slit ring is a disc of the
surface in the ring off the slit.  If two closed sets cross the boundary of the ring transversally,
it may be chosen crossed cleanly by both and containing a given compact part of the ring.

## Main definitions

* `DefectTQFT.Net.Disc.slitRegion`: the slit ring in a disc.

## Main results

* `DefectTQFT.Net.Disc.exists_slitDisc`: the disc.
-/

open Set Metric Real Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The slit ring in the coordinates of a disc. -/
def Disc.slitRegion (W : Disc X) (α r R : ℝ) : Set X :=
  W.chart.source ∩ W.coord ⁻¹' slitSet W.centre α r R

/-- The slit ring is open. -/
theorem Disc.isOpen_slitRegion (W : Disc X) (α r R : ℝ) : IsOpen (W.slitRegion α r R) := by
  have h := W.chart.continuousOn_extend (I := 𝓡∂ 2)
  rw [W.chart.extend_source] at h
  exact h.isOpen_inter_preimage W.chart.open_source isOpen_slitSet

variable [T2Space X]

/-- **The disc of a slit ring.** -/
theorem Disc.exists_slitDisc (W : Disc X) (hW : W.radius < W.centre 0) (α : ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : R < W.radius) {G G' : Set X} (hG : IsClosed G)
    (hG' : IsClosed G') {M : Set X} (hM : Disjoint M (W.slitRegion α r R))
    (hcross : ∀ H, H = G ∨ H = G' → ∀ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ H →
      IsSlitCrossing (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' H) W.centre α r R p)
    {K : Set X} (hK : IsCompact K) (hKS : K ⊆ W.slitRegion α r R) :
    ∃ D : Disc X, D.radius < D.centre 0 ∧ D.carrier ⊆ W.slitRegion α r R ∧ K ⊆ D.openPart ∧
      ∀ H, H = G ∨ H = G' →
        CutsCleanly M H D ∧
        (IsPreconnected (H ∩ W.slitRegion α r R) → IsPreconnected (H ∩ D.carrier)) ∧
        ((∃ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ H) → (H ∩ D.rim).Nonempty) := by
  classical
  set c := W.centre
  set S := slitSet c α r R
  set Φ := slitNorm c α r R
  have hball : ∀ z, dist z c ≤ W.radius → z ∈ closedBall c W.radius ∩ upper := fun z hz => by
    refine ⟨mem_closedBall.2 hz, ?_⟩
    have := (abs_le.1 ((Real.dist_eq _ _).ge.trans
      ((PiLp.dist_apply_le (p := 2) z c 0).trans hz))).1
    show (0 : ℝ) ≤ z 0
    linarith
  have hball0 : ∀ z ∈ S, 0 < z 0 := fun z hz => by
    have := (abs_le.1 ((Real.dist_eq _ _).ge.trans
      ((PiLp.dist_apply_le (p := 2) z c 0).trans (hz.1.2.trans hR).le))).1
    linarith
  have hSball : ∀ z ∈ S, z ∈ closedBall c W.radius ∩ upper := fun z hz =>
    hball z (hz.1.2.trans hR).le
  have hcoord : ∀ z ∈ S, W.coord.symm z ∈ W.chart.source ∧ W.coord (W.coord.symm z) = z :=
    fun z hz => ⟨W.coord_source ▸ W.coord.map_target (W.subset_target (hSball z hz)),
      W.coord.right_inv (W.subset_target (hSball z hz))⟩
  -- the two sets in coordinates and their levels
  let C : Set X → Set Plane := fun H => closedBall c W.radius ∩ W.coord.symm ⁻¹' H
  have hC : ∀ H, IsClosed H → IsClosed (C H) := fun H hH => by
    refine ((W.continuousOn_coord_symm.mono fun z hz =>
      hball z (mem_closedBall.1 hz)).preimage_isClosed_of_isClosed isClosed_closedBall hH)
  obtain ⟨H₁, hH₁, hlev⟩ := exists_slit_level hr hrR (hC G hG)
    fun p hp => hcross G (Or.inl rfl) p hp.2 hp.1.2
  obtain ⟨H₂, -, hlev'⟩ := exists_slit_level hr hrR (hC G' hG')
    fun p hp => hcross G' (Or.inr rfl) p hp.2 hp.1.2
  obtain ⟨H₃, hH₃⟩ := hK.bddAbove_image (f := fun x => Φ (W.coord x))
    (ContinuousOn.comp (continuousOn_slitNorm hr)
      ((W.chart.continuousOn_extend).mono fun x hx => by
        show x ∈ (W.chart.extend (𝓡∂ 2)).source
        rw [W.chart.extend_source]; exact (hKS hx).1)
      fun x hx => (hKS hx).2)
  set Hl := max (max H₁ H₂) (H₃ + 1)
  have hHl : H₁ ≤ Hl ∧ H₂ ≤ Hl ∧ H₃ < Hl := by
    have := le_max_left (max H₁ H₂) (H₃ + 1)
    have := le_max_right (max H₁ H₂) (H₃ + 1)
    have := le_max_left H₁ H₂
    have := le_max_right H₁ H₂
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hHl0 : 0 < Hl := hH₁.trans_le hHl.1
  -- the chart
  set v : Plane := !₂[√Hl + 1, 0]
  set g := (slitChart c α hr hrR).transHomeomorph (Homeomorph.addRight v)
  have hg : ∀ z, g z = slitCoord c α r R z + v := fun z => rfl
  have hgs : ∀ w, g.symm w = slitPoint c α r R (w + -v) := fun w => rfl
  have hgsrc : g.source = S := rfl
  obtain ⟨ψ, hψ, hψsrc, hψcoord⟩ := exists_interior_chart W.chart_mem g
    ((contDiffOn_slitCoord hr).add contDiffOn_const)
    (((contDiff_slitPoint (c := c) (α := α) (r := r) (R := R)).comp
      (contDiff_id.add contDiff_const)).contDiffOn.congr fun w _ => hgs w)
  have hfirst : ∀ u : Plane, ‖u‖ ≤ √Hl → 0 < (u + v) 0 := fun u hu => by
    have := (PiLp.norm_apply_le (p := 2) u 0).trans hu
    rw [Real.norm_eq_abs, abs_le] at this
    show 0 < u 0 + (√Hl + 1)
    linarith
  have hnorm : ∀ z, Φ z ≤ Hl ↔ ‖slitCoord c α r R z‖ ≤ √Hl := fun z =>
    (Real.le_sqrt (norm_nonneg _) hHl0.le).symm
  let D : Disc X :=
    { chart := ψ
      chart_mem := hψ
      centre := v
      centre_mem := by show (0 : ℝ) ≤ √Hl + 1; positivity
      radius := √Hl
      radius_pos := sqrt_pos.2 hHl0
      subset_target := by
        rintro w ⟨hw, -⟩
        obtain ⟨hz, he⟩ := slitCoord_slitPoint (c := c) (α := α) hr hrR (w + -v)
        obtain ⟨hs, hc⟩ := hcoord _ hz
        have hgw : g (W.coord (W.coord.symm (slitPoint c α r R (w + -v)))) = w := by
          rw [hc, hg, he, add_assoc, neg_add_cancel, add_zero]
        have hy : W.coord.symm (slitPoint c α r R (w + -v)) ∈ ψ.source := by
          rw [hψsrc]
          refine ⟨hs, ?_, ?_, ?_⟩
          · show 0 < W.coord _ 0
            rw [hc]; exact hball0 _ hz
          · show W.coord _ ∈ g.source
            rw [hc]; exact hz
          · show 0 < g (W.coord _) 0
            rw [hgw]
            have hn : ‖w + -v‖ ≤ √Hl := by
              rw [← sub_eq_add_neg, ← dist_eq_norm]; exact mem_closedBall.1 hw
            simpa using hfirst _ hn
        rw [show w = ψ.extend (𝓡∂ 2) (W.coord.symm (slitPoint c α r R (w + -v))) from
          hgw.symm.trans (hψcoord _ hy).symm]
        exact (ψ.extend (𝓡∂ 2)).map_source (by rwa [ψ.extend_source])
      centred := Or.inr (by show √Hl < √Hl + 1; linarith) }
  have hDc : ∀ y ∈ ψ.source, D.coord y = slitCoord c α r R (W.coord y) + v := hψcoord
  have hdist : ∀ y ∈ ψ.source, dist (D.coord y) v = ‖slitCoord c α r R (W.coord y)‖ :=
      fun y hy => by
    rw [hDc y hy, dist_eq_norm, add_sub_cancel_right]
  have hsrc : ∀ y ∈ W.slitRegion α r R, Φ (W.coord y) ≤ Hl → y ∈ ψ.source := fun y hy hΦ => by
    rw [hψsrc]
    exact ⟨hy.1, hball0 _ hy.2, hy.2, hfirst _ ((hnorm _).1 hΦ)⟩
  have hreg : ∀ y ∈ ψ.source, y ∈ W.slitRegion α r R := fun y hy => by
    rw [hψsrc] at hy
    exact ⟨hy.1, hy.2.2.1⟩
  have hcarrier : D.carrier = W.slitRegion α r R ∩ {y | Φ (W.coord y) ≤ Hl} := by
    ext y
    refine ⟨fun hy => ⟨hreg y hy.1, (hnorm _).2 ((hdist y hy.1).ge.trans hy.2)⟩,
      fun hy => ⟨hsrc y hy.1 hy.2, mem_closedBall.2 ?_⟩⟩
    exact (hdist y (hsrc y hy.1 hy.2)).trans_le ((hnorm _).1 hy.2)
  refine ⟨D, by show √Hl < √Hl + 1; linarith, hcarrier ▸ inter_subset_left, fun y hy => ?_, ?_⟩
  · have hlt : Φ (W.coord y) < Hl := (hH₃ (mem_image_of_mem _ hy)).trans_lt hHl.2.2
    have hs := hsrc y (hKS hy) hlt.le
    refine ⟨hs, mem_ball.2 ?_⟩
    show dist (D.coord y) v < √Hl
    rw [hdist y hs, Real.lt_sqrt (norm_nonneg _)]
    exact hlt
  intro H hH
  have hHc : IsClosed H := hH.elim (· ▸ hG) (· ▸ hG')
  obtain ⟨hcurve, hconn, hne⟩ : _ ∧ _ ∧ _ := by
    rcases hH with rfl | rfl
    exacts [hlev Hl hHl.1, hlev' Hl hHl.2.1]
  refine ⟨?_, fun hpre => ?_, ?_⟩
  · refine CutsCleanly.of_crossing hHc (fun q hq hqM => disjoint_left.1 hM hqM
      (hreg q hq.2.1)) fun q hq => ?_
    obtain ⟨hqS, hqψ⟩ : q ∈ W.slitRegion α r R ∧ q ∈ ψ.source := ⟨hreg q hq.2.1, hq.2.1⟩
    have hqH : Φ (W.coord q) = Hl := by
      have h1 : dist (D.coord q) v = √Hl := mem_sphere.1 hq.2.2
      rw [hdist q hqψ] at h1
      show ‖slitCoord c α r R (W.coord q)‖ ^ 2 = Hl
      rw [h1, sq_sqrt hHl0.le]
    have hqC : W.coord q ∈ closedBall c W.radius ∩ W.coord.symm ⁻¹' H :=
      ⟨(hSball _ hqS.2).1, by
        show W.coord.symm (W.coord q) ∈ H
        rw [W.coord.left_inv (W.coord_source.symm ▸ hqS.1)]; exact hq.1⟩
    obtain ⟨γ, t, hγt, hγd, hder, hw⟩ := hcurve _ ⟨hqC, hqS.2⟩ hqH
    set σ : ℝ → Plane := fun s => slitCoord c α r R (γ s) + v with hσ
    have hnear : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (t - w) (t + w), γ s ∈ S ∧ 0 < σ s 0 := by
      have hev : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ 0 < σ s 0 := by
        have h1 : γ t ∈ S := hγt.symm ▸ hqS.2
        have hc1 : ContinuousAt (fun s => σ s 0) t := by
          refine ContinuousAt.comp (g := fun u : Plane => u 0) (f := σ)
            (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt ?_
          exact (((contDiffOn_slitCoord hr).continuousOn.continuousAt
            (isOpen_slitSet.mem_nhds h1)).comp hγd.continuousAt).add continuousAt_const
        refine (hγd.continuousAt.eventually_mem (isOpen_slitSet.mem_nhds h1)).and
          (hc1.eventually (eventually_gt_nhds ?_))
        show 0 < (slitCoord c α r R (γ t) + v) 0
        rw [hγt]
        exact hfirst _ ((hnorm _).1 hqH.le)
      obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 hev
      filter_upwards [Ioo_mem_nhdsGT he] with w hw' s hs
      exact hesub (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hw'.2])
    obtain ⟨w, ⟨⟨hsm, hinj, hloc⟩, hwS⟩, hw0⟩ :=
      ((hw.and hnear).and self_mem_nhdsWithin).exists
    have hw0' : (0 : ℝ) < w := hw0
    have hcont : ContinuousAt W.coord q := W.chart.continuousAt_extend (by exact hqS.1)
    refine exists_crossing_of_curve D (p := q) (G := H) (γ := σ) (t := t) hqψ
      (U := {y | y ∈ ψ.source ∧ W.coord y ∈ closedBall c W.radius ∧
        (W.coord y ∈ C H ↔ ∃ s ∈ Icc (t - w) (t + w), γ s = W.coord y)}) ?_ hw0'
      (((contDiffOn_slitCoord hr).comp hsm fun s hs => (hwS s hs).1).add contDiffOn_const)
      (fun a ha b hb hab => hinj ha hb ?_) (fun s hs => (hwS s hs).2.le)
      (by rw [hσ]; simp only [hγt]; exact (hDc q hqψ).symm) (fun y hy => ?_) ?_
    · filter_upwards [ψ.open_source.mem_nhds hqψ,
        hcont.preimage_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball.2 (hqS.2.1.2.trans hR))),
        hcont.eventually hloc] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · rw [← slitPoint_slitCoord hr hrR (hwS a ha).1, add_right_cancel hab,
        slitPoint_slitCoord hr hrR (hwS b hb).1]
    · obtain ⟨⟨hyψ, hyb, hiff⟩, -⟩ := hy
      have hyS := hreg y hyψ
      have hiff' : y ∈ H ↔ W.coord y ∈ C H := by
        refine ⟨fun h => ⟨hyb, ?_⟩, fun h => ?_⟩
        · show W.coord.symm (W.coord y) ∈ H
          rwa [W.coord.left_inv (W.coord_source.symm ▸ hyS.1)]
        · have h2 : W.coord.symm (W.coord y) ∈ H := h.2
          rwa [W.coord.left_inv (W.coord_source.symm ▸ hyS.1)] at h2
      rw [hiff', hiff, hDc y hyψ]
      refine exists_congr fun s => and_congr_right fun hs => ⟨fun e => by rw [hσ]; simp only [e],
        fun e => ?_⟩
      rw [← slitPoint_slitCoord hr hrR (hwS s hs).1, ← slitPoint_slitCoord hr hrR hyS.2]
      exact congrArg _ (add_right_cancel e).symm
    · have hd : DifferentiableAt ℝ (fun s => slitCoord c α r R (γ s)) t :=
        (((contDiffOn_slitCoord hr).contDiffAt
          (isOpen_slitSet.mem_nhds (hγt.symm ▸ hqS.2))).comp t hγd).differentiableAt (by simp)
      rw [show D.centre = v from rfl, hDc q hqψ, add_sub_cancel_right, hσ,
        deriv_add_const, ← hγt]
      intro h0
      refine hder ?_
      show deriv (fun s => ‖slitCoord c α r R (γ s)‖ ^ 2) t = 0
      rw [hd.hasDerivAt.norm_sq.deriv, real_inner_comm, h0, mul_zero]
  · -- linking
    have hLsub : W.coord.symm '' (C H ∩ {z ∈ S | Φ z ≤ Hl}) = H ∩ D.carrier := by
      rw [hcarrier]
      ext y
      refine ⟨?_, fun hy => ⟨W.coord y, ⟨⟨(hSball _ hy.2.1.2).1, ?_⟩, hy.2.1.2, hy.2.2⟩,
        W.coord.left_inv (W.coord_source.symm ▸ hy.2.1.1)⟩⟩
      · rintro ⟨z, ⟨⟨-, hzH⟩, hzS, hzΦ⟩, rfl⟩
        obtain ⟨h1, h2⟩ := hcoord z hzS
        exact ⟨hzH, ⟨h1, show W.coord (W.coord.symm z) ∈ S by rwa [h2]⟩,
          show Φ (W.coord (W.coord.symm z)) ≤ Hl by rwa [h2]⟩
      · show W.coord.symm (W.coord y) ∈ H
        rw [W.coord.left_inv (W.coord_source.symm ▸ hy.2.1.1)]; exact hy.1
    have hCS : W.coord '' (H ∩ W.slitRegion α r R) = C H ∩ S := by
      ext z
      refine ⟨?_, fun hz => ⟨W.coord.symm z, ⟨hz.1.2, (hcoord z hz.2).1,
        show W.coord (W.coord.symm z) ∈ S by rw [(hcoord z hz.2).2]; exact hz.2⟩,
        (hcoord z hz.2).2⟩⟩
      rintro ⟨y, hy, rfl⟩
      refine ⟨⟨(hSball _ hy.2.2).1, ?_⟩, hy.2.2⟩
      show W.coord.symm (W.coord y) ∈ H
      rw [W.coord.left_inv (W.coord_source.symm ▸ hy.2.1)]; exact hy.1
    rw [← hLsub]
    refine (hconn (hCS ▸ hpre.image W.coord ?_)).image _
      (W.continuousOn_coord_symm.mono fun z hz => hSball z hz.2.1)
    exact W.chart.continuousOn_extend.mono fun y hy => by
      show y ∈ (W.chart.extend (𝓡∂ 2)).source
      rw [W.chart.extend_source]; exact hy.2.1
  · rintro ⟨p, hp, hpH⟩
    obtain ⟨z, ⟨⟨-, hzH⟩, hzS⟩, hzΦ⟩ :=
      hne ⟨p, ⟨mem_closedBall.2 (hp.1.2.trans hR.le), hpH⟩, hp⟩
    obtain ⟨h1, h2⟩ := hcoord z hzS
    have hy : W.coord.symm z ∈ W.slitRegion α r R := ⟨h1, show W.coord _ ∈ S by rwa [h2]⟩
    have hs := hsrc _ hy (by rw [h2]; exact hzΦ.le)
    refine ⟨W.coord.symm z, hzH, hs, mem_sphere.2 ?_⟩
    show dist (D.coord _) v = √Hl
    rw [hdist _ hs, h2, ← hzΦ]
    exact (Real.sqrt_sq (norm_nonneg _)).symm

end DefectTQFT.Net

end
