/-
A disc in the other side along a parallel of a reducing curve.
-/
import Canon.Bridge.Proofs.Waldhausen.CapDisc
import Canon.Lemmas.Surface.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutNull
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# The disc in the other side

A parallel of a reducing curve above the cut lies in the surface of the summand and in that of
the splitting.  It bounds a disc in `h ≤ 0`, so there is a meridian disc of the other side of the
summand with this rim, kept away from the cut, the rest of the cut side and the far part of the
surface of the summand.

## Main definitions

* `WaldhausenSphere.ReducingCut.mid`, `WaldhausenSphere.ReducingCut.far`: the two heights.
* `WaldhausenSphere.ReducingCut.ParallelDisc R f`: the chart and a cut along it.

## Main results

* `WaldhausenSphere.ReducingCut.exists_parallelDisc`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  (R : ReducingCut h)

/-- The height of the parallel. -/
def mid : ℝ := (R.τ + R.T) / 2

/-- The height beyond which the surface of the summand is left alone. -/
def far : ℝ := (R.mid + R.T) / 2

/-- The heights increase. -/
theorem τ_lt_mid : R.τ < R.mid := by
  unfold mid
  linarith [R.lt]

/-- The heights increase. -/
theorem mid_lt_far : R.mid < R.far := by
  unfold far mid
  linarith [R.lt]

/-- The heights increase. -/
theorem far_lt : R.far < R.T := by
  unfold far mid
  linarith [R.lt]

/-- The middle of the cut cylinder. -/
def cylinder : Set N := R.chart '' (closedBall 0 1 ×ˢ Icc (-R.τ) R.τ)

/-- A meridian chart of the other side of the summand about the parallel, off the cut, the rest
of the cut side and the far part of the surface, and a cut along it. -/
structure ParallelDisc (f : N → ℝ) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph (ℂ × ℝ) N
  /-- Half the thickness of the cut. -/
  width : ℝ
  /-- The cut function. -/
  cut : N → ℝ
  isMeridianChart : IsMeridianChart (fun x => -f x) chart
  isHandleCut : IsHandleCut (fun x => -f x) chart width cut
  rim_eq : (fun z : ℂ => chart (z, (0 : ℝ))) '' sphere 0 1 =
    (fun z : ℂ => R.chart (z, R.mid)) '' sphere 0 1
  disjoint_cylinder : Disjoint chart.target R.cylinder
  disjoint_rest : Disjoint chart.target ({x | 0 ≤ R.cut x} \ R.side)
  subset_cap : chart.target ∩ {x | f x = 0} ⊆ R.cap R.far

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- A null reducing curve gives the disc along the parallel. -/
theorem exists_parallelDisc (hf : IsFreeSplitting h) {f : N → ℝ} (hs : R.IsSummand f)
    (a : Band h) (hrim : (fun z : ℂ => R.chart (z, (0 : ℝ))) '' sphere 0 1 = a.core)
    (ha : a.IsNullIn {x | h x ≤ 0}) : Nonempty (R.ParallelDisc f) := by
  classical
  have hh : IsCompactSide fun x => -h x := hf.neg.isCompactSide
  obtain ⟨F₀, hF₀, hF₀m, hF₀a⟩ := ha
  have hmid := R.τ_lt_mid
  have hmT : R.mid < R.T := R.mid_lt_far.trans R.far_lt
  have hm0 : 0 < R.mid := R.τ_pos.trans hmid
  have hsrc : ∀ (z : ℂ) (t : ℝ), ‖z‖ = 1 → |t| ≤ R.T → (z, t) ∈ R.chart.source := fun z t hz ht =>
    R.mem_source (by linarith [R.T_pos]) ht
  have hzero : ∀ (z : ℂ) (t : ℝ), ‖z‖ = 1 → |t| ≤ R.T → h (R.chart (z, t)) = 0 := fun z t hz ht =>
    (R.isMeridianChart.eq_zero_iff _ (hsrc z t hz ht)).2 hz
  -- the parallel is null in the other side
  obtain ⟨F, hF, hFm, hFγ⟩ : ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) {x | h x ≤ 0} ∧ ∀ z : Circle, F z = R.chart (z, R.mid) := by
    let γ : ℝ → C(Circle, {x | h x ≤ 0}) := fun t => if ht : |t| ≤ R.T then
      ⟨fun z => ⟨R.chart (z, t), (hzero z t (Circle.norm_coe z) ht).le⟩,
        (R.chart.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun z : Circle => hsrc z t (Circle.norm_coe z) ht).subtype_mk _⟩
      else ContinuousMap.const _ ⟨a.toFun 1, (a.map_eq_zero 1 (Band.norm_mem norm_one)).le⟩
    have hγ : ∀ t, |t| ≤ R.T → ∀ z : Circle, (γ t z : N) = R.chart (z, t) := fun t ht z => by
      simp only [γ, dif_pos ht]
      rfl
    let γa : C(Circle, {x | h x ≤ 0}) := ⟨fun z => ⟨a.loop z, (a.loop z).2.le⟩,
      (continuous_subtype_val.comp a.loop.continuous).subtype_mk _⟩
    have hT0 : |(0 : ℝ)| ≤ R.T := by simp [R.T_pos.le]
    have hmabs : |R.mid| ≤ R.T := by rw [abs_of_pos hm0]; exact hmT.le
    have hemb : ∀ {g : C(Circle, {x | h x ≤ 0})}, Injective g → IsEmbedding g := fun {g} hg =>
      (g.continuous.isClosedEmbedding hg).isEmbedding
    have hrange : range γa = range (γ 0) := by
      refine image_injective.2 Subtype.val_injective ?_
      rw [← range_comp, ← range_comp]
      have h1 : ∀ g : ℂ → N, g '' sphere 0 1 = range fun z : Circle => g z := fun g => by
        ext x
        exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, e⟩, fun ⟨z, e⟩ => ⟨z, z.2, e⟩⟩
      rw [show (Subtype.val ∘ γ 0) = fun z : Circle => R.chart (z, 0) from funext (hγ 0 hT0),
        ← h1 fun z => R.chart (z, (0 : ℝ)), hrim, Band.core, h1 a.toFun]
      rfl
    have hnull : γa.Nullhomotopic := nullhomotopic_of_disc hF₀ hF₀m γa fun z =>
      (hF₀a (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))).symm
    have hnull0 : (γ 0).Nullhomotopic := Circle.nullhomotopic_of_range_eq
      (hemb fun z w he => Circle.ext (a.injOn (Band.norm_mem (Circle.norm_coe z))
        (Band.norm_mem (Circle.norm_coe w)) (congrArg Subtype.val he)))
      (hemb fun z w he => Circle.ext (congrArg Prod.fst (R.chart.injOn
        (hsrc z 0 (Circle.norm_coe z) hT0) (hsrc w 0 (Circle.norm_coe w) hT0)
        ((hγ 0 hT0 z).symm.trans ((congrArg Subtype.val he).trans (hγ 0 hT0 w))))))
      hrange hnull
    have hle : ∀ s : unitInterval, |(s : ℝ) * R.mid| ≤ R.T := fun s => by
      rw [abs_mul, abs_of_nonneg s.2.1, abs_of_pos hm0]
      exact (mul_le_of_le_one_left hm0.le s.2.2).trans hmT.le
    have hhom : (γ 0).Homotopic (γ R.mid) := ⟨{
      toFun := fun q => ⟨R.chart (q.2, (q.1 : ℝ) * R.mid),
        (hzero q.2 _ (Circle.norm_coe _) (hle q.1)).le⟩
      continuous_toFun := (R.chart.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
        fun q : unitInterval × Circle => hsrc q.2 _ (Circle.norm_coe _) (hle q.1)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [hγ 0 hT0])
      map_one_left := fun z => Subtype.ext (by simp [hγ R.mid hmabs]) }⟩
    obtain ⟨c, hc⟩ := hnull0
    obtain ⟨F, hF, hFm, hFγ⟩ := exists_disc_of_nullhomotopic (γ R.mid) ⟨c, hhom.symm.trans hc⟩
    exact ⟨F, hF, hFm, fun z => (hFγ z).trans (hγ R.mid hmabs z)⟩
  -- a thin annulus about the parallel
  set δ := min (1 / 2) (min (R.mid - R.τ) (R.far - R.mid))
  have hδ : 0 < δ := lt_min (by norm_num)
    (lt_min (sub_pos.2 hmid) (sub_pos.2 R.mid_lt_far))
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ3 : δ ≤ R.mid - R.τ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ R.far - R.mid := (min_le_right _ _).trans (min_le_right _ _)
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo (1 - δ) (1 + δ)}
  let k : ℂ → ℂ × ℝ := fun z => (‖z‖⁻¹ • z, R.mid + ‖z‖ - 1)
  have hk : ∀ z ∈ A, ‖(k z).1‖ = 1 ∧ R.τ < (k z).2 ∧ (k z).2 < R.far ∧ |(k z).2| ≤ R.T ∧
      z ≠ 0 := fun z hz => by
    have h1 : R.τ < R.mid + ‖z‖ - 1 := by linarith [hz.1]
    have h2 : R.mid + ‖z‖ - 1 < R.far := by linarith [hz.2]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [hz.1])
    refine ⟨?_, h1, h2, ?_, hz0⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
    · rw [abs_of_pos (R.τ_pos.trans h1)]
      exact (h2.trans R.far_lt).le
  have hksmooth : ContDiffOn ℝ ∞ k A := fun z hz => by
    have hn := contDiffAt_norm ℝ (n := ∞) (hk z hz).2.2.2.2
    exact (((hn.inv (norm_ne_zero_iff.2 (hk z hz).2.2.2.2)).smul contDiffAt_id).prodMk
      ((contDiffAt_const.add hn).sub contDiffAt_const)).contDiffWithinAt
  have hks : MapsTo k A R.chart.source := fun z hz => hsrc _ _ (hk z hz).1 (hk z hz).2.2.2.1
  have hkinv : ∀ z ∈ A, ((k z).2 - R.mid + 1) • (k z).1 = z := fun z hz => by
    simp only [k]
    rw [show R.mid + ‖z‖ - 1 - R.mid + 1 = ‖z‖ by ring, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hk z hz).2.2.2.2), one_smul]
  let α : ℂ → N := fun z => R.chart (k z)
  have hα1 : ∀ z : ℂ, ‖z‖ = 1 → α z = R.chart (z, R.mid) := fun z hz => by simp [α, k, hz]
  obtain ⟨e, he, he', hd, hsign, hrim'⟩ := exists_meridianChart_of_isCompact_zeros hh.contMDiff
    hh.regular hh.isCompact_zeros (r := 1 - δ) (R := 1 + δ) (a := α) (by linarith) (by linarith)
    (by linarith) (R.isMeridianChart.contMDiffOn.comp hksmooth.contMDiffOn hks)
    (fun z hz w hw he => by
      rw [← hkinv z hz, ← hkinv w hw, R.chart.injOn (hks hz) (hks hw) he])
    (fun z hz => ⟨fun x => ((R.chart.symm x).2 - R.mid + 1) • (R.chart.symm x).1,
      ((contDiff_snd.sub contDiff_const).add contDiff_const).smul contDiff_fst
        |>.contMDiff.contMDiffAt.comp _ (R.isMeridianChart.contMDiffOn_symm.contMDiffAt
          (R.chart.open_target.mem_nhds (R.chart.map_source (hks hz)))),
      eventually_of_mem ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz) fun v hv => by
        simp only [α, R.chart.left_inv (hks hv), hkinv v hv]⟩)
    (fun z hz => neg_eq_zero.2 (hzero _ _ (hk z hz).1 (hk z hz).2.2.2.1)) hF
    (fun z hz => neg_nonneg.2 (hFm hz)) fun z hz => by
      rw [hα1 z hz]
      exact hFγ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  -- the sets to be avoided
  set O : Set N := R.chart '' (ball 0 (1 + R.T) ×ˢ Ioo 0 R.far)
  have hOsrc : ball (0 : ℂ) (1 + R.T) ×ˢ Ioo 0 R.far ⊆ R.chart.source := fun p hp =>
    R.mem_source (mem_ball_zero_iff.1 hp.1).le (by
      rw [abs_of_pos hp.2.1]
      exact (hp.2.2.trans R.far_lt).le)
  have hcylsrc : closedBall (0 : ℂ) 1 ×ˢ Icc (-R.τ) R.τ ⊆ R.chart.source := fun p hp =>
    R.mem_source ((mem_closedBall_zero_iff.1 hp.1).trans (by linarith [R.T_pos]))
      ((abs_le.2 hp.2).trans R.lt.le)
  set X : Set N := R.cylinder ∪ ({x | 0 ≤ R.cut x} \ R.side) ∪ ({x | f x = 0} \ O)
  have hX : IsClosed X := ((((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (R.chart.continuousOn.mono hcylsrc)).isClosed.union (R.isClosed_diff_side hf)).union
      ((isClosed_eq hs.isCompactSide.contMDiff.continuous continuous_const).sdiff
        (R.chart.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hOsrc))
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → e (z, 0) ∉ X := fun z hz => by
    have hzs : (z, (0 : ℝ)) ∈ e.source := hd ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
    rcases hz.lt_or_eq with hlt | heq
    · have hneg : h (e (z, 0)) < 0 := by linarith [(hsign _ hzs).1.2 hlt]
      rintro ((⟨p, hp, hpe⟩ | hr) | hr)
      · refine hneg.not_ge (hpe ▸ (R.isMeridianChart.nonneg_iff (hcylsrc hp)).2 ?_)
        exact mem_closedBall_zero_iff.1 hp.1
      · exact hneg.not_ge (R.isHandleCut.nonneg_of_nonneg R.isMeridianChart hr.1)
      · exact hneg.not_ge (hs.nonneg_subset hr.1.ge).2
    · obtain ⟨w, hw, hwe⟩ : e (z, 0) ∈ α '' sphere 0 1 :=
        hrim' ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq)
      rw [mem_sphere_zero_iff_norm] at hw
      rw [← hwe, hα1 w hw]
      have hs0 := R.eq_zero_of_rim hs (p := (w, R.mid)) hw hmid.le hmT.le
      have hws := hsrc w R.mid hw (by rw [abs_of_pos hm0]; exact hmT.le)
      rintro ((⟨p, hp, hpe⟩ | hr) | hr)
      · rw [R.chart.injOn (hcylsrc hp) hws hpe] at hp
        exact absurd hp.2.2 (not_le.2 hmid)
      · exact hr.2 (hs.nonneg_eq.le hs0.1.ge)
      · exact hr.2 ⟨(w, R.mid), ⟨mem_ball_zero_iff.2 (by linarith [R.T_pos]), hm0, R.mid_lt_far⟩,
          rfl⟩
  set W := e.source ∩ e ⁻¹' Xᶜ
  have hW : IsOpen W := e.isOpen_inter_preimage hX.isOpen_compl
  have hDW : closedBall 0 1 ×ˢ {(0 : ℝ)} ⊆ W := fun p ⟨h1, (h2 : p.2 = 0)⟩ => by
    rw [show p = (p.1, 0) from Prod.ext rfl h2]
    exact ⟨hd ⟨h1, rfl⟩, hdisc _ (mem_closedBall_zero_iff.1 h1)⟩
  -- off the avoided sets the two functions have the same signs
  have hsame : ∀ x ∉ X, (0 < -f x ↔ 0 < -h x) ∧ (-f x = 0 ↔ -h x = 0) := fun x hx => by
    have hoff : 0 ≤ h x → x ∉ R.chart '' slab R.τ := by
      rintro h0 ⟨p, hp, rfl⟩
      exact hx (.inl (.inl ⟨p, ⟨mem_closedBall_zero_iff.2
        ((R.isMeridianChart.nonneg_iff (R.isHandleCut.slab_subset hp)).1 h0), hp.2⟩, rfl⟩))
    have hside : 0 ≤ R.cut x → x ∈ R.side := fun h0 => by
      by_contra hns
      exact hx (.inl (.inr ⟨h0, hns⟩))
    refine ⟨⟨fun hfx => ?_, fun hhx => ?_⟩, ⟨fun hfx => ?_, fun hhx => ?_⟩⟩
    · by_contra! h0
      rw [neg_nonpos] at h0
      have h1 := hoff h0
      have hc : 0 ≤ R.cut x := by
        rcases h0.lt_or_eq with hlt | heq
        · exact ((R.isHandleCut.pos_iff x h1).2 hlt).le
        · exact ((R.isHandleCut.eq_zero_iff x h1).2 heq.symm).ge
      exact (neg_pos.1 hfx).not_ge (hs.nonneg_eq.ge (hside hc))
    · by_contra! h0
      linarith [(hs.nonneg_subset (neg_nonpos.1 h0)).2]
    · rw [neg_eq_zero] at hfx ⊢
      have h0 : R.cut x = 0 := (hs.zeros_eq.le hfx).2
      exact (R.isHandleCut.eq_zero_iff x (hoff (hs.nonneg_subset hfx.ge).2)).1 h0
    · rw [neg_eq_zero] at hhx ⊢
      have h0 : R.cut x = 0 := (R.isHandleCut.eq_zero_iff x (hoff hhx.ge)).2 hhx
      exact hs.eq_zero (hside h0.ge) h0
  have hm : IsMeridianChart (fun x => -f x) (e.restrOpen W hW) :=
    { contMDiffOn := he.mono fun _ hp => hp.1
      contMDiffOn_symm := he'.mono fun _ hx => hx.1
      disc_subset := fun _ hp => ⟨hd hp, hDW hp⟩
      pos_iff := fun p hp => (hsame _ hp.2.2).1.trans (hsign p hp.1).1
      eq_zero_iff := fun p hp => (hsame _ hp.2.2).2.trans (hsign p hp.1).2 }
  obtain ⟨τ, hτ, hsub⟩ := exists_slab_subset (e.restrOpen W hW).open_source hm.disc_subset
  obtain ⟨g, hg⟩ := hm.exists_isHandleCut hs.isCompactSide.contMDiff.neg
    (fun x hx hd0 => hs.isCompactSide.regular x (neg_eq_zero.1 hx) (by
      rw [show (fun y => -f y) = -f from rfl, mfderiv_neg] at hd0
      exact neg_eq_zero.1 hd0)) hτ (hsub τ le_rfl)
  have htarget : ∀ x ∈ (e.restrOpen W hW).target, x ∉ X := fun x hx => by
    have := ((e.restrOpen W hW).map_target hx).2.2
    rwa [mem_preimage, show e ((e.restrOpen W hW).symm x) = x from
      (e.restrOpen W hW).right_inv hx] at this
  refine ⟨⟨e.restrOpen W hW, τ, g, hm, hg, ?_, ?_, ?_, ?_⟩⟩
  · refine hrim'.trans (image_congr fun z hz => hα1 z (mem_sphere_zero_iff_norm.1 hz))
  · exact disjoint_left.2 fun x hx hc => htarget x hx (.inl (.inl hc))
  · exact disjoint_left.2 fun x hx hc => htarget x hx (.inl (.inr hc))
  · rintro x ⟨hx, hfx⟩
    by_contra hcap
    refine htarget x hx (.inr ⟨hfx, fun ⟨p, hp, hpx⟩ => hcap ⟨p, ⟨hp.2.1, hp.2.2, ?_⟩, hpx⟩⟩)
    exact (R.isHandleCut.eq_zero_iff_chart p (hOsrc hp)).1 (hpx ▸ (hs.zeros_eq.le hfx).2)

end WaldhausenSphere.ReducingCut
