import Canon.Lemmas.DiscEmbedding.Good.TraceFilling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Traces of discs with holes

A subset of the open disc which holds everything outside finitely many cores, each in an open
hole, and meets each hole in a preconnected set, is preconnected. Inside a hole it may be given
through the chart.

## Main results

* `DiscEmbedding.isPreconnected_of_holes`: the criterion.
* `DiscEmbedding.Hole.IsGood.isPreconnected_preimage`: preconnected sets seen through a chart.
-/

open Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- A set which outside cores in disjoint open holes is the whole disc, and is preconnected in
each hole, is preconnected. -/
theorem isPreconnected_of_holes {κ : Type*} [Finite κ] {T : Set ℂ} {R core : κ → Set ℂ}
    (hT : T ⊆ ball 0 1) (hR : ∀ k, IsOpen (R k)) (hdisj : Pairwise fun k l => Disjoint (R k) (R l))
    (hclosed : ∀ k, IsClosed (core k)) (hcore : ∀ k, core k ⊆ R k)
    (hout : ∀ x ∈ ball (0 : ℂ) 1, (∀ k, x ∉ core k) → x ∈ T)
    (hhole : ∀ k, IsPreconnected (T ∩ R k)) : IsPreconnected T := by
  classical
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  set c : κ → Bool := fun k => if h : (T ∩ R k).Nonempty then f h.some else false
  have hc : ∀ k, ∀ z ∈ T ∩ R k, f z = c k := fun k z hz => by
    refine Eq.trans ?_ (dif_pos (⟨z, hz⟩ : (T ∩ R k).Nonempty)).symm
    exact (hhole k).constant (hf.mono inter_subset_left) hz (Set.Nonempty.some_mem _)
  set F : ℂ → Bool := fun z => if h : ∃ k, z ∈ R k then c h.choose else f z
  have hFc : ∀ k, ∀ z ∈ R k, F z = c k := fun k z hz => by
    have h : ∃ k, z ∈ R k := ⟨k, hz⟩
    simp only [F, dif_pos h]
    congr 1
    by_contra hne
    exact (hdisj hne).le_bot ⟨h.choose_spec, hz⟩
  have hFf : ∀ z ∈ T, F z = f z := fun z hz => by
    simp only [F]
    split_ifs with h
    · exact (hc _ z ⟨hz, h.choose_spec⟩).symm
    · rfl
  have hF : ContinuousOn F (ball 0 1) := fun z hz => by
    by_cases h : ∃ k, z ∈ R k
    · obtain ⟨k, hk⟩ := h
      refine (ContinuousAt.congr (f := fun _ => c k) continuousAt_const ?_).continuousWithinAt
      filter_upwards [(hR k).mem_nhds hk] with w hw using (hFc k w hw).symm
    · set O := ball (0 : ℂ) 1 \ ⋃ k, core k
      have hO : IsOpen O := isOpen_ball.sdiff (isClosed_iUnion_of_finite hclosed)
      have hOT : O ⊆ T := fun w hw => hout w hw.1 fun k hk => hw.2 (mem_iUnion.2 ⟨k, hk⟩)
      have hzO : z ∈ O := ⟨hz, fun hk => h (by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hk
        exact ⟨k, hcore k hk⟩)⟩
      refine (((hf.mono hOT).continuousAt (hO.mem_nhds hzO)).congr ?_).continuousWithinAt
      filter_upwards [hO.mem_nhds hzO] with w hw using (hFf w (hOT hw)).symm
  rw [← hFf x hx, ← hFf y hy]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.constant hF (hT hx) (hT hy)

namespace Hole.IsGood

variable {ι : Type*} {h : Hole ι}

/-- The inverse of the chart. -/
theorem exists_inverse (hh : h.IsGood) : ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedBall 0 1) ∧
    (∀ y ∈ closedBall (0 : ℂ) 1, ψ y ∈ h.region ∧ h.chart (ψ y) = y) ∧
    ∀ x ∈ h.region, ψ (h.chart x) = x := by
  refine ⟨invFunOn h.chart h.region, ?_, fun y hy => ?_, fun x hx =>
    hh.bijOn.invOn_invFunOn.1 hx⟩
  · refine continuousOn_iff_isClosed.2 fun t ht => ⟨h.chart '' (t ∩ h.region),
      ((hh.isCompact_region.inter_left ht).image hh.contDiff.continuous).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hyt, hy⟩
      exact ⟨⟨_, ⟨hyt, invFunOn_mem (hh.bijOn.surjOn hy)⟩, invFunOn_eq (hh.bijOn.surjOn hy)⟩, hy⟩
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, hy⟩
      exact ⟨show invFunOn h.chart h.region (h.chart x) ∈ t by
        rw [hh.bijOn.invOn_invFunOn.1 hx]; exact hxt, hy⟩
  · exact ⟨invFunOn_mem (hh.bijOn.surjOn hy), invFunOn_eq (hh.bijOn.surjOn hy)⟩

/-- The part of a hole over an open disc is open. -/
theorem isOpen_inter (hh : h.IsGood) {c : ℝ} (hc : c ≤ 1) :
    IsOpen (h.region ∩ h.chart ⁻¹' ball 0 c) := by
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hh.exists_inverse
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hxc⟩ => ?_
  have hd := hh.contDiff.contDiffAt (x := x)
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ h.chart x :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ h.chart x : ℂ →ₗ[ℝ] ℂ)
      (hh.bijective_fderiv x hx)).toContinuousLinearEquiv, by ext v; rfl⟩
  have hs : HasStrictFDerivAt h.chart (L : ℂ →L[ℝ] ℂ) x := by
    rw [hL]; exact hd.hasStrictFDerivAt (by simp)
  set Φ := hs.toOpenPartialHomeomorph h.chart
  have hxΦ : x ∈ Φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hcont : ContinuousAt (fun y => ψ (h.chart y)) x := by
    refine ContinuousAt.comp (g := ψ) ?_ hh.contDiff.continuous.continuousAt
    exact hψ.continuousAt (closedBall_mem_nhds_of_mem (ball_subset_ball hc hxc))
  filter_upwards [Φ.open_source.mem_nhds hxΦ,
    hcont.preimage_mem_nhds (Φ.open_source.mem_nhds (by rwa [hψ2 x hx])),
    hh.contDiff.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hxc)]
    with y hy hψy hyc
  obtain ⟨h1, h2⟩ := hψ1 _ (ball_subset_closedBall (ball_subset_ball hc hyc))
  have : ψ (h.chart y) = y := Φ.injOn hψy hy h2
  exact ⟨this ▸ h1, hyc⟩

/-- A preconnected subset of the open disc is preconnected seen through the chart. -/
theorem isPreconnected_preimage (hh : h.IsGood) {S : Set ℂ} (hS : S ⊆ closedBall 0 1)
    (hc : IsPreconnected S) : IsPreconnected (h.region ∩ h.chart ⁻¹' S) := by
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hh.exists_inverse
  convert hc.image ψ (hψ.mono hS) using 1
  ext x
  constructor
  · exact fun hx => ⟨_, hx.2, hψ2 x hx.1⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hψ1 y (hS hy)
    exact ⟨h1, by rwa [mem_preimage, h2]⟩

end Hole.IsGood

end DiscEmbedding
