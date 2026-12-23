/-
The smooth segments of a net between finitely many of its points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Segments of nets

Away from finitely many points a net is, near each point, a smooth arc.  Hence each of its parts
between these points is one smooth regular curve with both ends among them.

## Main definitions

* `DefectTQFT.Net.ArcChart G O μ ν p q`: in `O` the set `G` is the smooth arc `μ`.
* `DefectTQFT.Net.IsRegularArc γ`: smooth regular curves injective on the interval.

## Main results

* `DefectTQFT.Net.ArcChart.exists_extension`: an arc which ends in a chart is continued.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

/-- A smooth increasing function continued to a prescribed larger value at the end `b`. -/
theorem exists_increasing_continuation {φ : ℝ → ℝ} {a m b v : ℝ} (ham : a < m) (hmb : m < b)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a m ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ s ∈ U, 0 < deriv φ s) (hv : φ m < v) :
    ∃ ψ : ℝ → ℝ, (∀ s ≤ a, ψ s = φ s) ∧ ψ b = v ∧ (∀ s ∈ Icc a b, ContDiffAt ℝ ∞ ψ s ∧ 0 < deriv ψ s) := by
  set c := (v - φ m) / (b - a) with hc
  have hc0 : 0 < c := div_pos (sub_pos.2 hv) (by linarith)
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - a) / (m - a)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  set L : ℝ → ℝ := fun s => v + c * (s - b) with hL
  have hLs : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨fun s => φ s * (1 - χ s) + χ s * L s, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have : χ s = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩))
    simp [this]
  · have : χ b = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div₀ (by linarith)).2 (by linarith))
    simp [this, hL]
  · by_cases hsm : s ≤ m
    · have hsU : s ∈ U := hsub ⟨hs.1, hsm⟩
      have hφd : ContDiffAt ℝ ∞ φ s := hφ.contDiffAt (hU.mem_nhds hsU)
      refine ⟨(hφd.mul (contDiffAt_const.sub hχs.contDiffAt)).add
        (hχs.contDiffAt.mul hLs.contDiffAt), ?_⟩
      have hdφ := (hφd.differentiableAt (by simp)).hasDerivAt
      have hdχ := (hχs.differentiable (by simp) s).hasDerivAt
      have hdL : HasDerivAt L c s := by
        simpa [hL] using ((hasDerivAt_id s).sub_const b).const_mul c |>.const_add v
      rw [show (fun s => φ s * (1 - χ s) + χ s * L s) = φ * (fun x => 1 - χ x) + χ * L from rfl,
        ((hdφ.mul (hdχ.const_sub 1)).add (hdχ.mul hdL)).deriv]
      have hχ' : 0 ≤ deriv χ s :=
        (Real.smoothTransition.monotone.comp fun x y (h : x ≤ y) => by
          gcongr).deriv_nonneg
      have hχ0 : 0 ≤ χ s := Real.smoothTransition.nonneg _
      have hχ1 : χ s ≤ 1 := Real.smoothTransition.le_one _
      have hmono : φ s ≤ φ m := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a m) (hφ.continuousOn.mono hsub) ?_ ?_
          ⟨hs.1, hsm⟩ (right_mem_Icc.2 ham.le) hsm
        · exact (hφ.differentiableOn (by simp)).mono (interior_subset.trans hsub)
        · exact fun x hx => (hpos x (hsub (interior_subset hx))).le
      have hgap : φ s ≤ L s := by
        have h1 : c * (b - s) ≤ v - φ m := by
          calc c * (b - s) ≤ c * (b - a) := by gcongr; linarith [hs.1]
            _ = v - φ m := by rw [hc, div_mul_cancel₀]; linarith
        simp only [hL]
        linarith
      rcases hχ1.lt_or_eq with hlt | heq
      · nlinarith [hpos s hsU, mul_nonneg hχ' (sub_nonneg.2 hgap), mul_nonneg hχ0 hc0.le,
          mul_pos (hpos s hsU) (sub_pos.2 hlt)]
      · rw [heq]
        nlinarith [mul_nonneg hχ' (sub_nonneg.2 hgap), hc0]
    · push Not at hsm
      have hev : (fun s => φ s * (1 - χ s) + χ s * L s) =ᶠ[𝓝 s] L := by
        filter_upwards [lt_mem_nhds hsm] with y hy
        have : χ y = 1 := Real.smoothTransition.one_of_one_le
          ((one_le_div₀ (by linarith)).2 (by linarith))
        simp [this]
      refine ⟨hLs.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq]
      have hdL : HasDerivAt L c s := by
        simpa [hL] using ((hasDerivAt_id s).sub_const b).const_mul c |>.const_add v
      rwa [hdL.deriv]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The velocity of a curve with its parameter changed. -/
theorem mfderivWithin_comp_apply_one {μ : ℝ → X} {ψ : ℝ → ℝ} {s : ℝ} {d : ℝ} {I J : Set ℝ}
    (hμ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) μ J (ψ s)) (hψ : HasDerivWithinAt ψ d I s)
    (hIJ : ψ ⁻¹' J ∈ 𝓝[I] s) (hI : UniqueDiffWithinAt ℝ I s) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (μ ∘ ψ) I s 1 =
      d • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ J (ψ s) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  have hc := HasMFDerivWithinAt.mono_of_mem_nhdsWithin
    (HasMFDerivWithinAt.comp (u := J) s hμ.hasMFDerivWithinAt
      (hψ.hasFDerivWithinAt.hasMFDerivWithinAt.mono inter_subset_left)
      (inter_subset_right : I ∩ ψ ⁻¹' J ⊆ _)) (inter_mem self_mem_nhdsWithin hIJ)
  rw [hc.mfderivWithin hI.uniqueMDiffWithinAt]
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ J (ψ s)
  show L (ContinuousLinearMap.toSpanSingleton ℝ d (1 : ℝ)) = d • L 1
  rw [← map_smul]
  simp

/-- In the open set `O` the set `G` is the smooth arc `μ` on `(p, q)`, with the parameter `ν`. -/
structure ArcChart (G O : Set X) (μ : ℝ → X) (ν : X → ℝ) (p q : ℝ) : Prop where
  lt : p < q
  isOpen : IsOpen O
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ μ (Icc p q)
  regular : ∀ u ∈ Icc p q, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ (Icc p q) u 1 ≠ 0
  smooth_inv : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ν O
  left_inv : ∀ u ∈ Icc p q, ν (μ u) = u
  inter_eq : G ∩ O = μ '' Ioo p q

/-- A smooth regular curve on the interval, injective save that its ends may agree. -/
structure IsRegularArc (γ : ℝ → X) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)
  regular : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) s 1 ≠ 0
  injOn_Ico : InjOn γ (Ico 0 1)
  injOn_Ioc : InjOn γ (Ioc 0 1)

namespace ArcChart

variable {G O : Set X} {μ : ℝ → X} {ν : X → ℝ} {p q : ℝ} (h : ArcChart G O μ ν p q)
include h

theorem mem_iff {x : X} : x ∈ G ∩ O ↔ ν x ∈ Ioo p q ∧ μ (ν x) = x ∧ x ∈ O := by
  refine ⟨fun hx => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := h.inter_eq ▸ hx
    rw [h.left_inv u (Ioo_subset_Icc_self hu)]
    exact ⟨hu, rfl, hx.2⟩
  · rw [h.inter_eq]
    exact ⟨_, h1, h2⟩

theorem map_mem {u : ℝ} (hu : u ∈ Ioo p q) : μ u ∈ G ∩ O := h.inter_eq ▸ mem_image_of_mem μ hu

/-- Along a regular curve of `G` in the chart the parameter has a non-zero derivative. -/
theorem deriv_ne_zero {γ : ℝ → X} (hγ : IsRegularArc γ) (hG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hO : γ s ∈ O) :
    derivWithin (ν ∘ γ) (Icc 0 1) s ≠ 0 := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  obtain ⟨hu, -, -⟩ := h.mem_iff.1 ⟨hG s hs, hO⟩
  have hu' : ν (γ s) ∈ Icc p q := Ioo_subset_Icc_self hu
  have hφd := (contMDiffWithinAt_iff_contDiffWithinAt.1
    ((h.smooth_inv.contMDiffAt (h.isOpen.mem_nhds hO)).comp_contMDiffWithinAt s
      (hγ.smooth s hs'))).differentiableWithinAt (by simp) |>.hasDerivWithinAt
  intro hzero
  rw [hzero] at hφd
  refine hγ.regular s hs' ?_
  -- near `s` the curve is the arc at its parameter
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] s, t ∈ Ioc (0 : ℝ) 1 ∧ γ t ∈ O := by
    filter_upwards [(hγ.smooth.continuousOn s hs').preimage_mem_nhdsWithin
        (h.isOpen.mem_nhds hO), mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.1),
      self_mem_nhdsWithin] with t h1 h2 h3
    exact ⟨⟨h2, h3.2⟩, h1⟩
  have hpre : (ν ∘ γ) ⁻¹' Icc p q ∈ 𝓝[Icc 0 1] s := by
    filter_upwards [hev] with t ht
    exact Ioo_subset_Icc_self (h.mem_iff.1 ⟨hG t ht.1, ht.2⟩).1
  have he : γ =ᶠ[𝓝[Icc 0 1] s] μ ∘ ν ∘ γ := by
    filter_upwards [hev] with t ht
    exact (h.mem_iff.1 ⟨hG t ht.1, ht.2⟩).2.1.symm
  rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hs')]
  exact (mfderivWithin_comp_apply_one (ψ := ν ∘ γ)
    ((h.smooth _ hu').mdifferentiableWithinAt (by simp)) hφd hpre
    (uniqueDiffOn_Icc zero_lt_one s hs')).trans (zero_smul ℝ _)

/-- Both sides of an inner point of the curve are covered by it. -/
theorem preimage_mem_nhds {γ : ℝ → X} (hγ : IsRegularArc γ) (hG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hO : γ s ∈ O) : μ ⁻¹' (γ '' Ioo 0 1) ∈ 𝓝 (ν (γ s)) := by
  have hs' := Ioo_subset_Icc_self hs
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hcd : ContDiffAt ℝ ∞ (ν ∘ γ) s := (contMDiffWithinAt_iff_contDiffWithinAt.1
    ((h.smooth_inv.contMDiffAt (h.isOpen.mem_nhds hO)).comp_contMDiffWithinAt s
      (hγ.smooth s hs'))).contDiffAt hI
  have hd0 : deriv (ν ∘ γ) s ≠ 0 := by
    rw [← derivWithin_of_mem_nhds hI]
    exact h.deriv_ne_zero hγ hG ⟨hs.1, hs.2.le⟩ hO
  show _ ∈ 𝓝 ((ν ∘ γ) s)
  rw [← (hcd.hasStrictDerivAt (by simp)).map_nhds_eq hd0, mem_map]
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,
    (hγ.smooth.continuousOn.continuousAt hI).preimage_mem_nhds (h.isOpen.mem_nhds hO)]
    with t ht htO
  exact ⟨t, ht, (h.mem_iff.1 ⟨hG t (Ioo_subset_Ioc_self ht), htO⟩).2.1.symm⟩

/-- The same arc backwards. -/
theorem neg : ArcChart G O (fun u => μ (-u)) (fun x => -ν x) (-q) (-p) := by
  have hmaps : MapsTo (fun u : ℝ => -u) (Icc (-q) (-p)) (Icc p q) := fun u hu =>
    ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  refine ⟨neg_lt_neg h.lt, h.isOpen, h.smooth.comp (contMDiffOn_id.neg) hmaps, fun u hu => ?_,
    h.smooth_inv.neg, fun u hu => ?_, ?_⟩
  · have h1 := ((h.smooth _ (hmaps hu)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) (Icc (-q) (-p)) u
        (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id u).neg.hasMFDerivAt.hasMFDerivWithinAt
    erw [(h1.comp u h2 hmaps).mfderivWithin
      (uniqueDiffOn_Icc (neg_lt_neg h.lt) u hu).uniqueMDiffWithinAt]
    intro hz
    refine h.regular (-u) (hmaps hu) ?_
    have h3 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ (Icc p q) (-u) (-1 : ℝ) = 0 := hz
    exact neg_eq_zero.1
      (((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ (Icc p q) (-u)).map_neg 1).symm.trans h3)
  · rw [h.left_inv _ (hmaps hu), neg_neg]
  · rw [h.inter_eq]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, ⟨neg_lt_neg hu.2, neg_lt_neg hu.1⟩, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, ⟨lt_neg.1 hu.2, neg_lt.1 hu.1⟩, rfl⟩

/-- **Continuation.** An arc of `G` which ends in the chart at the parameter `u₀`, running
upwards, fills the chart up to `u₀`, misses it beyond and can be continued to any larger
parameter. -/
theorem exists_extension [T2Space X] {γ : ℝ → X} (hγ : IsRegularArc γ) (hne : γ 0 ≠ γ 1)
    (hG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G) (h0 : γ 0 ∉ O) {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Ioo p q)
    (h1 : γ 1 = μ u₀) (hup : 0 < derivWithin (ν ∘ γ) (Icc 0 1) 1) (hu₁ : u₁ ∈ Ioc u₀ q)
    (hend : u₁ = q → μ q ∉ γ '' Ioc 0 1) :
    μ '' Ioc p u₀ ⊆ γ '' Icc 0 1 ∧ (u₁ < q → μ u₁ ∉ γ '' Icc 0 1) ∧
      ∃ Γ : ℝ → X, IsRegularArc Γ ∧ Γ 0 = γ 0 ∧ Γ 1 = μ u₁ ∧
        Γ '' Icc 0 1 = γ '' Icc 0 1 ∪ μ '' Icc u₀ u₁ ∧
        (∃ m > (0 : ℝ), EqOn Γ γ (Icc 0 m)) ∧ ∀ s ∈ Ioo (0 : ℝ) 1, Γ s ∈ G := by
  set φ : ℝ → ℝ := ν ∘ γ with hφ
  have hinj : InjOn γ (Icc 0 1) := by
    intro s hs t ht he
    rcases hs.2.eq_or_lt with hs1 | hs1 <;> rcases ht.2.eq_or_lt with ht1 | ht1
    · rw [hs1, ht1]
    · subst hs1
      rcases ht.1.eq_or_lt with ht0 | ht0
      · exact absurd (ht0 ▸ he).symm hne
      · exact hγ.injOn_Ioc ⟨zero_lt_one, le_rfl⟩ ⟨ht0, ht.2⟩ he
    · subst ht1
      rcases hs.1.eq_or_lt with hs0 | hs0
      · exact absurd (hs0 ▸ he) hne
      · exact hγ.injOn_Ioc ⟨hs0, hs.2⟩ ⟨zero_lt_one, le_rfl⟩ he
    · exact hγ.injOn_Ico ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ he
  have hγc := hγ.smooth.continuousOn
  have hu₀G := h.map_mem hu₀
  have hφ1 : φ 1 = u₀ := by
    show ν (γ 1) = u₀
    rw [h1, h.left_inv u₀ (Ioo_subset_Icc_self hu₀)]
  have hsm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O → ContDiffWithinAt ℝ ∞ φ (Icc 0 1) s := fun s hs hO =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((h.smooth_inv.contMDiffAt (h.isOpen.mem_nhds hO)).comp_contMDiffWithinAt s (hγ.smooth s hs))
  -- a final interval inside the chart on which the parameter increases
  obtain ⟨δ, hδ, hδ1, hlast⟩ : ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ s ∈ Icc (1 - δ) 1,
      γ s ∈ O ∧ 0 < derivWithin φ (Icc 0 1) s := by
    have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨V, hV, hVs⟩ := (hsm 1 hs1 (h1 ▸ hu₀G.2)).contDiffOn' (m := 1) (by simp) (by simp)
    have hd : ContinuousWithinAt (derivWithin φ (Icc 0 1)) (Icc 0 1) 1 := by
      have hOn : ContDiffOn ℝ 1 φ (Icc 0 1 ∩ V) := by
        simpa [insert_eq_of_mem hs1] using hVs.2
      have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ V) := (uniqueDiffOn_Icc zero_lt_one).inter hV
      have := hOn.continuousOn_derivWithin hu le_rfl 1 ⟨hs1, hVs.1⟩
      refine (this.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hVs.1)))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hVs.1)] with y hy
        exact (derivWithin_inter (hV.mem_nhds hy)).symm
      · exact (derivWithin_inter (hV.mem_nhds hVs.1)).symm
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem
      ((hγc 1 hs1).preimage_mem_nhdsWithin (h.isOpen.mem_nhds (h1 ▸ hu₀G.2)))
      (hd.eventually_const_lt hup))
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun s hs => hεs ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (ε / 2) (1 / 2 : ℝ)]
    · exact ⟨by linarith [hs.1, min_le_right (ε / 2) (1 / 2 : ℝ)], hs.2⟩
  have hderiv : ∀ s ∈ Ioo (1 - δ) 1, ContDiffAt ℝ ∞ φ s ∧ 0 < deriv φ s := fun s hs => by
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) hs.2
    refine ⟨(hsm s ⟨by linarith [hs.1], hs.2.le⟩
      (hlast s (Ioo_subset_Icc_self hs)).1).contDiffAt hI, ?_⟩
    rw [← derivWithin_of_mem_nhds hI]
    exact (hlast s (Ioo_subset_Icc_self hs)).2
  have hmono : StrictMonoOn φ (Icc (1 - δ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
    · exact ((hsm s ⟨by linarith [hs.1], hs.2⟩ (hlast s hs).1).continuousWithinAt).mono
        (Icc_subset_Icc_left (by linarith))
    · rw [interior_Icc] at hs
      exact (hderiv s hs).2
  set S : Set ℝ := {u | μ u ∈ γ '' Icc 0 1} with hS
  have hSclosed : ∀ u ∈ Ioo p q, u ∈ closure (S ∩ Ioo p q) → u ∈ S := by
    intro u hu hcl
    have hc : ContinuousAt μ u :=
      (h.smooth.continuousOn u (Ioo_subset_Icc_self hu)).continuousAt (Icc_mem_nhds hu.1 hu.2)
    exact (isCompact_Icc.image_of_continuousOn hγc).isClosed.closure_eq.subset
      (hc.continuousWithinAt.mem_closure hcl fun y hy => hy.1)
  -- both sides of an inner point of the arc are covered
  have hSopen : ∀ u ∈ S ∩ Ioo p q, u ≠ u₀ → S ∈ 𝓝 u := by
    rintro u ⟨⟨s, hs, hsu⟩, hu⟩ hune
    have hO : γ s ∈ O := hsu ▸ (h.map_mem hu).2
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h' => h0 (h' ▸ hO)
    have hφs : φ s = u := by
      show ν (γ s) = u
      rw [hsu, h.left_inv u (Ioo_subset_Icc_self hu)]
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h' => hune (by rw [← hφs, h', hφ1])
    exact mem_of_superset (hφs ▸ h.preimage_mem_nhds hγ hG ⟨hs0, hs1⟩ hO)
      (preimage_mono (image_mono Ioo_subset_Icc_self))
  have hnear : ∀ s ∈ Icc (1 - δ) 1, μ (φ s) = γ s ∧ φ s ∈ Ioo p q := fun s hs => by
    obtain ⟨a, b, -⟩ := h.mem_iff.1 ⟨hG s ⟨by linarith [hs.1], hs.2⟩, (hlast s hs).1⟩
    exact ⟨b, a⟩
  have hleft : μ '' Ioc p u₀ ⊆ γ '' Icc 0 1 := by
    have hlo : φ (1 - δ) < u₀ := hφ1 ▸
      hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    have hpre := (hnear (1 - δ) (left_mem_Icc.2 (by linarith)))
    have hsub : Ioo p u₀ ⊆ S := by
      refine isPreconnected_Ioo.subset_of_closure_inter_subset (u := interior (S ∩ Ioo p u₀))
        isOpen_interior ⟨φ (1 - δ), ⟨hpre.2.1, hlo⟩, ?_⟩ ?_ |>.trans
        (interior_subset.trans inter_subset_left)
      · rw [mem_interior_iff_mem_nhds]
        refine inter_mem (hSopen _ ⟨⟨_, ⟨by linarith, by linarith⟩, hpre.1.symm⟩, hpre.2⟩ hlo.ne)
          (Ioo_mem_nhds hpre.2.1 hlo)
      · rintro u ⟨hu, hu'⟩
        have huq : u ∈ Ioo p q := ⟨hu'.1, hu'.2.trans hu₀.2⟩
        have huS : u ∈ S := hSclosed u huq (closure_mono (interior_subset.trans
          (inter_subset_inter_right _ (Ioo_subset_Ioo_right hu₀.2.le))) hu)
        exact mem_interior_iff_mem_nhds.2
          (inter_mem (hSopen u ⟨huS, huq⟩ hu'.2.ne) (Ioo_mem_nhds hu'.1 hu'.2))
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
    · exact hsub ⟨hu.1, hlt⟩
  have hright : ∀ u ∈ Ioo u₀ q, u ∉ S := by
    intro u hu huS
    have hu' : u ∈ Ioo p q := ⟨hu₀.1.trans hu.1, hu.2⟩
    have hsub : Ioo u₀ q ⊆ S := by
      refine isPreconnected_Ioo.subset_of_closure_inter_subset (u := interior (S ∩ Ioo u₀ q))
        isOpen_interior ⟨u, hu, mem_interior_iff_mem_nhds.2
          (inter_mem (hSopen u ⟨huS, hu'⟩ hu.1.ne') (Ioo_mem_nhds hu.1 hu.2))⟩ ?_ |>.trans
        (interior_subset.trans inter_subset_left)
      rintro v ⟨hv, hv'⟩
      have hvq : v ∈ Ioo p q := ⟨hu₀.1.trans hv'.1, hv'.2⟩
      have hvS : v ∈ S := hSclosed v hvq (closure_mono (interior_subset.trans
        (inter_subset_inter_right _ (Ioo_subset_Ioo_left hu₀.1.le))) hv)
      exact mem_interior_iff_mem_nhds.2
        (inter_mem (hSopen v ⟨hvS, hvq⟩ hv'.1.ne') (Ioo_mem_nhds hv'.1 hv'.2))
    -- the parameters of points just beyond would tend to the end
    have hK : IsClosed (γ '' Icc 0 (1 - δ)) := (isCompact_Icc.image_of_continuousOn
      (hγc.mono (Icc_subset_Icc_right (by linarith)))).isClosed
    have hcμ : ContinuousAt μ u₀ :=
      (h.smooth.continuousOn u₀ (Ioo_subset_Icc_self hu₀)).continuousAt
        (Icc_mem_nhds hu₀.1 hu₀.2)
    have hout : μ u₀ ∉ γ '' Icc 0 (1 - δ) := by
      rintro ⟨s, hs, he⟩
      linarith [hinj ⟨hs.1, by linarith [hs.2]⟩ (right_mem_Icc.2 zero_le_one) (he.trans h1.symm),
        hs.2]
    obtain ⟨v, hv, hvn⟩ := ((nhdsGT_basis_Ioc u₀).mem_iff.1
      (mem_nhdsWithin_of_mem_nhds (inter_mem (hcμ.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hout))
        (Iio_mem_nhds hu₀.2))))
    have hvm := hvn ⟨hv, le_rfl⟩
    obtain ⟨s, hs, he⟩ := hsub ⟨hv, hvm.2⟩
    have hsδ : s ∈ Icc (1 - δ) 1 := ⟨le_of_not_ge fun hle => hvm.1 ⟨s, ⟨hs.1, hle⟩, he⟩, hs.2⟩
    have hφv : φ s = v := by
      show ν (γ s) = v
      rw [he, h.left_inv v ⟨(hu₀.1.trans hv).le, hvm.2.le⟩]
    linarith [hφ1 ▸ hmono.monotoneOn hsδ (right_mem_Icc.2 (by linarith)) hsδ.2, hφv]
  refine ⟨hleft, fun hlt => hright u₁ ⟨hu₁.1, hlt⟩, ?_⟩
  -- the continuation
  obtain ⟨ψ, hψeq, hψ1, hψ⟩ := exists_increasing_continuation (φ := φ) (a := 1 - δ / 2)
    (m := 1 - δ / 4) (b := 1) (v := u₁) (by linarith) (by linarith) isOpen_Ioo
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩ : Icc _ _ ⊆ Ioo (1 - δ) 1)
    (fun s hs => (hderiv s hs).1.contDiffWithinAt) (fun s hs => (hderiv s hs).2)
    ((hφ1 ▸ hmono ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
      (by linarith : 1 - δ / 4 < 1)).trans hu₁.1)
  have hψmono : StrictMonoOn ψ (Icc (1 - δ / 2) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hψ s hs).1.continuousAt.continuousWithinAt) fun s hs => ?_
    exact (hψ s (interior_subset hs)).2
  have ha : φ (1 - δ / 2) ∈ Ioo p u₀ :=
    ⟨(hnear _ ⟨by linarith, by linarith⟩).2.1, hφ1 ▸
      hmono ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith)) (by linarith)⟩
  have hψI : ∀ s ∈ Icc (1 - δ / 2) 1, ψ s ∈ Icc (φ (1 - δ / 2)) u₁ := fun s hs =>
    ⟨hψeq _ le_rfl ▸ hψmono.monotoneOn (left_mem_Icc.2 (by linarith)) hs hs.1,
      hψ1 ▸ hψmono.monotoneOn hs (right_mem_Icc.2 (by linarith)) hs.2⟩
  have hψq : ∀ s ∈ Icc (1 - δ / 2) 1, ψ s ∈ Icc p q := fun s hs =>
    ⟨ha.1.le.trans (hψI s hs).1, (hψI s hs).2.trans hu₁.2⟩
  set Γ : ℝ → X := fun s => if s ≤ 1 - δ / 2 then γ s else μ (ψ s) with hΓ
  have hΓlow : ∀ s ≤ 1 - δ / 2, Γ s = γ s := fun s hs => by simp [hΓ, hs]
  have hΓhigh : ∀ s, 1 - δ < s → s ≤ 1 → Γ s = μ (ψ s) := by
    intro s hs hs1
    by_cases hle : s ≤ 1 - δ / 2
    · rw [hΓlow s hle, hψeq s hle]
      exact (hnear s ⟨hs.le, hs1⟩).1.symm
    · simp [hΓ, hle]
  have hψq' : ∀ s ∈ Ioc (1 - δ) 1, ψ s ∈ Icc p q := fun s hs => by
    by_cases hle : s ≤ 1 - δ / 2
    · rw [hψeq s hle]
      exact Ioo_subset_Icc_self (hnear s (Ioc_subset_Icc_self hs)).2
    · exact hψq s ⟨by linarith, hs.2⟩
  have hψd : ∀ s ∈ Ioc (1 - δ) 1, ContDiffAt ℝ ∞ ψ s ∧ deriv ψ s ≠ 0 := fun s hs => by
    by_cases hle : s < 1 - δ / 2
    · have he : ψ =ᶠ[𝓝 s] φ := by
        filter_upwards [Iio_mem_nhds hle] with y hy
        exact hψeq y (le_of_lt hy)
      have hd := hderiv s ⟨hs.1, by linarith⟩
      exact ⟨hd.1.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hd.2.ne'⟩
    · exact ⟨(hψ s ⟨not_lt.1 hle, hs.2⟩).1, (hψ s ⟨not_lt.1 hle, hs.2⟩).2.ne'⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ Γ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) Γ (Icc 0 1) s 1 ≠ 0 := by
    refine forall₂_and.1 fun s hs => ?_
    by_cases hlt : s < 1 - δ / 2
    · have he : Γ =ᶠ[𝓝[Icc 0 1] s] γ := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with y hy
        exact hΓlow y (le_of_lt hy)
      refine ⟨(hγ.smooth s hs).congr_of_eventuallyEq he (hΓlow s hlt.le), ?_⟩
      rw [he.mfderivWithin_eq (hΓlow s hlt.le)]
      exact hγ.regular s hs
    · have hs' : s ∈ Ioc (1 - δ) 1 := ⟨by linarith [not_lt.1 hlt], hs.2⟩
      have he : Γ =ᶠ[𝓝[Icc 0 1] s] μ ∘ ψ := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs'.1), self_mem_nhdsWithin]
          with y hy hy'
        exact hΓhigh y hy hy'.2
      have hpre : ψ ⁻¹' Icc p q ∈ 𝓝[Icc 0 1] s := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs'.1), self_mem_nhdsWithin]
          with y hy hy'
        exact hψq' y ⟨hy, hy'.2⟩
      refine ⟨((ContMDiffWithinAt.comp' s (h.smooth _ (hψq' s hs'))
        (hψd s hs').1.contMDiffAt.contMDiffWithinAt).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin hpre)).congr_of_eventuallyEq he
          (he.self_of_nhdsWithin hs), ?_⟩
      rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hs)]
      intro hz
      exact (smul_eq_zero.1 ((mfderivWithin_comp_apply_one (μ := μ) (ψ := ψ)
        ((h.smooth _ (hψq' s hs')).mdifferentiableWithinAt (by simp))
        ((hψd s hs').1.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt hpre
        (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans hz)).elim (hψd s hs').2
        (h.regular _ (hψq' s hs'))
  have himg : Γ '' Icc 0 1 = γ '' Icc 0 1 ∪ μ '' Icc u₀ u₁ := by
    have hψim : ψ '' Icc (1 - δ / 2) 1 = Icc (φ (1 - δ / 2)) u₁ := by
      refine Subset.antisymm (image_subset_iff.2 hψI) ?_
      have := intermediate_value_Icc (by linarith : 1 - δ / 2 ≤ 1)
        fun s hs => (hψ s hs).1.continuousAt.continuousWithinAt
      rwa [hψeq _ le_rfl, hψ1] at this
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hle : s ≤ 1 - δ / 2
      · exact Or.inl ⟨s, hs, (hΓlow s hle).symm⟩
      · rw [hΓhigh s (by linarith) hs.2]
        rcases le_total u₀ (ψ s) with hge | hge
        · exact Or.inr ⟨_, ⟨hge, (hψI s ⟨by linarith, hs.2⟩).2⟩, rfl⟩
        · exact Or.inl (hleft ⟨_, ⟨ha.1.trans_le (hψI s ⟨by linarith, hs.2⟩).1, hge⟩, rfl⟩)
    · rintro (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩)
      · by_cases hle : s ≤ 1 - δ / 2
        · exact ⟨s, hs, hΓlow s hle⟩
        · have hsδ : s ∈ Icc (1 - δ) 1 := ⟨by linarith, hs.2⟩
          obtain ⟨t, ht, hte⟩ : φ s ∈ ψ '' Icc (1 - δ / 2) 1 := hψim ▸
            ⟨hmono.monotoneOn ⟨by linarith, by linarith⟩ hsδ (by linarith),
              (hφ1 ▸ hmono.monotoneOn hsδ (right_mem_Icc.2 (by linarith)) hs.2).trans hu₁.1.le⟩
          refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
          rw [hΓhigh t (by linarith [ht.1]) ht.2, hte]
          exact (hnear s hsδ).1
      · obtain ⟨t, ht, hte⟩ : u ∈ ψ '' Icc (1 - δ / 2) 1 :=
          hψim ▸ ⟨ha.2.le.trans hu.1, hu.2⟩
        exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, by rw [hΓhigh t (by linarith [ht.1]) ht.2, hte]⟩
  have hΓ1 : Γ 1 = μ u₁ := by rw [hΓhigh 1 (by linarith) le_rfl, hψ1]
  have hμinj : InjOn μ (Icc p q) := fun a ha b hb he => by
    rw [← h.left_inv a ha, he, h.left_inv b hb]
  -- a point of the old part is no point of the new part
  have hmix : ∀ s, 0 ≤ s → s ≤ 1 - δ / 2 → ∀ t, 1 - δ / 2 < t → t ≤ 1 →
      Γ s = Γ t → s = 0 ∧ t = 1 := by
    intro s hs0 hsa t hta ht1 he
    rw [hΓlow s hsa, hΓhigh t (by linarith) ht1] at he
    have hψt : φ (1 - δ / 2) < ψ t := hψeq _ le_rfl ▸
      hψmono (left_mem_Icc.2 (by linarith)) ⟨hta.le, ht1⟩ hta
    have hψt' := hψI t ⟨hta.le, ht1⟩
    by_cases htq : ψ t < q
    · exfalso
      have htI : ψ t ∈ Ioo p q := ⟨ha.1.trans hψt, htq⟩
      rcases le_or_gt (ψ t) u₀ with hle | hgt
      · obtain ⟨r, hr, hre⟩ : ψ t ∈ φ '' Icc (1 - δ / 2) 1 := by
          refine intermediate_value_Icc (by linarith) (fun r hr => ?_)
            ⟨hψt.le, hφ1.symm ▸ hle⟩
          exact ((hsm r ⟨by linarith [hr.1], hr.2⟩ (hlast r ⟨by linarith [hr.1], hr.2⟩).1)
            |>.continuousWithinAt).mono (Icc_subset_Icc_left (by linarith))
        have hrδ : r ∈ Icc (1 - δ) 1 := ⟨by linarith [hr.1], hr.2⟩
        have hsr : s = r := hinj ⟨hs0, by linarith⟩ ⟨by linarith [hr.1], hr.2⟩
          (by rw [he, ← hre, (hnear r hrδ).1])
        have hra : r = 1 - δ / 2 := le_antisymm (hsr ▸ hsa) hr.1
        rw [hra] at hre
        exact hψt.ne hre
      · exact hright _ ⟨hgt, htq⟩ ⟨s, ⟨hs0, by linarith⟩, he⟩
    · have hψq1 : ψ t = q := le_antisymm (hψt'.2.trans hu₁.2) (not_lt.1 htq)
      have hu₁q : u₁ = q := le_antisymm hu₁.2 (hψq1 ▸ hψt'.2)
      refine ⟨le_antisymm (not_lt.1 fun hs' => ?_) hs0, le_antisymm ht1 (not_lt.1 fun ht' => ?_)⟩
      · exact hend hu₁q ⟨s, ⟨hs', by linarith⟩, by rw [he, hψq1]⟩
      · have := hψmono ⟨hta.le, ht1⟩ (right_mem_Icc.2 (by linarith)) ht'
        rw [hψ1, hu₁q, hψq1] at this
        exact lt_irrefl _ this
  have hΓinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s = Γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (t = 0 ∧ s = 1) := by
    intro s hs t ht he
    by_cases hsa : s ≤ 1 - δ / 2 <;> by_cases hta : t ≤ 1 - δ / 2
    · rw [hΓlow s hsa, hΓlow t hta] at he
      exact Or.inl (hinj hs ht he)
    · exact Or.inr (Or.inl (hmix s hs.1 hsa t (not_le.1 hta) ht.2 he))
    · exact Or.inr (Or.inr (hmix t ht.1 hta s (not_le.1 hsa) hs.2 he.symm))
    · rw [hΓhigh s (by linarith) hs.2, hΓhigh t (by linarith) ht.2] at he
      exact Or.inl (hψmono.injOn ⟨by linarith, hs.2⟩ ⟨by linarith, ht.2⟩
        (hμinj (hψq s ⟨by linarith, hs.2⟩) (hψq t ⟨by linarith, ht.2⟩) he))
  refine ⟨Γ, ⟨hsmooth.1, hsmooth.2, fun s hs t ht he => ?_, fun s hs t ht he => ?_⟩,
    hΓlow 0 (by linarith), hΓ1, himg, ⟨1 - δ / 2, by linarith, fun s hs => hΓlow s hs.2⟩,
    fun s hs => ?_⟩
  · rcases hΓinj s (Ico_subset_Icc_self hs) t (Ico_subset_Icc_self ht) he with h' | h' | h'
    · exact h'
    · linarith [h'.2, ht.2]
    · linarith [h'.2, hs.2]
  · rcases hΓinj s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht) he with h' | h' | h'
    · exact h'
    · linarith [h'.1, hs.1]
    · linarith [h'.1, ht.1]
  · by_cases hle : s ≤ 1 - δ / 2
    · rw [hΓlow s hle]
      exact hG s ⟨hs.1, hs.2.le⟩
    · have hs' : s ∈ Icc (1 - δ / 2) 1 := ⟨by linarith, hs.2.le⟩
      rw [hΓhigh s (by linarith) hs.2.le]
      refine (h.map_mem ⟨ha.1.trans_le (hψI s hs').1, lt_of_lt_of_le ?_ hu₁.2⟩).1
      exact hψ1 ▸ hψmono hs' (right_mem_Icc.2 (by linarith)) hs.2

end ArcChart

end

end DefectTQFT.Net
