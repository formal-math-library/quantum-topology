/-
The levels of the points over marked points on the ends of bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.Cut.CrossingFamily

/-!
# Levels over marked points

An end of a band of a link of a marked surface has exactly one point over the marked points, at
the level `endLevel`.  In a smooth family of such bands this level moves smoothly: the marked
point does not change, the end runs along the boundary with nonzero speed, and the implicit
function theorem applies after the rectangle has been extended across its edges.

## Main results

* `Skein.MarkedBridge.endLevel_spec`, `Skein.MarkedBridge.eq_endLevel`.
* `Skein.MarkedBridge.contDiffOn_endLevel`: the level is smooth in families.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {g : ℝ × ℝ → F × ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- The level on an end with one point over the marked points lies on the end, over a marked
point. -/
theorem endLevel_spec {t : ℝ} (h : ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (g p).1 ∈ B) :
    endLevel B g t ∈ Icc (-1 : ℝ) 1 ∧ (g (t, endLevel B g t)).1 ∈ B := by
  obtain ⟨⟨t', s⟩, ⟨hp, ht, hB⟩, -⟩ := h
  obtain rfl : t' = t := ht
  exact Classical.epsilon_spec (p := fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (g (t', s)).1 ∈ B) ⟨s, hp.2, hB⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- There is no other such level. -/
theorem eq_endLevel {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (g p).1 ∈ B) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hB : (g (t, s)).1 ∈ B) : s = endLevel B g t :=
  congrArg Prod.snd (h.unique (y₁ := (t, s)) (y₂ := (t, endLevel B g t)) ⟨⟨ht, hs⟩, rfl, hB⟩
    ⟨⟨ht, (endLevel_spec h).1⟩, rfl, (endLevel_spec h).2⟩)

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The end runs along the boundary with the speed of the second coordinate of the velocity
across. -/
theorem hasDerivWithinAt_edge (hg : IsRectBand (𝓡∂ 2) g) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    HasDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (g p).1 (g (p.1, s)).1 1)
      ((bandAcross g p).1 1) (Icc (-1) 1) p.2 := by
  have hf := ((hg.smooth.mdifferentiableOn (by simp)) p hp).hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
    Function.comp_id, id_eq] at hf
  exact ((EuclideanSpace.proj (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivWithinAt
      p.2 (hf.comp_hasDerivWithinAt (l := _) p.2
        ((hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _))
        fun s hs => (⟨hp.1, hs⟩ : (p.1, s) ∈ bandRect))

/-- This speed is not zero. -/
theorem bandAcross_end_ne_zero (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) : (bandAcross g p).1 1 ≠ 0 := by
  intro h1
  obtain ⟨h0, h2⟩ := bandAcross_end hg hh hp he
  have e : bandAcross g p = 0 := by
    refine Prod.ext (PiLp.ext fun i => ?_) h2
    fin_cases i
    exacts [h0, h1]
  exact (linearIndependent_bandVel_bandAcross hg hp).ne_zero 1 e

/-- **The level over the marked points moves smoothly in a family.** -/
theorem contDiffOn_endLevel [T2Space F] (hB : B.Finite) {A : ℝ → ℝ × ℝ → F × ℝ}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => A z.1 z.2)
      (univ ×ˢ bandRect))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsRectBand (𝓡∂ 2) (A u))
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ q ∈ bandRect,
      p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (A u p).2 = (A u q).2)
    {t : ℝ} (ht : t = 0 ∨ t = 1)
    (huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (A u p).1 ∈ B) :
    ContDiffOn ℝ ∞ (fun u => endLevel B (A u) t) (Icc 0 1) := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  set s : ℝ → ℝ := fun u => endLevel B (A u) t
  set f : ℝ × ℝ → F := fun z => (A z.1 (t, z.2)).1
  have hι : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1, t, z.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (univ ×ˢ Icc (-1) 1) :=
    contMDiff_fst.comp_contMDiffOn
      (hA.comp hι.contMDiff.contMDiffOn fun z hz => ⟨trivial, htI, hz.2⟩)
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, s u ∈ Icc (-1 : ℝ) 1 ∧ f (u, s u) ∈ B :=
    fun u hu => endLevel_spec (huniq u hu)
  intro u₀ hu₀
  obtain ⟨hs₀, hB₀⟩ := hs u₀ hu₀
  -- away from the level the end keeps off the marked points, for nearby parameters
  have hkeep : ∀ δ > (0 : ℝ), ∀ᶠ u in 𝓝[Icc 0 1] u₀, |s u - s u₀| < δ := by
    intro δ hδ
    set K := Icc (-1 : ℝ) 1 \ Ioo (s u₀ - δ) (s u₀ + δ)
    have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
    have hBc : IsClosed B := hB.isClosed
    have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ K, u ∈ Icc (0 : ℝ) 1 → x ∈ Icc (-1 : ℝ) 1 → f (u, x) ∉ B := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
      have hne : f (u₀, x) ∉ B := fun hxB => by
        have e : x = s u₀ := eq_endLevel htI (huniq u₀ hu₀) hx.1 hxB
        exact hx.2 (e ▸ ⟨by linarith, by linarith⟩)
      have hc := (hf.continuousOn (u₀, x) ⟨trivial, hx.1⟩).preimage_mem_nhdsWithin
        (hBc.isOpen_compl.mem_nhds hne)
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hc] with z hz hz0 hz1
      exact hz ⟨trivial, hz1⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with u hu hu1
    have := fun hK' => hu (s u) hK' hu1 (hs u hu1).1 (hs u hu1).2
    rw [abs_sub_lt_iff]
    by_contra hc
    exact this ⟨(hs u hu1).1, fun h => hc ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hscont : ContinuousWithinAt s (Icc 0 1) u₀ := Metric.tendsto_nhds.2 fun δ hδ => by
    filter_upwards [hkeep δ hδ] with u hu
    rwa [Real.dist_eq]
  -- the marked point does not change
  have hfs : ContinuousWithinAt (fun u => f (u, s u)) (Icc 0 1) u₀ :=
    ContinuousWithinAt.comp (g := f) (f := fun u => (u, s u))
      (hf.continuousOn (u₀, s u₀) ⟨trivial, hs₀⟩) (continuousWithinAt_id.prodMk hscont)
      fun u hu => ⟨trivial, (hs u hu).1⟩
  set b := f (u₀, s u₀) with hbdef
  have hconst : ∀ᶠ u in 𝓝[Icc 0 1] u₀, f (u, s u) = b := by
    have hO : IsOpen (B \ {b})ᶜ := ((hB.subset sdiff_subset).isClosed).isOpen_compl
    filter_upwards [hfs.preimage_mem_nhdsWithin (hO.mem_nhds (show b ∈ (B \ {b})ᶜ from
      fun h => h.2 rfl)), self_mem_nhdsWithin] with u hu hu1
    by_contra hne
    exact hu ⟨(hs u hu1).2, hne⟩
  -- the boundary coordinate on a small box, extended across the edges
  set φ := extChartAt (𝓡∂ 2) b
  obtain ⟨δ, hδ, hbox⟩ : ∃ δ > 0, ∀ z ∈ (Icc (u₀ - δ) (u₀ + δ) ×ˢ
      Icc (s u₀ - δ) (s u₀ + δ)) ∩ univ ×ˢ Icc (-1 : ℝ) 1, f z ∈ φ.source := by
    have h := (hf.continuousOn (u₀, s u₀) ⟨trivial, hs₀⟩).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓡∂ 2) b).mem_nhds (mem_extChartAt_source b))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
    refine ⟨ε / 2, half_pos hε, fun z hz => hsub ⟨?_, hz.2⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ ?_ <;> rw [abs_sub_lt_iff] <;>
      constructor <;> linarith [hz.1.1.1, hz.1.1.2, hz.1.2.1, hz.1.2.2]
  set lo := max (-1 : ℝ) (s u₀ - δ)
  set hi := min (1 : ℝ) (s u₀ + δ)
  have hlohi : lo < hi := max_lt (lt_min (by norm_num) (by linarith [hs₀.1]))
    (lt_min (by linarith [hs₀.2]) (by linarith))
  set h : ℝ × ℝ → ℝ := fun z => φ (f z) 1
  have hh' : ContDiffOn ℝ ∞ h (Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc lo hi) := by
    have hsub : Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc lo hi ⊆ univ ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
      ⟨trivial, (le_max_left _ _).trans hz.2.1, hz.2.2.trans (min_le_left _ _)⟩
    refine (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := b)).comp (hf.mono hsub)
        fun z hz => ?_))
    rw [← extChartAt_source (𝓡∂ 2)]
    exact hbox z ⟨⟨hz.1, (le_max_right _ _).trans hz.2.1, hz.2.2.trans (min_le_right _ _)⟩,
      hsub hz⟩
  obtain ⟨G, hG, hGh⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (convex_Icc (u₀ - δ) (u₀ + δ))
    (by rw [interior_Icc]; exact ⟨u₀, by linarith, by linarith⟩) isClosed_Icc hlohi hh'
  have hu₀δ : u₀ ∈ Icc (u₀ - δ) (u₀ + δ) := ⟨by linarith, by linarith⟩
  have hs₀b : s u₀ ∈ Icc lo hi :=
    ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  obtain ⟨d, hd, hder⟩ : ∃ d, d ≠ 0 ∧ HasDerivAt (fun x => G (u₀, x) - φ b 1) d (s u₀) := by
    have hp : ((t, s u₀) : ℝ × ℝ) ∈ bandRect := ⟨htI, hs₀⟩
    have hGd : DifferentiableAt ℝ (fun x => G (u₀, x)) (s u₀) :=
      ((hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x _ => ⟨hu₀δ, mem_univ _⟩).differentiableOn (by simp) _ (mem_univ _)).differentiableAt
        univ_mem
    refine ⟨_, bandAcross_end_ne_zero (hb u₀ hu₀) (hh u₀ hu₀) hp ht, ?_⟩
    have hd0 : HasDerivWithinAt (fun x => G (u₀, x)) ((bandAcross (A u₀) (t, s u₀)).1 1)
        (Icc lo hi) (s u₀) :=
      ((hasDerivWithinAt_edge (hb u₀ hu₀) hp).mono fun x hx => ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩).congr (fun x hx => hGh u₀ hu₀δ x hx)
        (hGh u₀ hu₀δ _ hs₀b)
    rw [(uniqueDiffOn_Icc hlohi _ hs₀b).eq_deriv _ hd0 hGd.hasDerivAt.hasDerivWithinAt]
    exact hGd.hasDerivAt.sub_const _
  obtain ⟨τ, ε, η, hε, hη, -, hτ, hτ0, hsol⟩ :=
    Skein.exists_contDiff_implicit_of_contDiffOn (N := Ioo (u₀ - δ) (u₀ + δ) ×ˢ univ)
      (isOpen_Ioo.prod isOpen_univ) (G := fun z => G z - φ b 1)
      ((hG.mono fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩).sub contDiffOn_const)
      (u₀ := u₀) (t₀ := s u₀) ⟨⟨by linarith, by linarith⟩, trivial⟩
      (by show G (u₀, s u₀) - φ b 1 = 0; rw [hGh u₀ hu₀δ _ hs₀b, sub_self]) hd hder one_pos
  refine (hτ.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ hτ0.symm
  filter_upwards [hkeep η hη, hkeep δ hδ, hconst, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u₀ (lt_min hε hδ))] with u hu huδ hub hu1 hub'
  rw [Metric.mem_ball, Real.dist_eq] at hub'
  refine ((hsol u (hub'.trans_le (min_le_left _ _))).2 (s u) hu).2.1 ?_
  have hud := abs_sub_lt_iff.1 (hub'.trans_le (min_le_right _ _))
  have hsd := abs_sub_lt_iff.1 huδ
  show G (u, s u) - φ b 1 = 0
  rw [hGh u ⟨by linarith [hud.2], by linarith [hud.1]⟩ (s u)
    ⟨max_le (hs u hu1).1.1 (by linarith [hsd.2]), le_min (hs u hu1).1.2 (by linarith [hsd.1])⟩]
  show φ (f (u, s u)) 1 - φ b 1 = 0
  rw [hub, sub_self]

end Skein.MarkedBridge
