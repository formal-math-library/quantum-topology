/-
The cut functions of the cores of a system of bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandJump
import Canon.Lemmas.FloerAnalysis.ISO.CutFamily
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Cuts from bands

The core of a band has the cut function that rises from zero to one across the band, less one on
the far side of the core.  A system of disjoint bands gives a family of cuts whose functions
vanish outside the bands.

## Main results

* `FloerAnalysis.Isotopy.exists_cutFamily_of_bandSystem`
-/

open Set Filter Topology Function

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] {ι : Type*} {G : ι → ℝ × ℝ → S}

/-- The ramp from zero to one across the band. -/
noncomputable def bandRamp (y : ℝ) : ℝ := max 0 (min 1 (y + 1 / 2))

/-- The ramp is continuous. -/
theorem continuous_bandRamp : Continuous bandRamp := by
  unfold bandRamp
  fun_prop

open Classical in
/-- The cut function of the core of the band `i`. -/
noncomputable def bandCut (G : ι → ℝ × ℝ → S) (i : ι) (x : S) : ℝ :=
  if h : ∃ p ∈ bandStrip, G i p = x then
    bandRamp h.choose.2 - if 0 < h.choose.2 then 1 else 0
  else 0

/-- The strip is open. -/
theorem isOpen_bandStrip : IsOpen bandStrip := isOpen_univ.prod isOpen_Ioo

variable (hG : IsBandSystem G)
include hG

/-- The cut function in band coordinates. -/
theorem bandCut_apply (i : ι) {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    bandCut G i (G i p) = bandRamp p.2 - if 0 < p.2 then 1 else 0 := by
  have h : ∃ q ∈ bandStrip, G i q = G i p := ⟨p, hp, rfl⟩
  have := (hG.eq_of_apply_eq i i h.choose p h.choose_spec.1 hp h.choose_spec.2).2.1
  rw [bandCut, dif_pos h, this]

omit [TopologicalSpace S] hG in
/-- Outside its band a cut function is zero. -/
theorem bandCut_eq_zero {i : ι} {x : S} (hx : x ∉ G i '' bandStrip) : bandCut G i x = 0 := by
  rw [bandCut, dif_neg]
  exact fun ⟨p, hp, h⟩ => hx ⟨p, hp, h⟩

/-- The core of a band as a compact piece. -/
theorem range_core_eq (i : ι) :
    (range fun θ => G i (θ, 0)) = G i '' (Icc 0 (2 * Real.pi) ×ˢ {(0 : ℝ)}) := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨θ', hθ', h⟩ := (hG.periodic i 0).exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨(θ', 0), ⟨Ico_subset_Icc_self hθ', rfl⟩, h.symm⟩
  · rintro ⟨⟨θ, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨θ, by simp [show y = 0 from hy]⟩

/-- A point of the band on the core has height zero. -/
theorem mem_core_iff (i : ι) {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    G i p ∈ (range fun θ => G i (θ, 0)) ↔ p.2 = 0 := by
  refine ⟨fun ⟨θ, h⟩ => ?_, fun h => ⟨p.1, by rw [← h]⟩⟩
  exact (hG.eq_of_apply_eq i i (θ, 0) p ⟨mem_univ _, by norm_num⟩ hp h).2.1.symm

/-- **The cut function of the core of a band.** -/
theorem isCutFunction_bandCut [T2Space S] (i : ι) :
    IsCutFunction (range fun θ => G i (θ, 0)) (bandCut G i) where
  isClosed := by
    rw [range_core_eq hG i]
    exact ((isCompact_Icc.prod isCompact_singleton).image (hG.continuous i)).isClosed
  continuousOn := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxT : x ∈ G i '' bandStrip
    · obtain ⟨p, hp, rfl⟩ := hxT
      have hp0 : p.2 ≠ 0 := fun h => hx ((mem_core_iff hG i hp).2 h)
      rw [ContinuousAt, bandCut_apply hG i hp]
      intro N hN
      have hc : ContinuousAt (fun q : ℝ × ℝ => bandRamp q.2 - if 0 < p.2 then 1 else 0) p :=
        (((continuous_bandRamp.comp continuous_snd).sub continuous_const)).continuousAt
      have hev : ∀ᶠ q in 𝓝 p, q ∈ bandStrip ∧ (0 < q.2 ↔ 0 < p.2) ∧
          (bandRamp q.2 - if 0 < p.2 then 1 else 0) ∈ N := by
        refine (isOpen_bandStrip.eventually_mem hp).and (?_ : ∀ᶠ q in 𝓝 p, _) |>.mono fun q h => h
        refine Eventually.and ?_ (hc.preimage_mem_nhds hN)
        rcases lt_or_gt_of_ne hp0 with h | h
        · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
          simp [not_lt.2 h.le, not_lt.2 (le_of_lt hq)]
        · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq
          simp [h, show 0 < q.2 from hq]
      obtain ⟨O, hOsub, hO, hpO⟩ := mem_nhds_iff.1 hev
      refine mem_map.2 (mem_of_superset ((hG.isOpen_image i O hO fun q hq => (hOsub hq).1).mem_nhds
        (mem_image_of_mem _ hpO)) ?_)
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hOsub hq
      show bandCut G i (G i q) ∈ N
      rw [bandCut_apply hG i h1]
      simpa only [h2] using h3
    · have hK : IsClosed (G i '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
        ((isCompact_Icc.prod isCompact_Icc).image (hG.continuous i)).isClosed
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds (show x ∉ _ from fun h => hxT (image_mono
        (show Icc 0 (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ bandStrip from
          fun q hq => ⟨mem_univ _, by constructor <;> linarith [hq.2.1, hq.2.2]⟩) h))] with y hy
      symm
      by_cases hyT : y ∈ G i '' bandStrip
      · obtain ⟨q, hq, rfl⟩ := hyT
        rw [bandCut_apply hG i hq]
        obtain ⟨θ', hθ', h⟩ := (hG.periodic i q.2).exists_mem_Ico₀ Real.two_pi_pos q.1
        have hq2 : q.2 < -(1 / 2) ∨ 1 / 2 < q.2 := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hy ⟨(θ', q.2), ⟨Ico_subset_Icc_self hθ', hcon⟩, h.symm⟩
        rcases hq2 with h' | h'
        · rw [if_neg (by linarith), sub_zero, bandRamp, max_eq_left]
          exact (min_le_right _ _).trans (by linarith)
        · rw [if_pos (by linarith), bandRamp, min_eq_left (by linarith), max_eq_right (by linarith)]
          ring
      · exact bandCut_eq_zero hyT
  sides p hp N hN := by
    obtain ⟨θ, rfl⟩ := hp
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 ((hG.continuous i).continuousAt.preimage_mem_nhds hN)
    set r := min δ 1 with hr
    have hr0 : 0 < r := lt_min hδ one_pos
    set B := Metric.ball ((θ, 0) : ℝ × ℝ) r with hB
    have hBs : B ⊆ bandStrip := fun q hq => by
      have h1 : dist q.2 0 < r := lt_of_le_of_lt (le_max_right _ _) hq
      rw [Real.dist_0_eq_abs, abs_lt] at h1
      have := min_le_right δ 1
      exact ⟨mem_univ _, by constructor <;> linarith [h1.1, h1.2]⟩
    have hconvp : Convex ℝ (B ∩ {q : ℝ × ℝ | 0 < q.2}) :=
      (convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    have hconvm : Convex ℝ (B ∩ {q : ℝ × ℝ | q.2 < 0}) :=
      (convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    have hclo : ∀ e : ℝ, e = 1 ∨ e = -1 →
        (θ, (0 : ℝ)) ∈ closure (B ∩ {q : ℝ × ℝ | 0 < e * q.2}) := by
      intro e he
      refine Metric.mem_closure_iff.2 fun η hη => ⟨(θ, e * (min η r / 2)), ⟨?_, ?_⟩, ?_⟩
      · have := min_le_right η r
        rw [hB, Metric.mem_ball, Prod.dist_eq]
        rcases he with rfl | rfl <;> simp [abs_of_pos (lt_min hη hr0), hr0] <;> linarith
      · show 0 < e * (e * (min η r / 2))
        rcases he with rfl | rfl <;> ring_nf <;> linarith [lt_min hη hr0]
      · have := min_le_left η r
        rw [Prod.dist_eq]
        rcases he with rfl | rfl <;> simp [abs_of_pos (lt_min hη hr0), hη] <;> linarith
    classical
    set Up := G i '' (B ∩ {q | 0 < q.2}) with hUp
    set Um := G i '' (B ∩ {q | q.2 < 0}) with hUm
    have hpos : ∀ q ∈ B, (G i q ∈ Up ↔ 0 < q.2) := by
      refine fun q hq => ⟨?_, fun h => ⟨q, ⟨hq, h⟩, rfl⟩⟩
      rintro ⟨q', ⟨hq'B, hq'⟩, h⟩
      rw [← (hG.eq_of_apply_eq i i q' q (hBs hq'B) (hBs hq) h).2.1]
      exact hq'
    have hval : ∀ q ∈ B, (bandCut G i (G i q) + if G i q ∈ Up then 1 else 0) =
        bandRamp q.2 := by
      intro q hq
      simp only [bandCut_apply hG i (hBs hq), hpos q hq]
      ring
    refine ⟨G i '' B, Up, Um, fun x => bandCut G i x + if x ∈ Up then 1 else 0,
      hG.isOpen_image i B Metric.isOpen_ball hBs, ⟨(θ, 0), Metric.mem_ball_self hr0, rfl⟩,
      image_subset_iff.2 fun q hq => hball (Metric.ball_subset_ball (min_le_left _ _) hq),
      hG.isOpen_image i _ (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd))
        fun q hq => hBs hq.1,
      hG.isOpen_image i _ (Metric.isOpen_ball.inter (isOpen_lt continuous_snd continuous_const))
        fun q hq => hBs hq.1,
      hconvp.isPreconnected.image _ (hG.continuous i).continuousOn,
      hconvm.isPreconnected.image _ (hG.continuous i).continuousOn, ?_, ?_, ?_, ?_, ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · refine disjoint_left.2 fun x hxp hxm => ?_
      obtain ⟨q, ⟨hqB, hq⟩, rfl⟩ := hxm
      exact lt_asymm ((hpos q hqB).1 hxp) hq
    · apply Subset.antisymm
      · rintro _ (⟨q, ⟨hqB, hq⟩, rfl⟩ | ⟨q, ⟨hqB, hq⟩, rfl⟩)
        · exact ⟨⟨q, hqB, rfl⟩, fun h => hq.ne' ((mem_core_iff hG i (hBs hqB)).1 h)⟩
        · exact ⟨⟨q, hqB, rfl⟩, fun h => hq.ne ((mem_core_iff hG i (hBs hqB)).1 h)⟩
      · rintro _ ⟨⟨q, hqB, rfl⟩, hq⟩
        rcases lt_trichotomy q.2 0 with h | h | h
        · exact Or.inr ⟨q, ⟨hqB, h⟩, rfl⟩
        · exact absurd ((mem_core_iff hG i (hBs hqB)).2 h) hq
        · exact Or.inl ⟨q, ⟨hqB, h⟩, rfl⟩
    · have h : (θ, (0 : ℝ)) ∈ closure (B ∩ {q : ℝ × ℝ | 0 < q.2}) := by
        simpa using hclo 1 (Or.inl rfl)
      exact image_closure_subset_closure_image (hG.continuous i) ⟨_, h, rfl⟩
    · have h : (θ, (0 : ℝ)) ∈ closure (B ∩ {q : ℝ × ℝ | q.2 < 0}) := by
        simpa using hclo (-1) (Or.inr rfl)
      exact image_closure_subset_closure_image (hG.continuous i) ⟨_, h, rfl⟩
    · rintro _ ⟨q, hqB, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hval q hqB]
      intro N hN
      obtain ⟨O, hOsub, hO, hqO⟩ := mem_nhds_iff.1 (inter_mem (Metric.isOpen_ball.mem_nhds hqB)
        ((continuous_bandRamp.comp continuous_snd).continuousAt.preimage_mem_nhds hN))
      refine mem_map.2 (mem_of_superset ((hG.isOpen_image i O hO fun q' hq' =>
        hBs (hOsub hq').1).mem_nhds (mem_image_of_mem _ hqO)) ?_)
      rintro _ ⟨q', hq', rfl⟩
      show (bandCut G i (G i q') + if G i q' ∈ Up then 1 else 0) ∈ N
      rw [hval q' (hOsub hq').1]
      exact (hOsub hq').2
    · simp [hx]
    · simp [hx.2]

/-- **A family of cuts from a system of bands**: its curves are the cores, and its cut functions
vanish outside the bands. -/
theorem exists_cutFamily_of_bandSystem [T2Space S] [Finite ι] :
    ∃ F : CutFamily S ι, (∀ i, F.curve i = range fun θ => G i (θ, 0)) ∧
      ∀ i x, x ∉ G i '' bandStrip → F.cut i x = 0 := by
  refine ⟨⟨fun i => range fun θ => G i (θ, 0), bandCut G, fun i => isCutFunction_bandCut hG i,
    fun i j hij => ?_, fun i => ?_⟩, fun i => rfl, fun i x hx => bandCut_eq_zero hx⟩
  · show Disjoint _ _
    rw [disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
    exact hij (hG.eq_of_apply_eq j i (θ', 0) (θ, 0) ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, by norm_num⟩ h).1.symm
  · exact isConnected_range ((hG.continuous i).comp (continuous_id.prodMk continuous_const))

end FloerAnalysis.Isotopy
