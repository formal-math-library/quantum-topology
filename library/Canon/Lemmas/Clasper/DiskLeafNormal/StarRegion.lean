/-
An ambient flow of the plane which carries a round disc onto a region that is star-shaped about
its centre, inside a given convex compact set.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A flow onto a star-shaped region

Let `D` be a convex compact set of the plane with `0` in its interior and `G` a smooth function
near `D` which exceeds `1` on the boundary of `D` and increases along the rays from `0` where it
equals `1`.  Then each ray meets the level `G = 1` once, at a point that depends smoothly on the
direction, and a flow along the rays, supported in a compact subset of the interior of `D` away
from `0`, carries the disc of radius `a`, on which `G < 1`, onto the region `G < 1` at time `1`.

## Main results

* `Clasper.StarLevel.exists_unique_ray`: each ray meets the level once.
* `Clasper.StarLevel.exists_flow`: the flow.
-/

open Set Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace Clasper

/-- The hypotheses on a level function `G` on a convex compact set `D` of the plane. -/
structure StarLevel (D : Set ℂ) (G : ℂ → ℝ) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact D
  /-- The set is convex. -/
  convex : Convex ℝ D
  /-- The centre is in the interior. -/
  zero_mem : (0 : ℂ) ∈ interior D
  /-- The function is smooth at every point of the set. -/
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ G z
  /-- The centre is in the region. -/
  zero_lt : G 0 < 1
  /-- The function exceeds `1` on the boundary. -/
  one_lt : ∀ z ∈ frontier D, 1 < G z
  /-- The function increases along rays where it equals `1`. -/
  radial : ∀ z ∈ D, G z = 1 → 0 < fderiv ℝ G z z

namespace StarLevel

variable {D : Set ℂ} {G : ℂ → ℝ}

/-- The derivative of `G` along a ray. -/
theorem hasDerivAt_ray (h : StarLevel D G) {z : ℂ} {t : ℝ} (ht : t • z ∈ D) :
    HasDerivAt (fun s : ℝ => G (s • z)) (fderiv ℝ G (t • z) z) t :=
  ((h.smooth _ ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (hasDerivAt_id t).smul_const z)

/-- A point of the segment from the centre to a point of the set is in the set. -/
theorem smul_mem (h : StarLevel D G) {z : ℂ} (hz : z ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • z ∈ D :=
  h.convex.smul_mem_of_zero_mem (interior_subset h.zero_mem) hz ht

/-- After the level is reached along a ray the function stays above `1`. -/
theorem lt_one_of_lt (h : StarLevel D G) {z : ℂ} (hz : z ∈ D) (hG : G z ≤ 1) {t : ℝ}
    (ht0 : 0 < t) (ht : t < 1) : G (t • z) < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  -- move to a parameter `s ∈ [t, 1)` with value above `1`
  obtain ⟨s, hs, hs1⟩ : ∃ s, s ∈ Ico t 1 ∧ 1 < G (s • z) := by
    rcases hcon.lt_or_eq with h1 | h1
    · exact ⟨t, ⟨le_rfl, ht⟩, h1⟩
    · have hm := h.smul_mem hz ⟨ht0.le, ht.le⟩
      have hd := h.radial _ hm h1.symm
      rw [map_smul, smul_eq_mul] at hd
      have hd' : 0 < fderiv ℝ G (t • z) z := (mul_pos_iff_of_pos_left ht0).1 hd
      have hsl := (hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt_ray hm)).eventually
        (lt_mem_nhds hd')
      obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((hsl.filter_mono (nhdsGT_le_nhdsNE t)).and
        (Ioo_mem_nhdsGT ht)).exists.imp fun s hs => (⟨hs.2, hs.1⟩ : (s ∈ Ioo t 1) ∧ _)
      refine ⟨s, ⟨hs1.le, hs2⟩, ?_⟩
      have e := mul_pos (sub_pos.2 hs1) hs3
      rw [← smul_eq_mul, sub_smul_slope, ← h1, vsub_eq_sub] at e
      linarith
  -- the first parameter after `s` where the value drops to `1`
  set S := {u : ℝ | u ∈ Icc s 1 ∧ G (u • z) ≤ 1} with hS
  have hcont : ContinuousOn (fun u : ℝ => G (u • z)) (Icc s 1) := fun u hu =>
    (h.hasDerivAt_ray (h.smul_mem hz ⟨(ht0.le.trans hs.1).trans hu.1, hu.2⟩)).continuousAt
      |>.continuousWithinAt
  have hne : S.Nonempty := ⟨1, ⟨hs.2.le, le_rfl⟩, by simpa using hG⟩
  have hclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
  have hu := hclosed.csInf_mem hne hbdd
  set u := sInf S
  have hsu : s < u := by
    rcases hu.1.1.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd hu.2 (by rw [← h1]; exact not_le.2 hs1)
  have hu0 : 0 < u := (ht0.trans_le hs.1).trans hsu
  have hum := h.smul_mem hz ⟨hu0.le, hu.1.2⟩
  have hbefore : ∀ v ∈ Ioo s u, 1 < G (v • z) := fun v hv => by
    by_contra hv'
    exact (notMem_of_lt_csInf hv.2 hbdd) ⟨⟨hv.1.le, hv.2.le.trans hu.1.2⟩, not_lt.1 hv'⟩
  have heq : G (u • z) = 1 := by
    refine le_antisymm hu.2 ?_
    have hw : Tendsto (fun v : ℝ => G (v • z)) (𝓝[<] u) (𝓝 (G (u • z))) :=
      (h.hasDerivAt_ray hum).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hw (by
      filter_upwards [Ioo_mem_nhdsLT hsu] with v hv using (hbefore v hv).le)
  have hd := h.radial _ hum heq
  rw [map_smul, smul_eq_mul] at hd
  have hd' : 0 < fderiv ℝ G (u • z) z := (mul_pos_iff_of_pos_left hu0).1 hd
  have hsl := (hasDerivAt_iff_tendsto_slope.1 (h.hasDerivAt_ray hum)).eventually (lt_mem_nhds hd')
  obtain ⟨v, hv1, hv2⟩ := ((hsl.filter_mono (nhdsLT_le_nhdsNE u)).and (Ioo_mem_nhdsLT hsu)).exists
  have e := hbefore v hv2
  have e2 : (v - u) * slope (fun s : ℝ => G (s • z)) u v < 0 :=
    mul_neg_of_neg_of_pos (by linarith [hv2.2]) hv1
  rw [← smul_eq_mul, sub_smul_slope, vsub_eq_sub, heq] at e2
  linarith

/-- Two points of one ray on the level coincide. -/
theorem eq_one_of_eq_one (h : StarLevel D G) {z : ℂ} (hz : z ∈ D) (hG : G z = 1) {t : ℝ}
    (ht : 0 < t) (htz : t • z ∈ D) (hGt : G (t • z) = 1) : t = 1 := by
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · exact absurd hGt (h.lt_one_of_lt hz hG.le ht h1).ne
  · exact h1
  · have h2 := h.lt_one_of_lt htz hGt.le (t := t⁻¹) (inv_pos.2 ht) (inv_lt_one_of_one_lt₀ h1)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2
    exact absurd hG h2.ne

/-- Each ray from the centre meets the level exactly once. -/
theorem exists_unique_ray (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t • z ∈ D ∧ G (t • z) = 1 := by
  set A := {t : ℝ | 0 ≤ t ∧ t • z ∈ D} with hA
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Ici.inter
      (h.isCompact.isClosed.preimage (continuous_id.smul continuous_const))) ?_
    obtain ⟨B, hB⟩ := h.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine (Metric.isBounded_Icc (0 : ℝ) (B / ‖z‖)).subset fun t ht => ⟨ht.1, ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hz)]
    have := hB ht.2
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
  obtain ⟨T, hT, hmax⟩ := hAc.exists_isGreatest ⟨0, le_rfl, by
    simpa using interior_subset h.zero_mem⟩
  have hfr : T • z ∈ frontier D := by
    refine ⟨subset_closure hT.2, fun hi => ?_⟩
    have hev : ∀ᶠ s : ℝ in 𝓝[>] T, s • z ∈ D := nhdsWithin_le_nhds
      (((continuous_id.smul continuous_const).tendsto T).eventually
        (mem_interior_iff_mem_nhds.1 hi))
    obtain ⟨s, hs, hs'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (hmax ⟨hT.1.trans (le_of_lt hs'), hs⟩) (not_le.2 hs')
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, t • z ∈ D := fun t ht => by
    rcases eq_or_lt_of_le hT.1 with hT0 | hT0
    · have : t = 0 := le_antisymm (hT0 ▸ ht.2) ht.1
      simpa [this] using interior_subset h.zero_mem
    · have := h.smul_mem hT.2 (t := t / T) ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).2 ht.2⟩
      rwa [smul_smul, div_mul_cancel₀ _ hT0.ne'] at this
  obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc hT.1
    (f := fun t : ℝ => G (t • z))
    (fun t ht => (h.hasDerivAt_ray (hmem t ht)).continuousAt.continuousWithinAt)
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa using h.zero_lt.le, (h.one_lt _ hfr).le⟩)
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · rw [← h1] at hGt
      simp only [zero_smul] at hGt
      exact absurd hGt h.zero_lt.ne
    · exact h1
  refine ⟨t, ⟨ht0, hmem t ht, hGt⟩, fun s ⟨hs0, hsD, hGs⟩ => ?_⟩
  have h1 := h.eq_one_of_eq_one (hmem t ht) hGt (t := s / t) (div_pos hs0 ht0)
    (by rwa [smul_smul, div_mul_cancel₀ _ ht0.ne'])
    (by rwa [smul_smul, div_mul_cancel₀ _ ht0.ne'])
  rwa [div_eq_one_iff_eq ht0.ne'] at h1

/-- The factor which moves a point to the level along its ray. -/
def rayFactor (h : StarLevel D G) (z : ℂ) : ℝ :=
  if hz : z = 0 then 1 else (h.exists_unique_ray hz).exists.choose

/-- The factor is positive and moves the point onto the level. -/
theorem rayFactor_spec (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) :
    0 < h.rayFactor z ∧ h.rayFactor z • z ∈ D ∧ G (h.rayFactor z • z) = 1 := by
  rw [rayFactor, dif_neg hz]
  exact (h.exists_unique_ray hz).exists.choose_spec

/-- A point of the level on the ray determines the factor. -/
theorem rayFactor_eq (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t)
    (htz : t • z ∈ D) (hG : G (t • z) = 1) : h.rayFactor z = t :=
  (h.exists_unique_ray hz).unique (h.rayFactor_spec hz) ⟨ht, htz, hG⟩

/-- The factor along a ray. -/
theorem rayFactor_smul (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    h.rayFactor (c • z) = h.rayFactor z / c := by
  obtain ⟨h1, h2, h3⟩ := h.rayFactor_spec hz
  refine h.rayFactor_eq (smul_ne_zero hc.ne' hz) (div_pos h1 hc) ?_ ?_ <;>
    rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

/-- The factor depends smoothly on the point. -/
theorem contDiffAt_rayFactor (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ h.rayFactor z := by
  obtain ⟨ht, htD, hGt⟩ := h.rayFactor_spec hz
  set t := h.rayFactor z
  set f : ℂ × ℝ → ℝ := fun p => G (p.2 • p.1) with hf
  have hcd : ContDiffAt ℝ ∞ f (z, t) :=
    (h.smooth _ htD).comp (z, t) (contDiffAt_snd.smul contDiffAt_fst)
  have hder : fderiv ℝ f (z, t) ∘L .inr ℝ ℂ ℝ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ G (t • z) z) := by
    have h1 : HasFDerivAt (fun s : ℝ => f (z, s))
        (fderiv ℝ f (z, t) ∘L .inr ℝ ℂ ℝ) t := by
      have := (hcd.differentiableAt (by simp)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_right z t)
      simpa [Function.comp_def] using this
    have h2 := (h.hasDerivAt_ray htD).hasFDerivAt
    exact (h1.unique h2).trans (by ext; simp)
  have hpos : 0 < fderiv ℝ G (t • z) z := by
    have := h.radial _ htD hGt
    rw [map_smul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left ht).1 this
  have hinv : (fderiv ℝ f (z, t) ∘L .inr ℝ ℂ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hpos.ne'), ?_⟩
    rw [hder]
    ext
    simp
  set ψ := hcd.implicitFunction (by simp) hinv
  have hψ0 : ψ z = t := hcd.implicitFunction_apply_self (by simp) hinv
  have hψc : ContDiffAt ℝ ∞ ψ z := hcd.contDiffAt_implicitFunction (by simp) hinv
  refine hψc.congr_of_eventuallyEq ?_
  have hint : t • z ∈ interior D := by
    by_contra hn
    exact absurd hGt (h.one_lt _ ⟨subset_closure htD, hn⟩).ne'
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv,
    hψc.continuousAt.eventually (Ioi_mem_nhds (show 0 < ψ z by rw [hψ0]; exact ht)),
    ((hψc.continuousAt.smul continuousAt_id).eventually (isOpen_interior.mem_nhds
      (show ψ z • z ∈ interior D by rw [hψ0]; exact hint))),
    continuousAt_id.eventually (isOpen_ne.mem_nhds hz)] with x h1 h2 h3 h4
  exact h.rayFactor_eq h4 h2 (interior_subset h3) (h1.trans hGt)

/-- The region of the level is the part of each ray before the level. -/
theorem one_lt_rayFactor_of_lt (h : StarLevel D G) {z : ℂ} (hz : z ≠ 0) (hzD : z ∈ D)
    (hG : G z < 1) : 1 < h.rayFactor z := by
  obtain ⟨h1, h2, h3⟩ := h.rayFactor_spec hz
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h4 | h4
  · exact absurd h3 (h.lt_one_of_lt hzD hG.le h1 h4).ne
  · rw [h4, one_smul] at h3
    exact absurd h3 hG.ne

/-- **A flow carries a round disc onto the region of the level.**  If the closed disc of radius
`a` lies in the interior of `D` and `G < 1` on it, and `0 ≤ b < a`, then a flow supported in a
compact subset of the interior of `D` outside the closed disc of radius `b` carries the open disc
of radius `a` onto the region `G < 1` of `D` at time `1`. -/
theorem exists_flow (h : StarLevel D G) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hsub : closedBall (0 : ℂ) a ⊆ interior D) (hlt : ∀ z ∈ closedBall (0 : ℂ) a, G z < 1) :
    ∃ (Θ : ℝ → ℂ → ℂ) (C : Set ℂ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => Θ p.1 p.2) ∧
      (∀ z, Θ 0 z = z) ∧ (∀ s t z, Θ (s + t) z = Θ s (Θ t z)) ∧ IsCompact C ∧
      C ⊆ interior D \ closedBall 0 b ∧ (∀ t z, z ∉ C → Θ t z = z) ∧
      Θ 1 '' ball 0 a = {z | z ∈ D ∧ G z < 1} := by
  have ha : 0 < a := hb.trans_lt hba
  set A := {z : ℂ | z ∈ D ∧ a ≤ ‖z‖ ∧ G z ≤ 1} with hA
  have hAc : IsCompact A := by
    have hcl : IsClosed {z | z ∈ D ∧ G z ≤ 1} :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt : ContinuousOn G D)
            h.isCompact.isClosed isClosed_Iic
    have e : A = {z | z ∈ D ∧ G z ≤ 1} ∩ {z | a ≤ ‖z‖} := by
      ext z
      simp only [hA, mem_ofPred_eq, mem_inter_iff]
      tauto
    exact h.isCompact.of_isClosed_subset
      (e ▸ hcl.inter (isClosed_le continuous_const continuous_norm))
      fun z hz => hz.1
  have hAO : A ⊆ interior D \ closedBall 0 b := fun z hz => by
    refine ⟨?_, fun hz' => ?_⟩
    · by_contra hn
      exact absurd hz.2.2 (not_le.2 (h.one_lt _ ⟨subset_closure hz.1, hn⟩))
    · rw [mem_closedBall_zero_iff] at hz'
      linarith [hz.2.1]
  obtain ⟨B, hBc, hAB, hBO⟩ := exists_compact_between hAc
    (isOpen_interior.sdiff isClosed_closedBall) hAO
  obtain ⟨w, hw1, hw0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    hAc.isClosed hAB
  have hwc : ContDiff ℝ ∞ (w : ℂ → ℝ) := contMDiff_iff_contDiff.1 w.contMDiff
  set v : ℂ → ℂ := fun z => (w z * Real.log (‖z‖ * h.rayFactor z / a)) • z with hv
  have hv0 : ∀ z ∉ B, v z = 0 := fun z hz => by simp [hv, hw0 z hz]
  have hvc : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z = 0
    · subst hz
      have hnot : (0 : ℂ) ∉ B := fun h0 => (hBO h0).2 (mem_closedBall_self hb)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hBc.isClosed.isOpen_compl.mem_nhds hnot] with x hx using hv0 x hx
    · obtain ⟨h1, -, -⟩ := h.rayFactor_spec hz
      exact ((hwc.contDiffAt).mul ((((contDiffAt_norm ℝ hz).mul
        (h.contDiffAt_rayFactor hz)).div_const a).log (by positivity))).smul contDiffAt_id
  have hsupp : HasCompactSupport v := HasCompactSupport.intro hBc hv0
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hvc hsupp
  have hout : ∀ t z, z ∉ B → Θ t z = z := fun t z hz => hΘfix t z (hv0 z hz)
  have hinv : ∀ t z, Θ (-t) (Θ t z) = z := fun t z => by rw [← hΘadd, neg_add_cancel, hΘ0]
  have hinj : ∀ t, Function.Injective (Θ t) := fun t => Function.LeftInverse.injective (hinv t)
  have hmem : ∀ t z, z ∈ D → Θ t z ∈ D := fun t z hz => by
    by_contra hn
    have := hout t _ fun hB => hn (interior_subset (hBO hB).1)
    have e : Θ t z = z := hinj t this
    exact hn (e.symm ▸ hz)
  have hcont : ∀ t, Continuous (Θ t) := fun t =>
    hΘ.continuous.comp (continuous_const.prodMk continuous_id)
  -- the circle of radius `a` goes onto the level
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hvc.of_le (by simp)) hsupp
  have hcircle : ∀ z : ℂ, ‖z‖ = a → Θ 1 z = h.rayFactor z • z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; linarith
    obtain ⟨h1, h2, h3⟩ := h.rayFactor_spec hz0
    have hzD : z ∈ D := interior_subset (hsub (mem_closedBall_zero_iff.2 hz.le))
    have hge : 1 < h.rayFactor z :=
      h.one_lt_rayFactor_of_lt hz0 hzD (hlt z (mem_closedBall_zero_iff.2 hz.le))
    set lam := Real.log (h.rayFactor z) with hlam
    have hlam0 : 0 ≤ lam := Real.log_nonneg hge.le
    have hcurve : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => Real.exp (lam * s) • z)
        (v (Real.exp (lam * s) • z)) (Ici s) s := by
      intro s hs
      have he0 : 0 < Real.exp (lam * s) := Real.exp_pos _
      have hin : Real.exp (lam * s) • z ∈ A := by
        have hle : Real.exp (lam * s) ≤ h.rayFactor z := by
          rw [← Real.exp_log h1]
          exact Real.exp_le_exp.2 (mul_le_of_le_one_right hlam0 hs.2.le)
        have hmemD : Real.exp (lam * s) • z ∈ D := by
          have := h.smul_mem h2 (t := Real.exp (lam * s) / h.rayFactor z)
            ⟨by positivity, (div_le_one h1).2 hle⟩
          rwa [smul_smul, div_mul_cancel₀ _ h1.ne'] at this
        refine ⟨hmemD, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos he0, hz]
          exact le_mul_of_one_le_left ha.le (Real.one_le_exp (mul_nonneg hlam0 hs.1))
        · rcases hle.lt_or_eq with h4 | h4
          · have := h.lt_one_of_lt h2 h3.le (t := Real.exp (lam * s) / h.rayFactor z)
              (by positivity) ((div_lt_one h1).2 h4)
            rw [smul_smul, div_mul_cancel₀ _ h1.ne'] at this
            exact this.le
          · rw [h4, h3]
      have hval : v (Real.exp (lam * s) • z) = lam • (Real.exp (lam * s) • z) := by
        show (w _ * _) • _ = _
        rw [hw1.self_of_nhdsSet _ hin, one_mul, h.rayFactor_smul hz0 he0, norm_smul,
          Real.norm_eq_abs, abs_of_pos he0, hz, hlam]
        congr 2
        field_simp
      rw [hval, smul_smul]
      refine HasDerivAt.hasDerivWithinAt ?_
      have hd : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (lam * Real.exp (lam * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
      exact hd.smul_const z
    have heq := ODE_solution_unique (v := fun _ => v) (fun _ => hK)
      (f := fun s => Θ s z) (g := fun s : ℝ => Real.exp (lam * s) • z) (a := 0) (b := 1)
      (fun s _ => (hΘd s z).continuousAt.continuousWithinAt)
      (fun s _ => (hΘd s z).hasDerivWithinAt)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        continuous_const).continuousOn hcurve (by simp [hΘ0]) (right_mem_Icc.2 zero_le_one)
    simpa [hlam, Real.exp_log h1] using heq
  have hlevel : ∀ z ∈ D, G z = 1 → ∃ y, ‖y‖ = a ∧ Θ 1 y = z := fun z hz hGz => by
    have hz0 : z ≠ 0 := fun h0 => h.zero_lt.ne (h0 ▸ hGz)
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨(a / ‖z‖) • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
    · rw [hcircle _ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hn.ne']), h.rayFactor_smul hz0 (by positivity),
        h.rayFactor_eq hz0 one_pos (by rwa [one_smul]) (by rwa [one_smul]), smul_smul,
        div_mul_cancel₀ _ (by positivity), one_smul]
  have hne1 : ∀ y ∈ D, ‖y‖ ≠ a → G (Θ 1 y) ≠ 1 := fun y hy hya hG => by
    obtain ⟨y', hy', he⟩ := hlevel _ (hmem 1 y hy) hG
    exact hya (hinj 1 he ▸ hy')
  have hG_cont : ∀ z ∈ D, ContinuousAt G z := fun z hz => (h.smooth z hz).continuousAt
  have hinner : ∀ y ∈ ball (0 : ℂ) a, G (Θ 1 y) < 1 := fun y hy => by
    by_contra hcon
    rw [not_lt] at hcon
    rw [mem_ball_zero_iff] at hy
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ D ∧ ‖t • y‖ ≠ a := fun t ht => by
      have hle : ‖t • y‖ ≤ ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact ⟨interior_subset (hsub (mem_closedBall_zero_iff.2 (hle.trans hy.le))),
        (hle.trans_lt hy).ne⟩
    obtain ⟨t, ht, htG⟩ := intermediate_value_Icc zero_le_one
      (f := fun t : ℝ => G (Θ 1 (t • y))) (fun t ht =>
        (ContinuousAt.comp (g := G) (f := fun t : ℝ => Θ 1 (t • y))
          (hG_cont _ (hmem 1 _ (hseg t ht).1))
          ((hcont 1).comp (continuous_id.smul continuous_const)).continuousAt).continuousWithinAt)
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by
        have : Θ 1 0 = 0 := hout 1 0 fun h0 => (hBO h0).2 (mem_closedBall_self hb)
        simpa [this] using h.zero_lt.le, by simpa using hcon⟩)
    exact hne1 _ (hseg t ht).1 (hseg t ht).2 htG
  have houter : ∀ y ∈ D, a < ‖y‖ → 1 < G (Θ 1 y) := fun y hy hya => by
    have hy0 : y ≠ 0 := norm_pos_iff.1 (ha.trans hya)
    by_contra hcon
    rw [not_lt] at hcon
    set T := {t : ℝ | 1 ≤ t ∧ t • y ∈ D} with hT
    have hTc : IsCompact T := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_Ici.inter
        (h.isCompact.isClosed.preimage (continuous_id.smul continuous_const))) ?_
      obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : ℂ)
      refine (Metric.isBounded_Icc (1 : ℝ) (R / ‖y‖)).subset fun t ht => ⟨ht.1, ?_⟩
      rw [le_div_iff₀ (norm_pos_iff.2 hy0)]
      have := hR ht.2
      rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht.1)] at this
    obtain ⟨u, hu, humax⟩ := hTc.exists_isGreatest ⟨1, le_rfl, by simpa using hy⟩
    have hfr : u • y ∈ frontier D := by
      refine ⟨subset_closure hu.2, fun hi => ?_⟩
      have hev : ∀ᶠ s : ℝ in 𝓝[>] u, s • y ∈ D := nhdsWithin_le_nhds
        (((continuous_id.smul continuous_const).tendsto u).eventually
          (mem_interior_iff_mem_nhds.1 hi))
      obtain ⟨s, hs, hs'⟩ := (hev.and self_mem_nhdsWithin).exists
      exact absurd (humax ⟨hu.1.trans (le_of_lt hs'), hs⟩) (not_le.2 hs')
    have hseg : ∀ t ∈ Icc (1 : ℝ) u, t • y ∈ D := fun t ht => by
      have hu0 : 0 < u := zero_lt_one.trans_le hu.1
      have := h.smul_mem hu.2 (t := t / u)
        ⟨div_nonneg (zero_le_one.trans ht.1) hu0.le, (div_le_one hu0).2 ht.2⟩
      rwa [smul_smul, div_mul_cancel₀ _ hu0.ne'] at this
    have hfix : Θ 1 (u • y) = u • y := hout 1 _ fun hB => hfr.2 (hBO hB).1
    obtain ⟨t, ht, htG⟩ := intermediate_value_Icc hu.1
      (f := fun t : ℝ => G (Θ 1 (t • y))) (fun t ht =>
        (ContinuousAt.comp (g := G) (f := fun t : ℝ => Θ 1 (t • y))
          (hG_cont _ (hmem 1 _ (hseg t ht)))
          ((hcont 1).comp (continuous_id.smul continuous_const)).continuousAt).continuousWithinAt)
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa using hcon, by
        show 1 ≤ G (Θ 1 (u • y))
        rw [hfix]
        exact (h.one_lt _ hfr).le⟩)
    refine hne1 _ (hseg t ht) (ne_of_gt ?_) htG
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht.1)]
    exact hya.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht.1)
  refine ⟨Θ, B, hΘ, hΘ0, hΘadd, hBc, hBO, hout, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨hmem 1 y (interior_subset (hsub (ball_subset_closedBall hy))), hinner y hy⟩
  · have hy : Θ (-1) z ∈ D := hmem _ z hz.1
    have he : Θ 1 (Θ (-1) z) = z := by rw [← hΘadd, add_neg_cancel, hΘ0]
    rcases lt_trichotomy ‖Θ (-1) z‖ a with h1 | h1 | h1
    · exact ⟨_, mem_ball_zero_iff.2 h1, he⟩
    · have hy0 : Θ (-1) z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
      have h2 := hcircle _ h1
      rw [he] at h2
      exact absurd (h2 ▸ (h.rayFactor_spec hy0).2.2) hz.2.ne
    · have := houter _ hy h1
      rw [he] at this
      linarith [hz.2]

end StarLevel

end Clasper
