/-
Deformations out of the tube of a band and off its surface.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Lift
import Mathlib.Topology.UnitInterval

/-!
# Out of the tube and off the surface

Raising the height in the chart moves the band off the core and, outside the old surface, moves
the manifold out of the tube. A shift along the slab moves what lies on the positive side off the
old surface.

## Main results

* `Canon.SlabBand.exists_raising`
* `Canon.SlabBand.exists_shift`
* `Canon.SlabBand.exists_retraction`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

open BandModel

/-- Raise a point away from the axis to a squared distance, keeping length and width. -/
def raiseBand (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 3 :=
  ⟨!₂[max (v 0) √(r - v 2 ^ 2), v 1, v 2], le_max_of_le_right (Real.sqrt_nonneg _)⟩

theorem raiseBand_apply_one (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : (raiseBand r v).1 1 = v 1 := by
  simp [raiseBand]

theorem continuous_raiseBand :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => raiseBand q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

variable {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

theorem raiseBand_eq_self (h0 : 0 ≤ v 0) (h : r ≤ radiusSq v) : raiseBand r v = ⟨v, h0⟩ := by
  have hle : √(r - v 2 ^ 2) ≤ v 0 := Real.sqrt_le_iff.2 ⟨h0, by
    simp only [radiusSq] at h; linarith⟩
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [raiseBand, max_eq_left hle]

theorem radiusSq_raiseBand (h0 : 0 ≤ v 0) : radiusSq (raiseBand r v).1 = max (radiusSq v) r := by
  rcases le_total r (radiusSq v) with h | h
  · rw [raiseBand_eq_self h0 h, max_eq_left h]
  · have hge : v 0 ≤ √(r - v 2 ^ 2) := Real.le_sqrt_of_sq_le (by
      simp only [radiusSq] at h; linarith)
    have hnn : 0 ≤ r - v 2 ^ 2 := by simp only [radiusSq] at h; nlinarith [sq_nonneg (v 0)]
    simp [radiusSq, raiseBand, max_eq_right hge, Real.sq_sqrt hnn]
    exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

namespace SlabBand

variable (B : SlabBand S)

theorem coord_zero_nonneg (x : M) : 0 ≤ B.coord x 0 := (B.chart x).2

theorem raise_mem_target {x : M} (hx : x ∈ B.chart.source) {r : ℝ} (hr : r < 1) :
    raiseBand r (B.coord x) ∈ B.chart.target :=
  B.target_eq.ge ⟨by rw [raiseBand_apply_one]; exact (B.coord_mem hx).1,
    by rw [radiusSq_raiseBand (B.coord_zero_nonneg x)]; exact max_lt (B.coord_mem hx).2 hr⟩

/-- The part of the band up to a squared distance from the axis is closed. -/
theorem isClosed_bandPart [T2Space M] {r : ℝ} (hr : r < 1) :
    IsClosed {x | x ∈ B.chart.source ∧ B.coord x 1 ∈ Icc (0 : ℝ) 1 ∧
      radiusSq (B.coord x) ≤ r} := by
  let A : Set (EuclideanHalfSpace 3) := {p | p.1 1 ∈ Icc (0 : ℝ) 1 ∧ radiusSq p.1 ≤ r}
  have hsub : A ⊆ B.chart.target := fun p hp => B.target_eq.ge
    ⟨⟨by linarith [hp.1.1, B.margin_pos], by linarith [hp.1.2, B.margin_pos]⟩, hp.2.trans_lt hr⟩
  have hA : IsCompact A := by
    refine IsCompact.of_isClosed_subset
      ((IsClosed.isClosedEmbedding_subtypeVal (isClosed_Ici.preimage
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0))).isCompact_preimage
          (isCompact_box (a := 0) (b := 1))) ?_ fun p hp => ⟨p.2, hp.1, hp.2.trans hr.le⟩
    exact (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 =>
      p.1 1)).inter (isClosed_Iic.preimage (contDiff_radiusSq.continuous.comp continuous_subtype_val))
  rw [show {x | x ∈ B.chart.source ∧ B.coord x 1 ∈ Icc (0 : ℝ) 1 ∧ radiusSq (B.coord x) ≤ r} =
    B.chart.symm '' A from ?_]
  · exact (hA.image_of_continuousOn (B.chart.continuousOn_symm.mono hsub)).isClosed
  ext x
  refine ⟨fun ⟨hx, h⟩ => ⟨_, h, B.chart.left_inv hx⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  refine ⟨B.chart.map_target (hsub hp), ?_⟩
  rwa [SurgeryBand.coord, B.chart.right_inv (hsub hp)]

theorem continuousAt_coord {x : M} (hx : x ∈ B.chart.source) : ContinuousAt B.coord x :=
  continuous_subtype_val.continuousAt.comp (B.chart.continuousAt hx)

/-- The old surface and the band. -/
def raiseDomain : Set M := S ∪ {x | x ∈ B.chart.source ∧ B.coord x 1 ∈ Icc (0 : ℝ) 1}

theorem coord_mem_of_raiseDomain {x : M} (hx : x ∈ B.raiseDomain) (hs : x ∈ B.chart.source) :
    B.coord x 1 ∈ Icc (0 : ℝ) 1 := by
  rcases hx with hx | hx
  · rcases (B.mem_iff_of_source hs).1 hx with h | h <;> rw [h] <;> norm_num
  · exact hx.2

/-- Raising the band and the old surface to squared distance three quarters from the axis. -/
theorem exists_raising [T2Space M] :
    ∃ π : C(I × B.raiseDomain, M), (∀ z, π (0, z) = z) ∧
      (∀ (s : I) (z : B.raiseDomain), (z : M) ∈ B.chart.source →
        π (s, z) = B.chart.symm (raiseBand ((s : ℝ) * (3 / 4)) (B.coord z))) ∧
      ∀ (s : I) (z : B.raiseDomain), (z : M) ∉ B.chart.source → π (s, z) = z := by
  classical
  let π : I × B.raiseDomain → M := fun q =>
    if (q.2 : M) ∈ B.chart.source then B.chart.symm (raiseBand ((q.1 : ℝ) * (3 / 4)) (B.coord q.2))
    else q.2
  have hlt : ∀ s : I, (s : ℝ) * (3 / 4) < 1 := fun s => by linarith [s.2.2]
  have hself : ∀ (s : I) (z : B.raiseDomain), ((z : M) ∈ B.chart.source →
      (s : ℝ) * (3 / 4) ≤ radiusSq (B.coord z)) → π (s, z) = z := fun s z h => by
    by_cases hs : (z : M) ∈ B.chart.source
    · simp only [π, if_pos hs]
      rw [raiseBand_eq_self (B.coord_zero_nonneg z) (h hs)]
      exact B.chart.left_inv hs
    · exact if_neg hs
  refine ⟨⟨π, continuous_iff_continuousAt.2 fun q => ?_⟩, fun z => hself 0 z fun _ => by
    simpa using radiusSq_nonneg _, fun s z hs => if_pos hs, fun s z hs => if_neg hs⟩
  by_cases hs : (q.2 : M) ∈ B.chart.source
  · refine ContinuousAt.congr (f := fun q : I × B.raiseDomain =>
      B.chart.symm (raiseBand ((q.1 : ℝ) * (3 / 4)) (B.coord q.2))) ?_ ?_
    · refine ContinuousAt.comp (B.chart.continuousAt_symm (B.raise_mem_target hs (hlt _))) ?_
      exact (continuous_raiseBand.continuousAt).comp (ContinuousAt.prodMk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const).continuousAt
        (ContinuousAt.comp (g := B.coord) (B.continuousAt_coord hs)
          (continuous_subtype_val.comp continuous_snd).continuousAt))
    · filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (B.chart.open_source.mem_nhds hs)] with w hw
      exact (if_pos hw).symm
  · refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      ((B.isClosed_bandPart (r := 3 / 4) (by norm_num)).isOpen_compl.mem_nhds
        fun h => hs h.1)] with w hw
    refine (hself w.1 w.2 fun hws => le_of_not_gt fun hlt' =>
      hw ⟨hws, B.coord_mem_of_raiseDomain w.2.2 hws, ?_⟩).symm
    show radiusSq (B.coord w.2) ≤ 3 / 4
    linarith [w.1.2.2]

/-- A compact set off the core on the positive side moves off the old surface along the slab. -/
theorem exists_shift [T2Space M] [CompactSpace M] (hS : IsClosed S) {Q : Set M}
    (hQ : IsCompact Q) (hQc : Disjoint Q B.core)
    (hQ0 : ∀ x ∈ Q, x ∈ B.dom ∪ B.chart.source → 0 ≤ B.fn x) :
    ∃ Φ : C(I × Q, M), (∀ z, Φ (0, z) = z) ∧
      (∀ q, Φ q ∈ B.dom ∪ B.chart.source → 0 ≤ B.fn (Φ q)) ∧ ∀ z, Φ (1, z) ∉ S := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let J := Icc (0 : ℝ) (1 / 2)
  let at' : S × J → M := fun q => B.slab (q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)
  have hat : Continuous at' := B.isOpenEmbedding.continuous.comp (by fun_prop)
  let bad : Set (S × J × J) := {q | at' (q.1, q.2.1) ∈ Q ∧ at' (q.1, q.2.2) ∈ B.core}
  have hbad : IsCompact bad :=
    ((hQ.isClosed.preimage (hat.comp (by fun_prop))).inter
      (B.isClosed_core.preimage (hat.comp (by fun_prop)))).isCompact
  obtain ⟨η, hη, hη2, hgood⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ q ∈ bad, η < max (q.2.1 : ℝ) q.2.2 := by
    rcases bad.eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, one_half_pos, le_rfl, by simp [h]⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hbad.exists_isMinOn h
      (show ContinuousOn (fun q : S × J × J => max (q.2.1 : ℝ) q.2.2) bad by fun_prop)
    have hpos : 0 < max (q₀.2.1 : ℝ) q₀.2.2 := by
      refine lt_of_not_ge fun hle => ?_
      have h1 : (q₀.2.1 : ℝ) = 0 := le_antisymm ((le_max_left _ _).trans hle) q₀.2.1.2.1
      have h2 : (q₀.2.2 : ℝ) = 0 := le_antisymm ((le_max_right _ _).trans hle) q₀.2.2.2.1
      have e : q₀.2.1 = q₀.2.2 := Subtype.ext (h1.trans h2.symm)
      exact disjoint_left.1 hQc hq₀.1 (e ▸ hq₀.2)
    refine ⟨min (1 / 2) (max (q₀.2.1 : ℝ) q₀.2.2 / 2), lt_min one_half_pos (half_pos hpos),
      min_le_left _ _, fun q hq => ?_⟩
    linarith [isMinOn_iff.1 hmin q hq, min_le_right (1 / 2) (max (q₀.2.1 : ℝ) q₀.2.2 / 2)]
  let e := B.isOpenEmbedding.isEmbedding.toHomeomorph
  let sh : ℝ → ℝ → ℝ := fun s t => t + s * max 0 (η - |t|)
  have hsh : ∀ s : I, ∀ t ∈ Ioo (-1 : ℝ) 1, sh s t ∈ Ioo (-1 : ℝ) 1 := fun s t ht => by
    rcases le_total (η - |t|) 0 with h | h
    · simp only [sh, max_eq_left h, mul_zero, add_zero]
      exact ht
    · simp only [sh, max_eq_right h]
      have h1 : (s : ℝ) * (η - |t|) ≤ η - |t| := mul_le_of_le_one_left h s.2.2
      have h2 := mul_nonneg s.2.1 h
      constructor <;> linarith [le_abs_self t, ht.1]
  let g : I × (S × Ioo (-1 : ℝ) 1) → M := fun q => B.slab (q.2.1, ⟨_, hsh q.1 _ q.2.2.2⟩)
  have hg : Continuous g := B.isOpenEmbedding.continuous.comp (by fun_prop)
  let F : I × M → M := fun q =>
    if h : q.2 ∈ range B.slab then g (q.1, e.symm ⟨q.2, h⟩) else q.2
  have hF : ∀ s p, F (s, B.slab p) = g (s, p) := fun s p => by
    simp only [F, dif_pos (mem_range_self p)]
    exact congrArg (fun r => g (s, r)) (e.symm_apply_apply p)
  have hfix : ∀ (s : I) (p : S × Ioo (-1 : ℝ) 1), η ≤ |(p.2 : ℝ)| → g (s, p) = B.slab p :=
    fun s p hp => congrArg B.slab (Prod.ext rfl (Subtype.ext (by
      simp only [sh, max_eq_left (show η - |(p.2 : ℝ)| ≤ 0 by linarith), mul_zero, add_zero])))
  let supp : Set M := B.slab '' {p | |(p.2 : ℝ)| ≤ η}
  have hsupp : IsClosed supp := by
    refine (IsCompact.image ?_ B.isOpenEmbedding.continuous).isClosed
    rw [show {p : S × Ioo (-1 : ℝ) 1 | |(p.2 : ℝ)| ≤ η} =
      univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ η} by ext p; simp]
    refine isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_)
    convert isCompact_Icc (a := -η) (b := η)
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ abs_le.1 hu,
      fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun q => by
    by_cases h : q.2 ∈ range B.slab
    · obtain ⟨p, hp⟩ := h
      rw [show q = (q.1, B.slab p) from Prod.ext rfl hp.symm]
      refine ((IsOpenEmbedding.id.prodMap B.isOpenEmbedding).continuousAt_iff (x := (q.1, p))).1 ?_
      exact (hg.continuousAt (x := (q.1, p))).congr (Eventually.of_forall fun r => (hF r.1 r.2).symm)
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.eventually (hsupp.isOpen_compl.mem_nhds fun hx =>
        h (image_subset_range _ _ hx))] with w hw
      by_cases hw' : w.2 ∈ range B.slab
      · obtain ⟨p, hp⟩ := hw'
        rw [show w = (w.1, B.slab p) from Prod.ext rfl hp.symm, hF]
        exact (hfix _ _ (le_of_not_ge fun hle => hw ⟨p, hle, hp⟩)).symm
      · simp only [F, dif_neg hw']
  have hpos : ∀ p, B.slab p ∈ Q → 0 ≤ (p.2 : ℝ) := fun p hp => by
    have := hQ0 _ hp (.inl (B.slab_mem_dom p))
    rw [B.fn_eq_level (B.slab_mem_dom p) fun hc => disjoint_left.1 hQc hp hc, B.level_slab] at this
    exact nonneg_of_mul_nonneg_right this B.width_pos
  have hval : ∀ (s : I) (p : S × Ioo (-1 : ℝ) 1), B.slab p ∈ Q → (p.2 : ℝ) < η →
      sh s p.2 = p.2 + s * (η - p.2) := fun s p hp ht => by
    simp only [sh]
    rw [abs_of_nonneg (hpos p hp), max_eq_right (by linarith)]
  refine ⟨⟨fun q => F (q.1, q.2), hFc.comp (by fun_prop)⟩, fun z => ?_, fun q => ?_, fun z => ?_⟩
  · show F (0, (z : M)) = z
    by_cases h : (z : M) ∈ range B.slab
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hF]
      exact congrArg B.slab (Prod.ext rfl (Subtype.ext (by simp [sh])))
    · exact dif_neg h
  · show F (q.1, (q.2 : M)) ∈ _ → 0 ≤ B.fn (F (q.1, (q.2 : M)))
    intro hmem
    by_cases h : (q.2 : M) ∈ range B.slab
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hF]
      rcases le_or_gt η (p.2 : ℝ) with ht | ht
      · rw [hfix _ _ (ht.trans (le_abs_self _)), hp]
        exact hQ0 _ q.2.2 (.inl (hp ▸ B.slab_mem_dom p))
      have hpQ : B.slab p ∈ Q := hp.symm ▸ q.2.2
      have h0 := hpos p hpQ
      have hv := hval q.1 p hpQ ht
      have hin : sh q.1 p.2 ∈ Icc 0 η := by
        rw [hv]
        constructor <;> nlinarith [q.1.2.1, q.1.2.2]
      have hnc : g (q.1, p) ∉ B.core := fun hc => by
        have := hgood (p.1, ⟨(p.2 : ℝ), h0, by linarith⟩, ⟨sh q.1 p.2, hin.1, by linarith [hin.2]⟩)
          ⟨hpQ, hc⟩
        simp only at this
        linarith [max_le ht.le hin.2]
      rw [B.fn_eq_level (B.slab_mem_dom _) hnc, B.level_slab]
      exact mul_nonneg B.width_pos.le hin.1
    · rw [show F (q.1, (q.2 : M)) = q.2 from dif_neg h] at hmem ⊢
      exact hQ0 _ q.2.2 hmem
  · show F (1, (z : M)) ∉ S
    by_cases h : (z : M) ∈ range B.slab
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hF]
      intro hmem
      have h0 : sh 1 p.2 = 0 := (B.slab_mem_iff _).1 hmem
      rcases le_or_gt η (p.2 : ℝ) with ht | ht
      · simp only [sh, max_eq_left (show η - |(p.2 : ℝ)| ≤ 0 by
          linarith [le_abs_self (p.2 : ℝ)])] at h0
        linarith
      · have := hval 1 p (hp.symm ▸ z.2) ht
        simp only [Icc.coe_one] at this
        linarith
    · rw [show F (1, (z : M)) = z from dif_neg h]
      exact fun hS => h ⟨(⟨z, hS⟩, ⟨0, by norm_num⟩), B.slab_zero _⟩

/-- Off the old surface the manifold moves out of the tube, and the positive side stays. -/
theorem exists_retraction [T2Space M] :
    ∃ r : C((Sᶜ : Set M), M), (∀ z, r z ∉ S) ∧
      (∀ z, r z ∈ B.chart.source → B.coord (r z) 1 ∈ Ioo (0 : ℝ) 1 → 0 ≤ B.fn (r z)) ∧
      ∀ z : (Sᶜ : Set M), ((z : M) ∈ B.dom ∪ B.chart.source → 0 ≤ B.fn z) → r z = z := by
  classical
  obtain ⟨R, hRc, hR, hRiff⟩ := exists_radius B.margin_pos B.margin_lt
  let U : Set M := B.chart.source ∩ B.chart ⁻¹' {p | p.1 1 ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := B.chart.isOpen_inter_preimage
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1))
  have hmem : ∀ x ∈ U, raiseBand (R (B.coord x 1)) (B.coord x) ∈ B.chart.target := fun x hx =>
    B.raise_mem_target hx.1 ((hR _ (Ioo_subset_Icc_self hx.2)).1.2.trans_lt (by norm_num))
  let r : (Sᶜ : Set M) → M := fun z =>
    if (z : M) ∈ U then B.chart.symm (raiseBand (R (B.coord z 1)) (B.coord z)) else z
  have hval : ∀ z : (Sᶜ : Set M), (z : M) ∈ U → r z ∈ B.chart.source ∧
      B.coord (r z) = (raiseBand (R (B.coord z 1)) (B.coord z)).1 := fun z hz => by
    simp only [r, if_pos hz]
    exact ⟨B.chart.map_target (hmem _ hz),
      congrArg Subtype.val (B.chart.right_inv (hmem _ hz))⟩
  have hfix : ∀ z : (Sᶜ : Set M), ((z : M) ∈ U → R (B.coord z 1) ≤ radiusSq (B.coord z)) →
      r z = z := fun z h => by
    by_cases hz : (z : M) ∈ U
    · simp only [r, if_pos hz]
      rw [raiseBand_eq_self (B.coord_zero_nonneg z) (h hz)]
      exact B.chart.left_inv hz.1
    · exact if_neg hz
  refine ⟨⟨r, continuous_iff_continuousAt.2 fun z => ?_⟩, fun z => ?_, fun z => ?_,
    fun z h => hfix z fun hz => (hRiff _ (Ioo_subset_Icc_self hz.2)).1
      ((B.fn_of_source hz.1) ▸ h (.inr hz.1))⟩
  · by_cases hz : (z : M) ∈ U
    · refine ContinuousAt.congr (f := fun z : (Sᶜ : Set M) =>
        B.chart.symm (raiseBand (R (B.coord z 1)) (B.coord z))) ?_ ?_
      · have hc : ContinuousAt (fun w : (Sᶜ : Set M) => B.coord w) z :=
          (B.continuousAt_coord hz.1).comp continuous_subtype_val.continuousAt
        have h1 : ContinuousAt (fun w : (Sᶜ : Set M) => R (B.coord w 1)) z :=
          ContinuousAt.comp (g := R) (hRc.continuousAt (Icc_mem_nhds
            (show 0 < B.coord z 1 from hz.2.1) (show B.coord z 1 < 1 from hz.2.2)))
            ((show Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 1 by fun_prop).continuousAt.comp hc)
        exact ContinuousAt.comp (B.chart.continuousAt_symm (hmem _ hz))
          (continuous_raiseBand.continuousAt.comp (h1.prodMk hc))
      · filter_upwards [continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hz)] with w hw
        exact (if_pos hw).symm
    · have hnot : (z : M) ∉ {x | x ∈ B.chart.source ∧ B.coord x 1 ∈ Icc (0 : ℝ) 1 ∧
          radiusSq (B.coord x) ≤ 1 / 2} := fun ⟨hs, hx, _⟩ => by
        rcases hx.1.eq_or_lt with h0 | h0
        · exact z.2 (B.mem_of_end _ hs (.inl h0.symm))
        rcases hx.2.eq_or_lt with h1 | h1
        · exact z.2 (B.mem_of_end _ hs (.inr h1))
        exact hz ⟨hs, h0, h1⟩
      refine continuous_subtype_val.continuousAt.congr ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((B.isClosed_bandPart (r := 1 / 2) (by norm_num)).isOpen_compl.mem_nhds hnot)] with w hw
      refine (hfix w fun hwU => ?_).symm
      refine (hR _ (Ioo_subset_Icc_self hwU.2)).1.2.trans (le_of_not_ge fun hle => hw ?_)
      exact ⟨hwU.1, Ioo_subset_Icc_self hwU.2, hle⟩
  · show r z ∉ S
    by_cases hz : (z : M) ∈ U
    · intro hS
      rcases (B.mem_iff_of_source (hval z hz).1).1 hS with h | h <;>
        rw [(hval z hz).2, raiseBand_apply_one] at h
      exacts [hz.2.1.ne' h, hz.2.2.ne h]
    · rw [show r z = z from if_neg hz]
      exact z.2
  · show r z ∈ B.chart.source → B.coord (r z) 1 ∈ Ioo (0 : ℝ) 1 → 0 ≤ B.fn (r z)
    intro hs hx
    by_cases hz : (z : M) ∈ U
    · rw [B.fn_of_source hs]
      refine (hRiff _ (Ioo_subset_Icc_self hx)).2 ?_
      rw [(hval z hz).2, raiseBand_apply_one, radiusSq_raiseBand (B.coord_zero_nonneg z)]
      exact le_max_right _ _
    · rw [show r z = z from if_neg hz] at hs hx
      exact absurd ⟨hs, hx⟩ hz

end SlabBand

end Canon

end
