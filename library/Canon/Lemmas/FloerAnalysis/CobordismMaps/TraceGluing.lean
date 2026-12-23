/-
The four-manifold of a two-handle attached to the cylinder, with its corner rounded.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.HandleCoordinates
import Canon.Lemmas.Kirby.ZeroTrace.RoundedGluing
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The trace of a tube as a smooth manifold

The cylinder without a compact neighbourhood of the attaching region and the rounded handle
`Kirby.HandleRounding.region` are glued by the coordinates of the handle at the tube.  The result
is a compact Hausdorff smooth four-manifold with boundary.

## Main definitions

* `FloerAnalysis.cylRegion T`: the part of the cylinder.
* `FloerAnalysis.traceGluing T`: the gluing data.

## Main results

* `FloerAnalysis.traceGluing_isSmooth`, `FloerAnalysis.t2Space_traceGluing`,
  `FloerAnalysis.compactSpace_traceGluing`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The closed solid torus of radius `r` in coordinates over one period. -/
def torusOfRadius (r : ℝ) : Set X.carrier :=
  T 0 '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) r)

/-- The solid torus of radius `r` consists of the points of the tube of radius at most `r`. -/
theorem mem_torusOfRadius_iff {r : ℝ} {y : X.carrier} :
    y ∈ torusOfRadius T r ↔ y ∈ range (T 0) ∧ ‖(handleCoord T y).2‖ ≤ r := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self _, (norm_handleCoord_snd T p).trans_le (mem_closedBall_zero_iff.1 hp.2)⟩
  · rintro ⟨⟨⟨t, w⟩, rfl⟩, h⟩
    rw [norm_handleCoord_snd] at h
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨?_, mem_closedBall_zero_iff.2 h⟩, ?_⟩
    · have h' := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at h'
      exact Ico_subset_Icc_self h'
    · rw [toIcoMod, sub_eq_add_neg, ← neg_smul, zsmul_eq_mul]
      exact T.apply_add_two_pi_int t _ w

/-- The solid torus of a radius is closed. -/
theorem isClosed_torusOfRadius (r : ℝ) : IsClosed (torusOfRadius T r) :=
  ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous 0)).isClosed

/-- The compact neighbourhood of the attaching region in the cylinder. -/
def attachingNhd : Set (cylinderSpace X) :=
  {z | 9 / 10 ≤ cylTime z ∧ cylPoint z ∈ torusOfRadius T (11 / 10)}

/-- The neighbourhood of the attaching region is closed. -/
theorem isClosed_attachingNhd : IsClosed (attachingNhd T) :=
  (isClosed_le continuous_const continuous_cylTime).inter
    ((isClosed_torusOfRadius T _).preimage continuous_cylPoint)

/-- The part of the cylinder. -/
def cylRegion : TopologicalSpace.Opens (cylinderSpace X) :=
  ⟨(attachingNhd T)ᶜ, (isClosed_attachingNhd T).isOpen_compl⟩

/-- The bottom of the cylinder lies in its part. -/
theorem cylMk_zero_mem (y : X.carrier) : cylMk 0 y ∈ cylRegion T := fun h => by
  have h1 := h.1
  rw [cylTime_cylMk ⟨le_rfl, zero_le_one⟩] at h1
  norm_num at h1

/-- The part of the cylinder that is glued to the handle. -/
def cylOverlap : TopologicalSpace.Opens (cylRegion T) :=
  ⟨{z | 3 / 4 < cylTime (z : cylinderSpace X) ∧ cylPoint (z : cylinderSpace X) ∈ range (T 0)},
    (isOpen_lt continuous_const (continuous_cylTime.comp continuous_subtype_val)).inter
      ((T.isOpenMap 0).isOpen_range.preimage (continuous_cylPoint.comp continuous_subtype_val))⟩

open Classical in
/-- The gluing map, with a default value off the overlap. -/
def traceGlue (q : region) : cylRegion T :=
  if h : cylMk (2 - ‖(q : ℂ × ℂ).1‖) (attach T q) ∈ cylRegion T then ⟨_, h⟩
  else ⟨_, cylMk_zero_mem T X.basepoint⟩

/-- The inverse of the gluing map, with a default value off the overlap. -/
def traceGlueInv (z : cylRegion T) : region :=
  toRegion (toHandle T (cylTime (z : cylinderSpace X), cylPoint (z : cylinderSpace X)))

/-- Times of points of the overlap on the handle. -/
theorem two_sub_norm_mem {q : region} (hq : q ∈ handleOverlap) :
    2 - ‖(q : ℂ × ℂ).1‖ ∈ Icc (0 : ℝ) 1 ∧ 3 / 4 < 2 - ‖(q : ℂ × ℂ).1‖ := by
  obtain ⟨⟨-, h2⟩, h3⟩ := mem_shell_of_mem_handleOverlap hq
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- On the overlap the gluing map is given by the coordinates of the handle. -/
theorem val_traceGlue {q : region} (hq : q ∈ handleOverlap) :
    (traceGlue T q : cylinderSpace X) = cylMk (2 - ‖(q : ℂ × ℂ).1‖) (attach T q) := by
  rw [traceGlue, dif_pos]
  rintro ⟨h1, h2⟩
  rw [cylTime_cylMk (two_sub_norm_mem hq).1] at h1
  rw [cylPoint_cylMk, mem_torusOfRadius_iff, handleCoord_attach] at h2
  rcases hq.2 with h | h
  · linarith
  · linarith [h2.2]

/-- The gluing map lands in the overlap. -/
theorem traceGlue_mem {q : region} (hq : q ∈ handleOverlap) : traceGlue T q ∈ cylOverlap T := by
  show _ < cylTime (traceGlue T q : cylinderSpace X) ∧ _
  rw [val_traceGlue T hq, cylTime_cylMk (two_sub_norm_mem hq).1]
  exact ⟨(two_sub_norm_mem hq).2, attach_mem_range T _⟩

/-- A point of the overlap on the cylinder has its handle coordinates in the overlap on the
handle. -/
theorem toHandle_mem {z : cylRegion T} (hz : z ∈ cylOverlap T) :
    ∃ h : toHandle T (cylTime (z : cylinderSpace X), cylPoint (z : cylinderSpace X)) ∈ region,
      (⟨_, h⟩ : region) ∈ handleOverlap := by
  set q := toHandle T (cylTime (z : cylinderSpace X), cylPoint (z : cylinderSpace X)) with hq
  have hle := (cylTime_mem (z : cylinderSpace X)).2
  have h1 : ‖q.1‖ = 2 - cylTime (z : cylinderSpace X) :=
    norm_toHandle_fst T (show cylTime (z : cylinderSpace X) ≤ 2 by linarith) hz.2
  have h2 : 11 / 10 < ‖q.1‖ ∨ 11 / 10 < ‖q.2‖ := by
    by_contra h
    push Not at h
    exact z.2 ⟨by linarith [h.1], (mem_torusOfRadius_iff T).2 ⟨hz.2, h.2⟩⟩
  have hlt : ‖q.1‖ < 5 / 4 := by linarith [hz.1]
  refine ⟨(mem_region_iff_of_push_eq_zero ?_).2 ⟨hlt, Or.inl (by linarith)⟩,
    show 3 / 4 < ‖q.1‖ by linarith, h2⟩
  rcases h2 with h | h
  · exact push_eq_zero (Or.inr (Or.inl (by linarith)))
  · exact push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith))))

/-- On the overlap the inverse gluing map is given by the handle coordinates. -/
theorem val_traceGlueInv {z : cylRegion T} (hz : z ∈ cylOverlap T) :
    (traceGlueInv T z : ℂ × ℂ) =
      toHandle T (cylTime (z : cylinderSpace X), cylPoint (z : cylinderSpace X)) :=
  val_toRegion (toHandle_mem T hz).1

/-- The gluing map is smooth on the overlap. -/
theorem contMDiffAt_traceGlue {q : region} (hq : q ∈ handleOverlap) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (traceGlue T) q := by
  have hne : (q : ℂ × ℂ).1 ≠ 0 := ne_zero_of_mem_shell (mem_shell_of_mem_handleOverlap hq).1
  have hval := Manifold.DomainChart.contMDiff_val exists_domainChart q
  have hev := handleOverlap.isOpen.mem_nhds hq
  refine (ContMDiffAt.subtypeVal_comp_iff (cylRegion T) (traceGlue T) q).1 ?_
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (Filter.mem_of_superset hev fun z hz => val_traceGlue T hz)
  refine contMDiffAt_cylMk ?_ ((contMDiffAt_attach T hne).comp q hval)
    (Filter.mem_of_superset hev fun z hz => (two_sub_norm_mem hz).1)
  exact ((contDiffAt_const (c := (2 : ℝ))).sub (contDiffAt_norm_fst hne)).contMDiffAt.comp q hval

/-- The inverse gluing map is smooth on the overlap. -/
theorem contMDiffAt_traceGlueInv {z : cylRegion T} (hz : z ∈ cylOverlap T) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (traceGlueInv T) z := by
  refine Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart _ _ _ ?_
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (Filter.mem_of_superset ((cylOverlap T).isOpen.mem_nhds hz) fun w hw => val_traceGlueInv T hw)
  exact (contMDiffAt_toHandle T (z := (cylTime (z : cylinderSpace X), cylPoint _)) hz.2).comp z
    ((contMDiff_cylTime.comp contMDiff_subtype_val).contMDiffAt.prodMk
      (contMDiff_cylPoint.comp contMDiff_subtype_val).contMDiffAt)

/-- The data gluing the rounded handle to the cylinder. -/
def traceGluing : Manifold.OpenGluing region (cylRegion T) where
  U := handleOverlap
  V := cylOverlap T
  σ := traceGlue T
  τ := traceGlueInv T
  σ_mem _ hq := traceGlue_mem T hq
  τ_mem z hz := by
    obtain ⟨h, h'⟩ := toHandle_mem T hz
    rwa [show traceGlueInv T z = ⟨_, h⟩ from Subtype.ext (val_toRegion h)]
  τ_σ q hq := Subtype.ext <| by
    rw [val_traceGlueInv T (traceGlue_mem T hq), val_traceGlue T hq,
      cylTime_cylMk (two_sub_norm_mem hq).1, cylPoint_cylMk, toHandle_attach]
  σ_τ z hz := Subtype.ext <| by
    have hle := (cylTime_mem (z : cylinderSpace X)).2
    obtain ⟨h, h'⟩ := toHandle_mem T hz
    have he : traceGlueInv T z = ⟨_, h⟩ := Subtype.ext (val_toRegion h)
    rw [val_traceGlue T (he ▸ h'), val_traceGlueInv T hz,
      norm_toHandle_fst T (show cylTime (z : cylinderSpace X) ≤ 2 by linarith) hz.2,
      attach_toHandle T (show cylTime (z : cylinderSpace X) < 2 by linarith) hz.2,
      sub_sub_cancel, cylMk_cylTime_cylPoint]
  continuousOn_σ _ hq := (contMDiffAt_traceGlue T hq).continuousAt.continuousWithinAt
  continuousOn_τ _ hz := (contMDiffAt_traceGlueInv T hz).continuousAt.continuousWithinAt

/-- The gluing data are smooth. -/
theorem traceGluing_isSmooth : (traceGluing T).IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun _ hq => contMDiffAt_traceGlue T hq, fun _ hz => contMDiffAt_traceGlueInv T hz⟩

/-- The trace of a tube. -/
abbrev traceSpace : Type := (traceGluing T).Space

/-- The trace is a smooth manifold. -/
instance isManifold_traceSpace : IsManifold (𝓡∂ 4) ∞ (traceSpace T) :=
  Manifold.OpenGluing.isManifold (traceGluing_isSmooth T)

/-- The trace is Hausdorff. -/
instance t2Space_traceGluing : T2Space (traceSpace T) := by
  refine (traceGluing T).t2Space fun q z hq hz => ?_
  rcases lt_or_ge ‖(q : ℂ × ℂ).1‖ 1 with h1 | h1
  · refine ⟨{x : region | ‖(x : ℂ × ℂ).1‖ < 1}, univ,
      isOpen_lt continuous_subtype_val.fst.norm continuous_const, isOpen_univ, h1, mem_univ _,
      fun x hx hxU => absurd (mem_shell_of_mem_handleOverlap hxU).2 (not_le.2 hx)⟩
  · have hbox : ‖(q : ℂ × ℂ).1‖ ≤ 11 / 10 ∧ ‖(q : ℂ × ℂ).2‖ ≤ 11 / 10 := by
      by_contra h
      rw [not_and_or, not_le, not_le] at h
      exact hq ⟨by linarith, h⟩
    have hne : (q : ℂ × ℂ).1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    set e : cylinderSpace X := cylMk (2 - ‖(q : ℂ × ℂ).1‖) (attach T q) with he
    have hmem : e ∈ attachingNhd T := by
      refine ⟨?_, ?_⟩
      · rw [he, cylTime_cylMk ⟨by linarith, by linarith⟩]
        linarith
      · rw [he, cylPoint_cylMk, mem_torusOfRadius_iff, handleCoord_attach]
        exact ⟨attach_mem_range T _, hbox.2⟩
    obtain ⟨A, B, hA, hB, hqA, hzB, hAB⟩ :=
      t2_separation (show e ≠ (z : cylinderSpace X) from fun h => z.2 (h ▸ hmem))
    have hc : ContinuousAt
        (fun x : region => cylMk (X := X) (2 - ‖(x : ℂ × ℂ).1‖) (attach T x)) q := by
      have h2 : ContinuousAt (fun x : region => attach T x) q :=
        ((contMDiffAt_attach T hne).continuousAt.comp continuous_subtype_val.continuousAt)
      exact ((continuous_projIcc.comp
        (continuous_const.sub continuous_subtype_val.fst.norm)).continuousAt).prodMk h2
    obtain ⟨A', hA'sub, hA', hqA'⟩ := _root_.mem_nhds_iff.1 (hc.preimage_mem_nhds (hA.mem_nhds hqA))
    refine ⟨A', Subtype.val ⁻¹' B, hA', hB.preimage continuous_subtype_val, hqA', hzB,
      fun x hx hxU hxB => Set.disjoint_left.1 hAB (hA'sub hx) ?_⟩
    beta_reduce
    rw [← val_traceGlue T hxU]
    exact hxB

/-- The trace is compact. -/
instance compactSpace_traceGluing : CompactSpace (traceSpace T) := by
  have hreg : IsClosed ({q : ℂ × ℂ | ‖q.1‖ ≤ 6 / 5 ∧ ‖q.2‖ ≤ 6 / 5 ∧
      0 ≤ wCoord q + CornerRounding.profile (uCoord q)}) :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (isClosed_le continuous_const continuous_regionFun))
  have hcpt : IsCompact ({q : ℂ × ℂ | ‖q.1‖ ≤ 6 / 5 ∧ ‖q.2‖ ≤ 6 / 5 ∧
      0 ≤ wCoord q + CornerRounding.profile (uCoord q)}) :=
    ((isCompact_closedBall (0 : ℂ) (6 / 5)).prod
      (isCompact_closedBall (0 : ℂ) (6 / 5))).of_isClosed_subset hreg
      fun q hq => ⟨mem_closedBall_zero_iff.2 hq.1, mem_closedBall_zero_iff.2 hq.2.1⟩
  have hO : IsOpen {z : cylinderSpace X | 4 / 5 < cylTime z ∧
      cylPoint z ∈ T 0 '' {p | ‖p.2‖ < 6 / 5}} :=
    (isOpen_lt continuous_const continuous_cylTime).inter
      ((T.isOpenMap 0 _ (isOpen_lt continuous_snd.norm continuous_const)).preimage
        continuous_cylPoint)
  have hK₂ : IsCompact (Subtype.val ⁻¹' {z : cylinderSpace X | 4 / 5 < cylTime z ∧
      cylPoint z ∈ T 0 '' {p | ‖p.2‖ < 6 / 5}}ᶜ : Set (cylRegion T)) := by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
      hO.isClosed_compl.isCompact
    rw [Subtype.range_coe]
    rintro z hz ⟨h1, h2⟩
    obtain ⟨p, hp, hpe⟩ := h2
    exact hz ⟨by linarith, p, show ‖p.2‖ < 6 / 5 by
      linarith [mem_closedBall_zero_iff.1 hp.2], hpe⟩
  refine (traceGluing T).compactSpace
    (K₁ := {q : region | ‖(q : ℂ × ℂ).1‖ ≤ 6 / 5 ∧ ‖(q : ℂ × ℂ).2‖ ≤ 6 / 5}) ?_ hK₂
    (fun q => ?_) fun z => ?_
  · convert (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (f := (Subtype.val : region → _))
      (K := {q : ℂ × ℂ | ‖q.1‖ ≤ 6 / 5 ∧ ‖q.2‖ ≤ 6 / 5 ∧
        0 ≤ wCoord q + CornerRounding.profile (uCoord q)}) ?_).2 hcpt using 1
    · ext q
      exact ⟨fun h => ⟨h.1, h.2, q.2.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
    · rw [Subtype.range_coe]
      exact fun q hq => ⟨by linarith [hq.1], hq.2.2⟩
  · by_cases h : ‖(q : ℂ × ℂ).1‖ ≤ 6 / 5 ∧ ‖(q : ℂ × ℂ).2‖ ≤ 6 / 5
    · exact Or.inl h
    · have hone : 1 ≤ ‖(q : ℂ × ℂ).1‖ := by
        by_contra hlt
        have hb : 6 / 5 < ‖(q : ℂ × ℂ).2‖ := lt_of_not_ge fun h2 => h ⟨by linarith, h2⟩
        have := (mem_region_iff_of_push_eq_zero
          (push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith)))))).1 q.2
        rcases this.2 with h' | h' <;> linarith
      have h' : 6 / 5 < ‖(q : ℂ × ℂ).1‖ ∨ 6 / 5 < ‖(q : ℂ × ℂ).2‖ := by
        rwa [not_and_or, not_le, not_le] at h
      have hqU : q ∈ handleOverlap :=
        ⟨by linarith, h'.imp (fun h => by linarith) fun h => by linarith⟩
      refine Or.inr ⟨hqU, fun hmem => ?_⟩
      have hmem' : (traceGlue T q : cylinderSpace X) ∈ {z : cylinderSpace X | 4 / 5 < cylTime z ∧
          cylPoint z ∈ T 0 '' {p | ‖p.2‖ < 6 / 5}} := hmem
      rw [val_traceGlue T hqU] at hmem'
      obtain ⟨ht, p, hp, hpe⟩ := hmem'
      rw [cylTime_cylMk (two_sub_norm_mem hqU).1] at ht
      rw [cylPoint_cylMk] at hpe
      have hn : ‖p.2‖ = ‖(q : ℂ × ℂ).2‖ := by
        rw [← norm_handleCoord_snd T p, hpe, handleCoord_attach]
      have hp' : ‖p.2‖ < 6 / 5 := hp
      rcases h' with h' | h' <;> linarith
  · by_cases h : (z : cylinderSpace X) ∈ {z : cylinderSpace X | 4 / 5 < cylTime z ∧
        cylPoint z ∈ T 0 '' {p | ‖p.2‖ < 6 / 5}}
    · obtain ⟨ht, p, hp, hpe⟩ := h
      have hzV : z ∈ cylOverlap T := ⟨by linarith, p, hpe⟩
      refine Or.inr ⟨hzV, ?_⟩
      show ‖(traceGlueInv T z : ℂ × ℂ).1‖ ≤ _ ∧ ‖(traceGlueInv T z : ℂ × ℂ).2‖ ≤ _
      have hle := (cylTime_mem (z : cylinderSpace X)).2
      rw [val_traceGlueInv T hzV,
        norm_toHandle_fst T (show cylTime (z : cylinderSpace X) ≤ 2 by linarith) hzV.2]
      refine ⟨by linarith, ?_⟩
      show ‖(handleCoord T (cylPoint (z : cylinderSpace X))).2‖ ≤ _
      rw [← hpe, norm_handleCoord_snd]
      exact le_of_lt hp
    · exact Or.inl h

end FloerAnalysis

end
