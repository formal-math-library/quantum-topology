/-
The pieces of a planar spine and the curves along its loops.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Petal
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.PlaneLog

/-!
# The pieces of a planar spine

The squares, the bands and the connected pieces of the core of a planar spine, and how they meet:
a band meets a square in windows, a loop meets its square in two of them, and the rest of the graph
reaches the vertex of a loop by one stick at most.

## Main results

* `Standardisation.PlanarSpine.stick_unique`: one stick at most at the vertex of a loop.
* `Standardisation.PlanarSpine.core_eq`: the core as pieces of vertices and of edges.
* `Standardisation.PlanarSpine.loop_inter_square`.
-/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace Standardisation

/-- The first coordinate of an end of a band. -/
def endRe (b : Bool) : ℝ := if b then 1 else 0

/-- The points `endRe b + s i` with `|s| ≤ r`. -/
def endSegment (b : Bool) (r : ℝ) : Set ℂ := {endRe b} ×ℂ Icc (-r) r

/-- A band end lies in the unit interval. -/
theorem endRe_mem (b : Bool) : endRe b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endRe]

/-- The band rectangle is compact. -/
theorem isCompact_bandRect : IsCompact bandRect := isCompact_Icc.reProdIm isCompact_Icc

/-- The band rectangle is convex. -/
theorem convex_bandRect : Convex ℝ bandRect :=
  ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (-2 : ℝ) 2).linear_preimage imLm)

/-- The square is compact. -/
theorem isCompact_stdSquare : IsCompact stdSquare := isCompact_Icc.reProdIm isCompact_Icc

/-- The square is convex. -/
theorem convex_stdSquare : Convex ℝ stdSquare :=
  ((convex_Icc (-1 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (-1 : ℝ) 1).linear_preimage imLm)

/-- The middle part of a band is in the band. -/
theorem bandCore_subset : bandCore ⊆ bandRect :=
  fun _ hz => ⟨hz.1, Icc_subset_Icc (by norm_num) (by norm_num) hz.2⟩

/-- The middle part of a band is compact. -/
theorem isCompact_bandCore : IsCompact bandCore := isCompact_Icc.reProdIm isCompact_Icc

/-- An end segment is in the band. -/
theorem endSegment_subset (b : Bool) {r : ℝ} (hr : r ≤ 2) : endSegment b r ⊆ bandRect :=
  fun z hz => ⟨show z.re ∈ Icc (0 : ℝ) 1 by rw [show z.re = endRe b from hz.1]; exact endRe_mem b,
    Icc_subset_Icc (by linarith) hr hz.2⟩

/-- An end segment is connected. -/
theorem isPreconnected_endSegment (b : Bool) (r : ℝ) : IsPreconnected (endSegment b r) :=
  (((convex_singleton (endRe b)).linear_preimage reLm).inter
    ((convex_Icc (-r) r).linear_preimage imLm)).isPreconnected

/-- The strip of a slot is in the square. -/
theorem armRect_subset (k : Fin 3) : armRect k ⊆ stdSquare := by
  rintro z ⟨h1, h2⟩
  rw [abs_le] at h1
  rw [stdSquare, mem_reProdIm, mem_Icc, mem_Icc]
  fin_cases k <;> simp [slotX, slotSign] at h1 h2 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The inner rectangle is in the square. -/
theorem stateRect_subset : stateRect ⊆ stdSquare := fun _ hz =>
  ⟨Icc_subset_Icc (by norm_num) (by norm_num) hz.1, Icc_subset_Icc (by norm_num) (by norm_num) hz.2⟩

/-- The strip of a slot is convex. -/
theorem convex_armRect (k : Fin 3) : Convex ℝ (armRect k) := by
  have : armRect k = (fun z : ℂ => z.re) ⁻¹' Icc (slotX k - 1 / 10) (slotX k + 1 / 10) ∩
      (fun z : ℂ => slotSign k * z.im) ⁻¹' Icc (1 / 2) 1 := by
    ext z
    simp only [armRect, mem_ofPred_eq, mem_inter_iff, mem_preimage, abs_le, mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
  rw [this]
  exact ((convex_Icc _ _).linear_preimage reLm).inter
    ((convex_Icc _ _).linear_preimage (slotSign k • imLm))

/-- The strip of a slot is closed. -/
theorem isClosed_armRect (k : Fin 3) : IsClosed (armRect k) :=
  (isClosed_le ((continuous_re.sub continuous_const).abs) continuous_const).inter
    (isClosed_Icc.preimage (continuous_const.mul continuous_im))

/-- The point of the inner rectangle under a slot. -/
theorem slot_foot_mem (k : Fin 3) :
    (⟨slotX k, slotSign k / 2⟩ : ℂ) ∈ stateRect ∩ armRect k := by
  refine ⟨?_, ?_⟩
  · rw [stateRect, mem_reProdIm]
    fin_cases k <;> norm_num [slotX, slotSign]
  · fin_cases k <;> norm_num [armRect, slotX, slotSign]

/-- An end of the middle part of a band is in the strip of its slot. -/
theorem arm_mem_armRect (k : Fin 3) (b : Bool) {z : ℂ} (hz : z ∈ endSegment b 1) :
    arm k b z ∈ armRect k := by
  obtain ⟨hre : z.re = endRe b, him⟩ := hz
  simp only [mem_preimage, mem_Icc] at him
  obtain ⟨h1, h2⟩ := him
  show |(arm k b z).re - slotX k| ≤ 1 / 10 ∧ slotSign k * (arm k b z).im ∈ Icc (1 / 2 : ℝ) 1
  fin_cases k <;> cases b <;> simp [arm, hre, endRe, slotSign, slotX, abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- The window of a slot is in the square. -/
theorem arm_endSegment_mem (k : Fin 3) (b : Bool) {z : ℂ} (hz : z ∈ endSegment b 2) :
    arm k b z ∈ stdSquare := by
  obtain ⟨hre : z.re = endRe b, him⟩ := hz
  simp only [mem_preimage, mem_Icc] at him
  obtain ⟨h1, h2⟩ := him
  rw [stdSquare, mem_reProdIm]
  fin_cases k <;> cases b <;> simp [arm, hre, endRe, slotSign, slotX] <;>
    (try constructor) <;> linarith

/-- The level of a gauge below a height, moved up, is connected and in the square. -/
theorem isPreconnected_level {w r y₀ : ℝ} (hw : 0 < w) (hr : 0 < r) (hy : y₀ < 1) :
    IsPreconnected {z : ℂ | z.im ≤ 1 ∧ uGauge w r (z - (y₀ : ℂ) * I) = 1} := by
  obtain ⟨U, hU, -, hinj, hUlev, hU1, hU0, hsurj⟩ := exists_uCurve hw hr
  have him : ∀ t, (U t + (y₀ : ℂ) * I).im ≤ 1 ↔ t ∈ Icc (-(2 - y₀)) (2 - y₀) := by
    intro t
    simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero,
      mem_Icc]
    rcases le_total 1 t with h | h
    · rw [hU1 t h]
      exact ⟨fun h' => ⟨by linarith, by linarith⟩, fun h' => by linarith [h'.2]⟩
    rcases le_total t (-1) with h' | h'
    · rw [hU0 t h']
      exact ⟨fun h'' => ⟨by linarith, by linarith⟩, fun h'' => by linarith [h''.1]⟩
    refine ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ?_⟩
    rcases lt_or_ge (U t).im 0 with hn | hn
    · linarith
    have hlev := (hUlev t).2
    rw [uGauge_of_im_nonneg hn, div_eq_one_iff_eq hw.ne'] at hlev
    rcases abs_eq hw.le |>.1 hlev with he | he
    · have := hinj ((hU1 ((U t).im + 1) (by linarith)).trans
        (Complex.ext he.symm (by simp)))
      linarith
    · have := hinj ((hU0 (-((U t).im + 1)) (by linarith)).trans
        (Complex.ext he.symm (by simp)))
      linarith
  have heq : {z : ℂ | z.im ≤ 1 ∧ uGauge w r (z - (y₀ : ℂ) * I) = 1} =
      (fun t => U t + (y₀ : ℂ) * I) '' Icc (-(2 - y₀)) (2 - y₀) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨t, ht⟩ := hsurj _ (mem_gaugeDomain_of_uGauge_eq_one h2) h2
      have hz : U t + (y₀ : ℂ) * I = z := by rw [ht, sub_add_cancel]
      exact ⟨t, (him t).1 (by rw [hz]; exact h1), hz⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(him t).2 ht, by rw [add_sub_cancel_right]; exact (hUlev t).2⟩
  rw [heq]
  exact isPreconnected_Icc.image _ (hU.continuous.add continuous_const).continuousOn

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The part of the core at a vertex. -/
def vertexCore (v : Fin nV) : Set ℂ :=
  S.chart v '' (stateRect ∪ ⋃ p : {p : Fin nE × Bool // S.ends p.1 p.2 = v},
    armRect (S.slot p.1.1 p.1.2))

/-- The band and the square of a loop. -/
def loopPiece (i : Fin g) : Set ℂ :=
  S.band (S.loop i) '' bandRect ∪ S.chart (S.leaf i) '' stdSquare

/-- The squares and bands that do not belong to a loop. -/
def otherPieces (i : Fin g) : Set ℂ :=
  (⋃ v : {v // v ≠ S.leaf i}, S.chart v.1 '' stdSquare) ∪
    ⋃ e : {e // e ≠ S.loop i}, S.band e.1 '' bandRect

/-- A band is continuous on its rectangle. -/
theorem continuousOn_band (e : Fin nE) : ContinuousOn (S.band e) bandRect := by
  obtain ⟨O, -, hO, hc, -⟩ := S.band_embedded e
  exact hc.continuousOn.mono hO

/-- A band is injective on its rectangle. -/
theorem injOn_band (e : Fin nE) : InjOn (S.band e) bandRect := by
  obtain ⟨O, -, hO, -, hi, -⟩ := S.band_embedded e
  exact hi.mono hO

/-- At its ends a band is the straight continuation of the squares. -/
theorem band_end (e : Fin nE) (b : Bool) {z : ℂ} (hz : z ∈ endSegment b 2) :
    S.band e z = S.chart (S.ends e b) (arm (S.slot e b) b z) :=
  (S.band_eq e b z (endSegment_subset b le_rfl hz) hz.1).eq_of_nhds

/-- A point of a band in a square is at an end at that vertex. -/
theorem exists_end_of_mem_square {e : Fin nE} {v : Fin nV} {z : ℂ} (hz : z ∈ bandRect)
    (hmem : S.band e z ∈ S.chart v '' stdSquare) :
    ∃ b, S.ends e b = v ∧ z ∈ endSegment b 2 :=
  let ⟨b, hb, hre⟩ := S.band_inter_square e v z hz hmem
  ⟨b, hb, hre, hz.2⟩

/-- At most one half edge not of the loop is at the vertex of a loop. -/
theorem stick_unique {i : Fin g} {e e' : Fin nE} {b b' : Bool} (he : e ≠ S.loop i)
    (he' : e' ≠ S.loop i) (hv : S.ends e b = S.leaf i) (hv' : S.ends e' b' = S.leaf i) :
    e = e' ∧ b = b' :=
  S.slot_injective (hv.trans hv'.symm)
    ((S.slot_eq_zero_of_ends_leaf hv he).trans (S.slot_eq_zero_of_ends_leaf hv' he').symm)

/-- The part of the core at a vertex is in its square. -/
theorem vertexCore_subset (v : Fin nV) : S.vertexCore v ⊆ S.chart v '' stdSquare :=
  image_mono (union_subset stateRect_subset (iUnion_subset fun _ => armRect_subset _))

/-- The part of the core at a vertex is connected. -/
theorem isPreconnected_vertexCore (v : Fin nV) : IsPreconnected (S.vertexCore v) := by
  refine IsPreconnected.image ?_ _ (S.chart v).continuous.continuousOn
  have h0 : (0 : ℂ) ∈ stateRect := by rw [stateRect, mem_reProdIm]; norm_num
  have hst : IsPreconnected stateRect :=
    (((convex_Icc _ _).linear_preimage reLm).inter
      ((convex_Icc _ _).linear_preimage imLm)).isPreconnected
  refine isPreconnected_of_forall 0 fun z hz => ?_
  rcases hz with hz | hz
  · exact ⟨stateRect, subset_union_left, h0, hz, hst⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hz
    refine ⟨stateRect ∪ armRect (S.slot p.1.1 p.1.2),
      union_subset_union_right _ (subset_iUnion
        (fun p : {p : Fin nE × Bool // S.ends p.1 p.2 = v} => armRect (S.slot p.1.1 p.1.2)) p),
      Or.inl h0, Or.inr hp, ?_⟩
    exact IsPreconnected.union _ (slot_foot_mem _).1 (slot_foot_mem _).2 hst
      (convex_armRect _).isPreconnected

/-- The part of the core at a vertex is compact. -/
theorem isCompact_vertexCore (v : Fin nV) : IsCompact (S.vertexCore v) :=
  ((isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_iUnion fun _ =>
    isCompact_stdSquare.of_isClosed_subset (isClosed_armRect _) (armRect_subset _))).image
    (S.chart v).continuous

/-- The core is the union of the pieces at vertices and of the middle parts of edges. -/
theorem core_eq : S.core = (⋃ v, S.vertexCore v) ∪ ⋃ e, S.band e '' bandCore := by
  simp only [core, vertexCore, image_union, image_iUnion, iUnion_union_distrib]
  refine congrArg (· ∪ _) (congrArg (_ ∪ ·) ?_)
  ext z
  simp only [mem_iUnion, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨e, b, h⟩
    exact ⟨_, e, b, rfl, h⟩
  · rintro ⟨v, e, b, rfl, h⟩
    exact ⟨e, b, h⟩

/-- The middle part of a band meets a vertex in its piece of the core. -/
theorem band_mem_vertexCore (e : Fin nE) (b : Bool) {z : ℂ} (hz : z ∈ endSegment b 1) :
    S.band e z ∈ S.vertexCore (S.ends e b) := by
  rw [S.band_end e b ⟨hz.1, Icc_subset_Icc (by norm_num) (by norm_num) hz.2⟩]
  exact ⟨_, Or.inr (mem_iUnion.2 ⟨⟨(e, b), rfl⟩, arm_mem_armRect _ _ hz⟩), rfl⟩

/-- The two windows of a loop are all that its band and its square share. -/
theorem loop_inter_square (i : Fin g) :
    S.band (S.loop i) '' bandRect ∩ S.chart (S.leaf i) '' stdSquare =
      S.band (S.loop i) '' endSegment false 2 ∪ S.band (S.loop i) '' endSegment true 2 := by
  have hends : ∀ b, S.ends (S.loop i) b = S.leaf i := fun b => by
    cases b <;> simp [leaf, S.ends_loop i]
  ext w
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hmem⟩
    obtain ⟨b, -, hb⟩ := S.exists_end_of_mem_square hz hmem
    cases b
    exacts [Or.inl ⟨z, hb, rfl⟩, Or.inr ⟨z, hb, rfl⟩]
  · have key : ∀ b, S.band (S.loop i) '' endSegment b 2 ⊆
        S.band (S.loop i) '' bandRect ∩ S.chart (S.leaf i) '' stdSquare := by
      rintro b _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, endSegment_subset b le_rfl hz, rfl⟩, ?_⟩
      rw [S.band_end _ b hz, hends b]
      exact ⟨_, arm_endSegment_mem _ _ hz, rfl⟩
    exact fun hw => hw.elim (fun h => key _ h) fun h => key _ h

end PlanarSpine

end Standardisation
