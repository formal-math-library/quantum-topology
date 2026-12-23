/-
An open piece of a surface whose frontier is a collared circle, closed by a point.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# An end of a surface closed by a point

Let `E` be an open subset of a space `X` whose frontier is the core of a band
`β : Circle × ℝ → X` that meets `E` exactly in its positive side.  Collapsing the complement of
`E` to one point gives the capped space `EndCap E`: it consists of `E` and one more point, at which
the band gives a chart of the plane, the polar coordinates being the circle and the height.
So for a surface `X` the capped space is a surface, and it is the target of the collapse of `X`.

## Main definitions

* `HomologyTheories.IsEndBand E β`: the band `β` collars the frontier of `E`.
* `HomologyTheories.EndCap E`, with `EndCap.collapse`, `EndCap.incl` and `EndCap.centre`.
* `HomologyTheories.EndCap.centreChart β`: the chart at the centre.

## Main results

* `HomologyTheories.IsEndBand.t2Space_endCap`, `IsEndBand.hasPlaneCharts_endCap`,
  `IsEndBand.sigmaCompactSpace_endCap`.
* `HomologyTheories.IsEndBand.isCompact_closure_inter_preimage_collapse`: a compact part of the
  capped space meets the closure of `E` in a compact set.
-/

noncomputable section

open Set Function Filter Topology Metric

universe u

namespace HomologyTheories

/-- The band `β` is a collar of the frontier of the open set `E`: it is an open embedding, the
frontier of `E` is its core, and the points of the band in `E` are those of positive height. -/
structure IsEndBand {X : Type u} [TopologicalSpace X] (E : Set X) (β : Circle × ℝ → X) :
    Prop where
  /-- The piece is open. -/
  isOpen : IsOpen E
  /-- The band is open in the space. -/
  isOpenEmbedding : IsOpenEmbedding β
  /-- The points of the band in the piece are those of positive height. -/
  mem_iff : ∀ z t, β (z, t) ∈ E ↔ 0 < t
  /-- The frontier of the piece is the core of the band. -/
  frontier_eq : frontier E = β '' (univ ×ˢ {0})

/-- The open set `E` closed by one point: the space obtained from the ambient space by collapsing
the complement of `E` to a point. -/
def EndCap {X : Type u} (E : Set X) : Type u := Option E

namespace EndCap

variable {X : Type u} {E : Set X}

/-- The inclusion of the piece in the capped space. -/
def incl (a : E) : EndCap E := some a

/-- The point added to the piece. -/
def centre : EndCap E := none

open Classical in
/-- The map of the space onto the capped piece which sends the rest to the centre. -/
def collapse (x : X) : EndCap E := if h : x ∈ E then incl ⟨x, h⟩ else centre

/-- The collapse is the inclusion on the piece. -/
theorem collapse_of_mem {x : X} (hx : x ∈ E) : collapse x = (incl ⟨x, hx⟩ : EndCap E) :=
  dif_pos hx

/-- The collapse sends the rest to the centre. -/
theorem collapse_of_notMem {x : X} (hx : x ∉ E) : collapse x = (centre : EndCap E) :=
  dif_neg hx

/-- The collapse extends the inclusion of the piece. -/
theorem collapse_coe (a : E) : collapse (a : X) = incl a :=
  collapse_of_mem a.2

/-- The inclusion of the piece is injective. -/
theorem injective_incl : Injective (incl : E → EndCap E) :=
  Option.some_injective E

/-- No point of the piece is the centre. -/
theorem incl_ne_centre (a : E) : incl a ≠ centre :=
  Option.some_ne_none a

/-- A point of the capped piece is in the piece or is the centre. -/
theorem eq_centre_or_exists_incl (p : EndCap E) : p = centre ∨ ∃ a, incl a = p := by
  rcases p with - | a
  exacts [.inl rfl, .inr ⟨a, rfl⟩]

/-- The piece is the complement of the centre. -/
theorem range_incl : range (incl : E → EndCap E) = {centre}ᶜ := by
  ext p
  refine ⟨?_, fun hp => (eq_centre_or_exists_incl p).resolve_left hp⟩
  rintro ⟨a, rfl⟩
  exact incl_ne_centre a

/-- The collapse gives the centre exactly outside the piece. -/
theorem collapse_eq_centre_iff {x : X} : (collapse x : EndCap E) = centre ↔ x ∉ E :=
  ⟨fun h hx => incl_ne_centre _ (collapse_of_mem hx ▸ h), collapse_of_notMem⟩

variable [TopologicalSpace X]

/-- The capped piece has the quotient topology of the collapse. -/
instance instTopologicalSpace : TopologicalSpace (EndCap E) :=
  .coinduced collapse inferInstance

/-- A set in the capped piece is open exactly when its preimage in the space is open. -/
theorem isOpen_iff {S : Set (EndCap E)} : IsOpen S ↔ IsOpen (collapse ⁻¹' S) :=
  Iff.rfl

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous (collapse : X → EndCap E) :=
  continuous_coinduced_rng

/-- The polar coordinates of a complex number: its direction, `1` at the origin, and its norm. -/
def polar (w : ℂ) : Circle × ℝ := (Circle.exp (Complex.arg w), ‖w‖)

/-- A complex number is its norm times its direction. -/
theorem polar_snd_mul_fst (w : ℂ) : ((polar w).2 : ℂ) * ((polar w).1 : ℂ) = w := by
  rw [polar, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- Polar coordinates are injective. -/
theorem injective_polar : Injective polar := fun v w h => by
  rw [← polar_snd_mul_fst v, h, polar_snd_mul_fst]

/-- The polar coordinates of a positive multiple of a point of the circle. -/
theorem polar_mul {z : Circle} {t : ℝ} (ht : 0 < t) : polar ((t : ℂ) * (z : ℂ)) = (z, t) := by
  have h : ‖(t : ℂ) * (z : ℂ)‖ = t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  refine Prod.ext (Circle.coe_injective ?_) h
  have hm := polar_snd_mul_fst ((t : ℂ) * (z : ℂ))
  rw [show (polar ((t : ℂ) * (z : ℂ))).2 = t from h] at hm
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') hm

/-- Polar coordinates are continuous away from the origin. -/
theorem continuousOn_polar : ContinuousOn polar {0}ᶜ := by
  refine ContinuousOn.prodMk ?_ continuous_norm.continuousOn
  refine (IsInducing.subtypeVal (t := {x : ℂ | x ∈ Submonoid.unitSphere ℂ})).continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun w : ℂ => w / (‖w‖ : ℂ)) ?_ fun w hw => ?_
  · exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun w hw => by simpa using hw
  · change ((polar w).1 : ℂ) = w / (‖w‖ : ℂ)
    exact (eq_div_iff (by simpa using hw)).2 ((mul_comm _ _).trans (polar_snd_mul_fst w))

/-- The chart of the capped piece at the centre: the band read in polar coordinates. -/
def centreChart (β : Circle × ℝ → X) (w : ℂ) : EndCap E := collapse (β (polar w))

end EndCap

open EndCap

namespace IsEndBand

variable {X : Type u} [TopologicalSpace X] {E : Set X} {β : Circle × ℝ → X} (h : IsEndBand E β)

include h

/-- The inclusion of the piece in the capped space is an open embedding. -/
theorem isOpenEmbedding_incl : IsOpenEmbedding (incl : E → EndCap E) := by
  refine .of_continuous_injective_isOpenMap ?_ injective_incl fun S hS => ?_
  · exact (continuous_collapse.comp continuous_subtype_val).congr collapse_coe
  · refine EndCap.isOpen_iff.2 ?_
    convert h.isOpen.isOpenMap_subtype_val S hS using 1
    ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      refine ⟨a, ha, ?_⟩
      by_cases hx : x ∈ E
      · rw [collapse_of_mem hx] at hax
        exact congrArg Subtype.val (injective_incl hax)
      · exact absurd (hax.trans (collapse_of_notMem hx)) (incl_ne_centre a)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (collapse_coe a).symm⟩

/-- The points of the band of height at most `0` are outside the piece. -/
theorem band_notMem {z : Circle} {t : ℝ} (ht : t ≤ 0) : β (z, t) ∉ E :=
  fun hm => ((h.mem_iff z t).1 hm).not_ge ht

/-- The chart at the centre takes the origin, and only the origin, to the centre. -/
theorem centreChart_eq_centre_iff {w : ℂ} :
    (centreChart β w : EndCap E) = centre ↔ w = 0 := by
  rw [centreChart, collapse_eq_centre_iff, polar, h.mem_iff, not_lt]
  simp

/-- The chart at the centre sends the origin to the centre. -/
theorem centreChart_zero : (centreChart β 0 : EndCap E) = centre :=
  h.centreChart_eq_centre_iff.2 rfl

/-- The collapse of a point of the non-negative half of the band, in the chart at the centre. -/
theorem collapse_band {z : Circle} {t : ℝ} (ht : 0 ≤ t) :
    (collapse (β (z, t)) : EndCap E) = centreChart β ((t : ℂ) * (z : ℂ)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [collapse_of_notMem (h.band_notMem le_rfl), Complex.ofReal_zero, zero_mul,
      h.centreChart_zero]
  · rw [centreChart, polar_mul ht]

/-- The preimage in the space of a round disc about the centre: the complement of the piece and
the band below the radius. -/
theorem preimage_collapse_image_ball {r : ℝ} (hr : 0 < r) :
    collapse ⁻¹' ((centreChart β : ℂ → EndCap E) '' ball 0 r) = Eᶜ ∪ β '' (univ ×ˢ Iio r) := by
  ext x
  constructor
  · rintro ⟨w, hw, he⟩
    by_cases hx : x ∈ E
    · refine .inr ⟨polar w, ⟨trivial, mem_ball_zero_iff.1 hw⟩, ?_⟩
      rw [centreChart, collapse_of_mem hx] at he
      by_cases hb : β (polar w) ∈ E
      · rw [collapse_of_mem hb] at he
        exact congrArg Subtype.val (injective_incl he)
      · rw [collapse_of_notMem hb] at he
        exact absurd he.symm (incl_ne_centre _)
    · exact .inl hx
  · rintro (hx | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact ⟨0, mem_ball_self hr, by rw [h.centreChart_zero, collapse_of_notMem hx]⟩
    · rcases le_or_gt t 0 with h0 | h0
      · exact ⟨0, mem_ball_self hr, by
          rw [h.centreChart_zero, collapse_of_notMem (h.band_notMem h0)]⟩
      · refine ⟨(t : ℂ) * (z : ℂ), mem_ball_zero_iff.2 ?_, (h.collapse_band h0.le).symm⟩
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
        exact ht

/-- Round discs about the centre are open. -/
theorem isOpen_image_ball {r : ℝ} (hr : 0 < r) :
    IsOpen ((centreChart β : ℂ → EndCap E) '' ball 0 r) := by
  rw [EndCap.isOpen_iff, h.preimage_collapse_image_ball hr]
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  by_cases hb : x ∈ β '' (univ ×ˢ Iio r)
  · exact ⟨_, subset_union_right, h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio), hb⟩
  refine ⟨(closure E)ᶜ, fun y hy => .inl fun hyE => hy (subset_closure hyE),
    isClosed_closure.isOpen_compl, fun hxc => hb ?_⟩
  have hxE : x ∉ interior E := fun hi => (hx.resolve_right hb) (interior_subset hi)
  exact image_mono (prod_mono subset_rfl fun s hs => (mem_singleton_iff.1 hs).trans_lt hr)
    (h.frontier_eq ▸ (⟨hxc, hxE⟩ : x ∈ frontier E))

/-- The chart at the centre is continuous. -/
theorem continuous_centreChart : Continuous (centreChart β : ℂ → EndCap E) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · intro S hS
    obtain ⟨O, hOS, hO, hcO⟩ := mem_nhds_iff.1 hS
    rw [h.centreChart_zero] at hcO
    set W := β ⁻¹' (collapse ⁻¹' O)
    have hW : IsOpen W := (EndCap.isOpen_iff.1 hO).preimage h.isOpenEmbedding.continuous
    have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ W := by
      rintro ⟨z, t⟩ ⟨-, rfl⟩
      change collapse (β (z, 0)) ∈ O
      rwa [collapse_of_notMem (h.band_notMem le_rfl)]
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    refine Filter.mem_map.2 (mem_of_superset (ball_mem_nhds 0 hε) fun v hv => hOS ?_)
    refine hUV (a := polar v) ⟨hU trivial, hεV ?_⟩
    simpa [polar] using mem_ball_zero_iff.1 hv
  · exact continuous_collapse.continuousAt.comp (h.isOpenEmbedding.continuous.continuousAt.comp
      (continuousOn_polar.continuousAt (isOpen_ne.mem_nhds hw)))

/-- The chart at the centre is injective. -/
theorem injective_centreChart : Injective (centreChart β : ℂ → EndCap E) := by
  intro v w he
  rcases eq_or_ne v 0 with rfl | hv
  · exact (h.centreChart_eq_centre_iff.1 (he.symm.trans h.centreChart_zero)).symm
  rcases eq_or_ne w 0 with rfl | hw
  · exact absurd (h.centreChart_eq_centre_iff.1 (he.trans h.centreChart_zero)) hv
  have hp : ∀ u : ℂ, u ≠ 0 → β (polar u) ∈ E := fun u hu =>
    (h.mem_iff _ _).2 (norm_pos_iff.2 hu)
  rw [centreChart, centreChart, collapse_of_mem (hp v hv), collapse_of_mem (hp w hw)] at he
  exact injective_polar (h.isOpenEmbedding.injective (congrArg Subtype.val (injective_incl he)))

/-- The chart at the centre is an open embedding. -/
theorem isOpenEmbedding_centreChart : IsOpenEmbedding (centreChart β : ℂ → EndCap E) := by
  refine .of_continuous_injective_isOpenMap h.continuous_centreChart h.injective_centreChart ?_
  intro W hW
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨w, hwW, rfl⟩
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 hwW
    exact ⟨_, image_mono hrW, h.isOpen_image_ball hr, mem_image_of_mem _ (mem_ball_self hr)⟩
  set S : Set (Circle × ℝ) := {q | 0 < q.2 ∧ (q.2 : ℂ) * (q.1 : ℂ) ∈ W}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const continuous_snd).inter (hW.preimage (by fun_prop))
  have hSE : β '' S ⊆ E := by
    rintro _ ⟨⟨z, t⟩, ⟨ht, -⟩, rfl⟩
    exact (h.mem_iff z t).2 ht
  have he : (collapse : X → EndCap E) '' (β '' S) = incl '' (Subtype.val ⁻¹' (β '' S)) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hSE hx⟩, hx, (collapse_coe _).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, collapse_coe a⟩
  refine ⟨collapse '' (β '' S), ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨z, t⟩, ⟨ht, htW⟩, rfl⟩, rfl⟩
    exact ⟨_, htW, (h.collapse_band (le_of_lt ht)).symm⟩
  · rw [he]
    exact h.isOpenEmbedding_incl.isOpenMap _
      ((h.isOpenEmbedding.isOpenMap S hS).preimage continuous_subtype_val)
  · refine mem_image_of_mem _ (mem_image_of_mem _ ⟨norm_pos_iff.2 hw, ?_⟩)
    rwa [polar_snd_mul_fst]

/-- The piece and the disc about the centre cover the capped piece. -/
theorem range_incl_union_range_centreChart :
    range (incl : E → EndCap E) ∪ range (centreChart β) = univ :=
  eq_univ_of_forall fun p => (eq_centre_or_exists_incl p).elim
    (fun hp => .inr ⟨0, h.centreChart_zero.trans hp.symm⟩) .inl

/-- The capped piece is Hausdorff. -/
theorem t2Space_endCap [T2Space X] : T2Space (EndCap E) := by
  have key : ∀ a : E, ∃ U V : Set (EndCap E),
      IsOpen U ∧ IsOpen V ∧ centre ∈ U ∧ incl a ∈ V ∧ Disjoint U V := by
    intro a
    -- a height below the point, if it is in the band
    obtain ⟨r, hr, har⟩ : ∃ r > 0, (a : X) ∉ β '' (univ ×ˢ Icc 0 r) := by
      by_cases ha : (a : X) ∈ range β
      · obtain ⟨⟨z, t⟩, hzt⟩ := ha
        have ht : 0 < t := (h.mem_iff z t).1 (hzt ▸ a.2)
        refine ⟨t / 2, half_pos ht, ?_⟩
        rintro ⟨⟨z', t'⟩, ⟨-, -, ht'⟩, he⟩
        have h2 : t' = t := congrArg Prod.snd (h.isOpenEmbedding.injective (he.trans hzt.symm))
        linarith
      · exact ⟨1, one_pos, fun ⟨q, _, hq⟩ => ha ⟨q, hq⟩⟩
    set K := β '' (univ ×ˢ Icc 0 r)
    have hK : IsClosed K :=
      ((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous).isClosed
    refine ⟨centreChart β '' ball 0 r, incl '' (Subtype.val ⁻¹' Kᶜ), h.isOpen_image_ball hr,
      h.isOpenEmbedding_incl.isOpenMap _ (hK.isOpen_compl.preimage continuous_subtype_val),
      ⟨0, mem_ball_self hr, h.centreChart_zero⟩, ⟨a, har, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ hU ⟨b, hb, rfl⟩
    have hb' : (b : X) ∈ Eᶜ ∪ β '' (univ ×ˢ Iio r) := by
      rw [← h.preimage_collapse_image_ball hr, mem_preimage, collapse_coe]
      exact hU
    rcases hb' with hb' | ⟨⟨z, t⟩, ⟨-, ht⟩, he⟩
    · exact hb' b.2
    · exact hb ⟨(z, t), ⟨trivial, ((h.mem_iff z t).1 (he ▸ b.2)).le, le_of_lt ht⟩, he⟩
  refine ⟨fun p q hpq => ?_⟩
  rcases eq_centre_or_exists_incl p with rfl | ⟨a, rfl⟩ <;>
    rcases eq_centre_or_exists_incl q with rfl | ⟨b, rfl⟩
  · exact absurd rfl hpq
  · exact key b
  · obtain ⟨U, V, hU, hV, hc, ha, hd⟩ := key a
    exact ⟨V, U, hV, hU, ha, hc, hd.symm⟩
  · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation fun hab : a = b => hpq (congrArg incl hab)
    exact ⟨incl '' U, incl '' V, h.isOpenEmbedding_incl.isOpenMap U hU,
      h.isOpenEmbedding_incl.isOpenMap V hV, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩,
      disjoint_image_of_injective injective_incl hd⟩

/-- The capped piece of a surface is a surface. -/
theorem hasPlaneCharts_endCap (hX : Canon.HasPlaneCharts X) :
    Canon.HasPlaneCharts (EndCap E) := by
  intro p
  rcases eq_centre_or_exists_incl p with rfl | ⟨a, rfl⟩
  · exact ⟨(h.isOpenEmbedding_centreChart.toOpenPartialHomeomorph _).symm,
      by simpa using ⟨0, h.centreChart_zero⟩⟩
  · obtain ⟨e, he⟩ := hX a
    have : Nonempty E := ⟨a⟩
    refine ⟨((h.isOpenEmbedding_incl.toOpenPartialHomeomorph _).symm.trans
      (h.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans e, ?_⟩
    simpa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using he

/-- The capped piece of a second countable space is second countable. -/
theorem secondCountableTopology_endCap [SecondCountableTopology X] :
    SecondCountableTopology (EndCap E) := by
  let U : Bool → Set (EndCap E) := fun b => cond b (range incl) (range (centreChart β))
  have hU : ∀ b, IsOpen (U b) := fun b => by
    cases b
    exacts [h.isOpenEmbedding_centreChart.isOpen_range, h.isOpenEmbedding_incl.isOpen_range]
  have : ∀ b, SecondCountableTopology (U b) := fun b => by
    cases b
    · exact h.isOpenEmbedding_centreChart.isEmbedding.toHomeomorph.symm.isInducing
        |>.secondCountableTopology
    · exact h.isOpenEmbedding_incl.isEmbedding.toHomeomorph.symm.isInducing
        |>.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover hU
    (eq_univ_of_forall fun p => ?_)
  rcases (h.range_incl_union_range_centreChart).ge (mem_univ p) with hp | hp
  exacts [mem_iUnion.2 ⟨true, hp⟩, mem_iUnion.2 ⟨false, hp⟩]

/-- The capped piece of a second countable surface is sigma-compact. -/
theorem sigmaCompactSpace_endCap [SecondCountableTopology X] (hX : Canon.HasPlaneCharts X) :
    SigmaCompactSpace (EndCap E) := by
  have := h.secondCountableTopology_endCap
  choose e he using h.hasPlaneCharts_endCap hX
  let : ChartedSpace ℂ (EndCap E) := ⟨range e, e, he, mem_range_self⟩
  have := ChartedSpace.locallyCompactSpace ℂ (EndCap E)
  infer_instance

/-- A compact subset of the capped piece pulls back to a compact part of the closure of `E`. -/
theorem isCompact_closure_inter_preimage_collapse [T2Space X] {K : Set (EndCap E)}
    (hK : IsCompact K) : IsCompact (closure E ∩ collapse ⁻¹' K) := by
  set O := (centreChart β : ℂ → EndCap E) '' ball 0 1
  have hO : IsOpen O := h.isOpen_image_ball one_pos
  have hsub : K \ O ⊆ range incl := fun p hp => by
    rw [EndCap.range_incl]
    exact fun hc => hp.2 ⟨0, mem_ball_self one_pos, h.centreChart_zero.trans hc.symm⟩
  set A := Subtype.val '' ((incl : E → EndCap E) ⁻¹' (K \ O))
  have hA : IsCompact A :=
    (h.isOpenEmbedding_incl.isInducing.isCompact_preimage' (hK.diff hO) hsub).image
      continuous_subtype_val
  set B := β '' (univ ×ˢ Icc (0 : ℝ) 1)
  have hB : IsCompact B := (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous
  have hclosed : IsClosed (closure E ∩ collapse ⁻¹' K) :=
    isClosed_closure.inter (haveI := h.t2Space_endCap; hK.isClosed.preimage continuous_collapse)
  refine (hA.union hB).of_isClosed_subset hclosed ?_
  rintro x ⟨hxc, hxK⟩
  by_cases hxE : x ∈ E
  · by_cases hxO : collapse x ∈ O
    · rcases (h.preimage_collapse_image_ball one_pos).le hxO with h' | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      · exact absurd hxE h'
      · exact .inr ⟨(z, t), ⟨trivial, ((h.mem_iff z t).1 hxE).le, le_of_lt ht⟩, rfl⟩
    · refine .inl ⟨⟨x, hxE⟩, ?_, rfl⟩
      rw [mem_preimage, ← collapse_of_mem hxE]
      exact ⟨hxK, hxO⟩
  · exact .inr (image_mono
      (prod_mono subset_rfl (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)))
      (h.frontier_eq ▸ (⟨hxc, fun hi => hxE (interior_subset hi)⟩ : x ∈ frontier E)))

end IsEndBand

end HomologyTheories
