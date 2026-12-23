import Canon.CobordismProgram.Wall.Proofs.Planar.ChainModels
import Canon.CobordismProgram.Wall.Proofs.Planar.LevelTimes
import Mathlib.Data.Finset.Sort

/-!
# The events of a height along the first time

Over a grid with separate centres the events of a height at a parameter are the centres of the
cuts of the first time and the times between them at which a level meets the wall.  Their number
is fixed by the chain of the height, so in increasing order they move continuously with the
parameter, and when an increasing change of time carries the events of one height with a chain to
those of another with the same chain it respects the signs on the levels.

## Main definitions

* `CobordismProgram.Walls.Planar.IsSeparated I`: the centres in each direction are distinct.
* `CobordismProgram.Walls.Planar.eventTimes`: the events in increasing order.

## Main results

* `CobordismProgram.Walls.Planar.continuous_eventTimes`.
* `CobordismProgram.Walls.Planar.eventTimes_cut`: where the cuts are among the events.
* `CobordismProgram.Walls.Planar.pos_iff_of_eventTimes`: events determine the signs.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism Topology
open CobordismLow.DimensionOne.Lists
open CobordismProgram.Chains (Walks Chain total)

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {l l' : ℕ} {q : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- The centres in each direction are distinct. -/
def IsSeparated (I : IntervalGrid (fun i ↦ (q.unop i).len) l) : Prop :=
  ∀ i s, StrictMono fun j ↦ IntervalFamily.mid (I i) j s

variable (I : IntervalGrid (fun i ↦ (q.unop i).len) l)
  (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ) (s : TopologicalSimplex l)

/-- The centres of the cuts of the first time. -/
abbrev cutCentre (i : Fin ((q.unop 0).len + 1)) (s : TopologicalSimplex l) : ℝ :=
  IntervalFamily.mid (I 0) i s

/-- The meeting times between the first and the last cut. -/
abbrev wallTimes : Set ℝ :=
  meetingTimes (levelValues I F) s (cutCentre I 0 s) (cutCentre I (Fin.last _) s)

/-- The events at a parameter. -/
def eventSet : Set ℝ := range (fun i ↦ cutCentre I i s) ∪ wallTimes I F s

variable {I F}

/-- Between two cuts times are in the span. -/
theorem mem_timeSpan_of_between {s : TopologicalSimplex l} {a b : ℝ} (ha : cutCentre I 0 s ≤ a)
    (hb : b ≤ cutCentre I (Fin.last _) s) {x : ℝ} (hx : x ∈ Icc a b) : (x, s) ∈ timeSpan I :=
  mem_timeSpan I ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- At most one level meets the wall at a time. -/
theorem IsSheetHeight.level_unique (h : IsSheetHeight I F) (hI : IsSeparated I)
    {x : ℝ × TopologicalSimplex l} (hx : x ∈ timeSpan I) (i j : Fin ((q.unop 1).len + 1))
    (hi : levelValues I F x i = 0) (hj : levelValues I F x j = 0) : i = j := by
  rcases lt_trichotomy i j with hlt | e | hlt
  · exact absurd hi (h.levelValues_pos hx ((hI 1 x.2) (Fin.rev_lt_rev.2 hlt)) hj.ge).ne'
  · exact e
  · exact absurd hj (h.levelValues_pos hx ((hI 1 x.2) (Fin.rev_lt_rev.2 hlt)) hi.ge).ne'

section

variable (h : IsSheetHeight I F) (hI : IsSeparated I) {c : Chain q}
  (hc : ∀ s, readHeight h s = c)

include h

/-- A cut is no meeting time. -/
theorem cutCentre_notMem_wallTimes (i : Fin ((q.unop 0).len + 1)) :
    cutCentre I i s ∉ wallTimes I F s := fun hn ↦ hn.2 (h.isOffLevels_centre i s)

/-- There are finitely many events. -/
theorem finite_eventSet : (eventSet I F s).Finite :=
  (finite_range _).union (h.isSlabCurve.finite_meetingTimes fun _ hx ↦ mem_timeSpan I hx)

include hI hc

/-- The crossings up to a cut are counted by the meeting times before it. -/
theorem ncard_meetingTimes_cut (i : Fin ((q.unop 0).len + 1)) :
    (meetingTimes (levelValues I F) s (cutCentre I 0 s) (cutCentre I i s)).ncard = cutTime c i := by
  rw [← h.isSlabCurve.length_readBetween (fun _ hx ↦ mem_timeSpan I hx)
    (fun x hx ↦ h.level_unique hI (mem_timeSpan I hx)) (h.isOffLevels_centre 0 s)
    (h.isOffLevels_centre i s) (IntervalFamily.monotone_mid (I 0) s (Fin.zero_le i)), ← hc s]
  rfl

/-- The events below a cut. -/
theorem ncard_eventSet_lt (i : Fin ((q.unop 0).len + 1)) :
    ((eventSet I F s ∩ Iio (cutCentre I i s))).ncard = i + cutTime c i := by
  have e : (eventSet I F s ∩ Iio (cutCentre I i s)) =
      (fun j ↦ cutCentre I j s) '' Iio i ∪
        meetingTimes (levelValues I F) s (cutCentre I 0 s) (cutCentre I i s) := by
    ext x
    constructor
    · rintro ⟨⟨j, rfl⟩ | hx, hlt⟩
      · exact Or.inl ⟨j, (hI 0 s).lt_iff_lt.1 hlt, rfl⟩
      · exact Or.inr ⟨⟨hx.1.1, hlt.le⟩, hx.2⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨⟨hx₁, hx₂⟩, hx⟩)
      · exact ⟨Or.inl ⟨j, rfl⟩, hI 0 s hj⟩
      · exact ⟨Or.inr ⟨⟨hx₁, hx₂.trans (IntervalFamily.monotone_mid (I 0) s (Fin.le_last i))⟩,
          hx⟩, hx₂.lt_of_ne fun e ↦ hx (e ▸ h.isOffLevels_centre i s)⟩
  have hdisj : Disjoint ((fun j ↦ cutCentre I j s) '' Iio i)
      (meetingTimes (levelValues I F) s (cutCentre I 0 s) (cutCentre I i s)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨j, -, rfl⟩ hx
    exact hx.2 (h.isOffLevels_centre j s)
  rw [e, ncard_union_eq hdisj (toFinite _)
    (h.isSlabCurve.finite_meetingTimes fun _ hx ↦ mem_timeSpan I hx),
    ncard_meetingTimes_cut s h hI hc, ncard_image_of_injective _ (hI 0 s).injective,
    ← Finset.coe_Iio, ncard_coe_finset, Fin.card_Iio]

omit hI hc in
/-- The number of events is fixed by the chain. -/
theorem card_events (hI : IsSeparated I) (hc : ∀ s, readHeight h s = c) :
    (finite_eventSet s h).toFinset.card = (q.unop 0).len + (total c).length + 1 := by
  rw [← ncard_eq_toFinset_card _ (finite_eventSet s h)]
  have hdisj : Disjoint (range fun i ↦ cutCentre I i s) (wallTimes I F s) :=
    disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact cutCentre_notMem_wallTimes s h i hx'
  rw [eventSet, ncard_union_eq hdisj (finite_range _)
    (h.isSlabCurve.finite_meetingTimes fun _ hx ↦ mem_timeSpan I hx),
    ncard_range_of_injective (hI 0 s).injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    ncard_meetingTimes_cut s h hI hc]
  exact Nat.add_right_comm _ _ _

end

section

variable (h : IsSheetHeight I F) (hI : IsSeparated I) {c : Chain q}
  (hc : ∀ s, readHeight h s = c)

/-- **The events in increasing order.** -/
def eventTimes (s : TopologicalSimplex l) : Fin ((q.unop 0).len + (total c).length + 1) → ℝ :=
  (finite_eventSet s h).toFinset.orderEmbOfFin (card_events s h hI hc)

/-- The events increase. -/
theorem strictMono_eventTimes : StrictMono (eventTimes h hI hc s) :=
  OrderEmbedding.strictMono _

/-- The events are all events. -/
theorem range_eventTimes : range (eventTimes h hI hc s) = eventSet I F s := by
  rw [eventTimes, Finset.range_orderEmbOfFin, Finite.coe_toFinset]

/-- An increasing sequence of events is that of all. -/
theorem eq_eventTimes {f : Fin ((q.unop 0).len + (total c).length + 1) → ℝ} (hf : StrictMono f)
    (hmem : ∀ p, f p ∈ eventSet I F s) : f = eventTimes h hI hc s :=
  Finset.orderEmbOfFin_unique _ (fun p ↦ (Finite.mem_toFinset _).2 (hmem p)) hf

/-- The index of a cut among the events. -/
def cutEvent (c : Chain q) (i : Fin ((q.unop 0).len + 1)) :
    Fin ((q.unop 0).len + (total c).length + 1) :=
  ⟨i + cutTime c i, by
    have h₁ := monotone_cutTime c (Fin.le_last i)
    have h₂ : cutTime c (Fin.last _) = (total c).length := rfl
    omega⟩

/-- **A cut follows the cuts before it and the crossings up to it.** -/
theorem eventTimes_cut (i : Fin ((q.unop 0).len + 1)) :
    eventTimes h hI hc s (cutEvent c i) = cutCentre I i s := by
  obtain ⟨r, hr⟩ : cutCentre I i s ∈ range (eventTimes h hI hc s) := by
    rw [range_eventTimes]
    exact Or.inl ⟨i, rfl⟩
  have hlt : (eventSet I F s ∩ Iio (cutCentre I i s)) = eventTimes h hI hc s '' Iio r := by
    rw [← range_eventTimes s h hI hc, ← hr]
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (strictMono_eventTimes s h hI hc).lt_iff_lt.1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, strictMono_eventTimes s h hI hc hp⟩
  have hcount := ncard_eventSet_lt s h hI hc i
  rw [hlt, ncard_image_of_injective _ (strictMono_eventTimes s h hI hc).injective,
    ← Finset.coe_Iio, ncard_coe_finset, Fin.card_Iio] at hcount
  rw [← hr, show cutEvent c i = r from Fin.ext hcount.symm]

include h hI in
/-- Near each event of a parameter there is one of each nearby parameter. -/
theorem eventually_exists_event {x : ℝ} (hx : x ∈ eventSet I F s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s' in 𝓝 s, ∃ y ∈ eventSet I F s', |y - x| < δ := by
  rcases hx with ⟨i, rfl⟩ | hx
  · refine (((IntervalFamily.continuous_mid (I 0) i).tendsto s).eventually
      (Metric.ball_mem_nhds _ hδ)).mono fun s' hs' ↦ ⟨_, Or.inl ⟨i, rfl⟩, ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hs'
  have hΩ : ∀ y ∈ Icc (cutCentre I 0 s) (cutCentre I (Fin.last _) s), (y, s) ∈ timeSpan I :=
    fun _ hy ↦ mem_timeSpan I hy
  have hlo : cutCentre I 0 s < x :=
    hx.1.1.lt_of_ne fun e ↦ hx.2 (e ▸ h.isOffLevels_centre 0 s)
  have hhi : x < cutCentre I (Fin.last _) s :=
    hx.1.2.lt_of_ne fun e ↦ hx.2 (e ▸ h.isOffLevels_centre (Fin.last _) s)
  obtain ⟨u, hu, v, hv, hu₀, hv₀, huoff, hvoff, hs⟩ :=
    h.isSlabCurve.exists_single hΩ hδ hx hlo hhi
  have hΩ' : ∀ y ∈ Icc u v, (y, s) ∈ timeSpan I := fun y hy ↦
    hΩ y ⟨hu₀.le.trans hy.1, hy.2.trans hv₀.le⟩
  obtain ⟨-, -, -, j, hj, -⟩ := h.isSlabCurve.pos_iff_of_single hΩ'
    (fun y hy ↦ h.level_unique hI (hΩ' y hy)) huoff hvoff hs
  have hsign : ∀ y, (y, s) ∈ timeSpan I → IsOffLevels (levelValues I F) (y, s) →
      ∀ᶠ s' in 𝓝 s, (0 < levelValues I F (y, s') j ↔ 0 < levelValues I F (y, s) j) := by
    intro y hy hoff
    have hw : ContinuousAt (fun s' ↦ levelValues I F (y, s') j) s :=
      ContinuousAt.comp (x := s) (f := fun s' ↦ (y, s'))
        ((continuous_apply j).continuousAt.comp
          (h.isSlabCurve.continuousOn.continuousAt (h.isSlabCurve.isOpen.mem_nhds hy)))
        (Continuous.prodMk_right y).continuousAt
    rcases (hoff j).lt_or_gt with e | e
    · exact (hw.eventually (eventually_lt_nhds e)).mono fun _ h' ↦ iff_of_false h'.not_gt e.not_gt
    · exact (hw.eventually (eventually_gt_nhds e)).mono fun _ h' ↦ iff_of_true h' e
  have huv : u ≤ v := (hu.2.trans hv.1).le
  filter_upwards [hsign u (hΩ' u (left_mem_Icc.2 huv)) huoff,
    hsign v (hΩ' v (right_mem_Icc.2 huv)) hvoff,
    (IntervalFamily.continuous_mid (I 0) 0).continuousAt.eventually (eventually_lt_nhds hu₀),
    (IntervalFamily.continuous_mid (I 0) (Fin.last _)).continuousAt.eventually
      (eventually_gt_nhds hv₀)] with s' eu ev hu' hv'
  have hΩ'' : ∀ y ∈ Icc u v, (y, s') ∈ timeSpan I := fun y hy ↦
    mem_timeSpan_of_between hu'.le hv'.le hy
  by_cases hroot : ∃ y ∈ Icc u v, levelValues I F (y, s') j = 0
  · obtain ⟨y, hy, hy0⟩ := hroot
    refine ⟨y, Or.inr ⟨⟨hu'.le.trans hy.1, hy.2.trans hv'.le⟩, fun hn ↦ hn j hy0⟩, ?_⟩
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2, hu.1, hv.2]
  · have key := IsSlabCurve.pos_iff_of_ne_zero hΩ'' h.isSlabCurve.continuousOn huv (j := j)
      fun y hy e ↦ hroot ⟨y, hy, e⟩
    rw [eu, ev] at key
    exact absurd key fun e ↦ hj.elim (fun c ↦ c.2 (e.1 c.1)) fun c ↦ c.1 (e.2 c.2)

/-- **The events move continuously.** -/
theorem continuous_eventTimes : Continuous (eventTimes h hI hc) := by
  refine continuous_pi fun p ↦ continuous_iff_continuousAt.2 fun s ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let e := eventTimes h hI hc s
  have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε ∧ ∀ a b, a < b → 2 * δ < e b - e a := by
    refine (eventually_of_mem (Ioo_mem_nhdsGT hε) fun _ h ↦ h.2.le).and
      (eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ ?_)
    by_cases hab : a < b
    · have hpos : 0 < e b - e a := sub_pos.2 (strictMono_eventTimes s h hI hc hab)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ _
      linarith [hδ.2]
    · exact Eventually.of_forall fun _ h' ↦ absurd h' hab
  obtain ⟨δ, ⟨hδε, hδ⟩, hδ0⟩ := (hgap.and self_mem_nhdsWithin).exists
  have hall : ∀ᶠ s' in 𝓝 s, ∀ r, ∃ y ∈ eventSet I F s', |y - e r| < δ :=
    eventually_all.2 fun r ↦ eventually_exists_event s h hI
      (range_eventTimes s h hI hc ▸ mem_range_self r) hδ0
  filter_upwards [hall] with s' hs'
  choose f hf hfd using hs'
  have hmono : StrictMono f := fun a b hab ↦ by
    have := abs_lt.1 (hfd a)
    have := abs_lt.1 (hfd b)
    linarith [hδ a b hab]
  rw [← eq_eventTimes s' h hI hc hmono hf, Real.dist_eq]
  exact (hfd p).trans_le hδε

/-! ### Two heights with the same chain -/

/-- The events of heights with the same values on the levels are the same. -/
theorem eventTimes_congr {J : IntervalGrid (fun i ↦ (q.unop i).len) l'}
    {G : (Fin 2 → ℝ) × TopologicalSimplex l' → ℝ} {g : IsSheetHeight J G} (hJ : IsSeparated J)
    (hc' : ∀ s, readHeight g s = c) {s' : TopologicalSimplex l'}
    (hmid : ∀ i, cutCentre J i s' = cutCentre I i s)
    (hval : ∀ t ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s'),
      levelValues J G (t, s') = levelValues I F (t, s)) :
    eventTimes g hJ hc' s' = eventTimes h hI hc s := by
  refine eq_eventTimes s h hI hc (strictMono_eventTimes s' g hJ hc') fun p ↦ ?_
  have hp : eventTimes g hJ hc' s' p ∈ eventSet J G s' :=
    range_eventTimes s' g hJ hc' ▸ mem_range_self p
  rcases hp with ⟨i, hi⟩ | ⟨hp₁, hp₂⟩
  · exact Or.inl ⟨i, (hmid i).symm.trans hi⟩
  · refine Or.inr ⟨hmid 0 ▸ hmid (Fin.last _) ▸ hp₁, fun hn ↦ hp₂ fun j ↦ ?_⟩
    rw [hval _ hp₁]
    exact hn j

variable {J : IntervalGrid (fun i ↦ (q.unop i).len) l'}
  {G : (Fin 2 → ℝ) × TopologicalSimplex l' → ℝ} (g : IsSheetHeight J G) (hJ : IsSeparated J)
  (hc' : ∀ s, readHeight g s = c) (s' : TopologicalSimplex l') {φ : ℝ → ℝ} (hφ : StrictMono φ)
  (hev : ∀ p, φ (eventTimes g hJ hc' s' p) = eventTimes h hI hc s p)

include hev

/-- The change of time takes cuts to cuts. -/
theorem map_cutCentre (i : Fin ((q.unop 0).len + 1)) : φ (cutCentre J i s') = cutCentre I i s := by
  rw [← eventTimes_cut s' g hJ hc', hev, eventTimes_cut]

include hφ

/-- The change of time takes meeting times to meeting times. -/
theorem image_meetingTimes {a b : ℝ} (ha : cutCentre J 0 s' ≤ a)
    (hb : b ≤ cutCentre J (Fin.last _) s') :
    φ '' meetingTimes (levelValues J G) s' a b = meetingTimes (levelValues I F) s (φ a) (φ b) := by
  have hcut := map_cutCentre s h hI hc g hJ hc' s' hev
  ext y
  constructor
  · rintro ⟨x, ⟨⟨hxa, hxb⟩, hx⟩, rfl⟩
    refine ⟨⟨hφ.monotone hxa, hφ.monotone hxb⟩, ?_⟩
    obtain ⟨p, hp⟩ : x ∈ range (eventTimes g hJ hc' s') := by
      rw [range_eventTimes]
      exact Or.inr ⟨⟨ha.trans hxa, hxb.trans hb⟩, hx⟩
    have hmem : φ x ∈ eventSet I F s := by
      rw [← hp, hev, ← range_eventTimes s h hI hc]
      exact mem_range_self p
    rcases hmem with ⟨i, hi⟩ | hmem
    · exact absurd (hφ.injective ((hcut i).trans hi) ▸ g.isOffLevels_centre i s') hx
    · exact hmem.2
  · rintro ⟨⟨hya, hyb⟩, hy⟩
    obtain ⟨p, hp⟩ : y ∈ range (eventTimes h hI hc s) := by
      rw [range_eventTimes]
      exact Or.inr ⟨⟨((hcut 0).symm.trans_le (hφ.monotone ha)).trans hya,
        hyb.trans ((hφ.monotone hb).trans (hcut _).le)⟩, hy⟩
    rw [← hp, ← hev] at hya hyb ⊢
    refine ⟨_, ⟨⟨hφ.le_iff_le.1 hya, hφ.le_iff_le.1 hyb⟩, ?_⟩, rfl⟩
    have hmem : eventTimes g hJ hc' s' p ∈ eventSet J G s' :=
      range_eventTimes s' g hJ hc' ▸ mem_range_self p
    rcases hmem with ⟨i, hi⟩ | hmem
    · rw [← hp, ← hev, ← hi, hcut] at hy
      exact absurd (h.isOffLevels_centre i s) hy
    · exact hmem.2

/-- **Events determine the signs on the levels.** -/
theorem pos_iff_of_eventTimes {t : ℝ}
    (ht : t ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s'))
    (j : Fin ((q.unop 1).len + 1)) :
    0 < levelValues J G (t, s') j ↔ 0 < levelValues I F (φ t, s) j := by
  have hcut := map_cutCentre s h hI hc g hJ hc' s' hev
  have hmeet := @image_meetingTimes _ _ _ _ _ s h hI _ hc _ _ g hJ hc' s' _ hφ hev
  have hspan : ∀ {x}, x ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s') →
      φ x ∈ Icc (cutCentre I 0 s) (cutCentre I (Fin.last _) s) := fun hx ↦
    ⟨(hcut 0).symm.trans_le (hφ.monotone hx.1), (hφ.monotone hx.2).trans (hcut _).le⟩
  have hwall : ∀ {x}, x ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s') →
      IsOffLevels (levelValues J G) (x, s') → IsOffLevels (levelValues I F) (φ x, s) :=
    fun {x} hx hoff ↦ not_not.1 fun hn ↦ by
      have : φ x ∈ meetingTimes (levelValues I F) s (φ x) (φ x) := ⟨⟨le_rfl, le_rfl⟩, hn⟩
      rw [← hmeet hx.1 hx.2] at this
      obtain ⟨y, hy, e⟩ := this
      exact hy.2 ((hφ.injective e).symm ▸ hoff)
  -- off the levels the walks read up to the time are final parts of the chain of equal length
  have hofflevels : ∀ {x}, x ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s') →
      IsOffLevels (levelValues J G) (x, s') → ∀ i,
        (0 < levelValues J G (x, s') i ↔ 0 < levelValues I F (φ x, s) i) := by
    intro x hx hoff i
    have hoff' := hwall hx hoff
    obtain ⟨hy₁, hy₂⟩ := hspan hx
    have hΩ : ∀ y ∈ Icc (cutCentre J 0 s') x, (y, s') ∈ timeSpan J := fun y hy ↦
      mem_timeSpan_of_between le_rfl hx.2 hy
    have hΩ' : ∀ y ∈ Icc (cutCentre I 0 s) (φ x), (y, s) ∈ timeSpan I := fun y hy ↦
      mem_timeSpan_of_between le_rfl hy₂ hy
    have r₁ := g.isSlabCurve.isReadable hx.1 hΩ (g.isOffLevels_centre 0 s') hoff
    have r₂ := g.isSlabCurve.isReadable hx.2
      (fun y hy ↦ mem_timeSpan_of_between hx.1 le_rfl hy) hoff (g.isOffLevels_centre _ s')
    have r₁' := h.isSlabCurve.isReadable hy₁ hΩ' (h.isOffLevels_centre 0 s) hoff'
    have r₂' := h.isSlabCurve.isReadable hy₂
      (fun y hy ↦ mem_timeSpan_of_between hy₁ le_rfl hy) hoff' (h.isOffLevels_centre _ s)
    have e₁ := readBetween_append (slabAt_le (levelValues J G) s') r₁ r₂
    have e₂ := readBetween_append (slabAt_le (levelValues I F) s) r₁' r₂'
    have hlen : (readBetween (q.unop 1).len (slabAt (levelValues J G) s') (cutCentre J 0 s')
        x).length = (readBetween (q.unop 1).len (slabAt (levelValues I F) s) (cutCentre I 0 s)
          (φ x)).length := by
      rw [g.isSlabCurve.length_readBetween hΩ (fun y hy ↦ g.level_unique hJ (hΩ y hy))
        (g.isOffLevels_centre 0 s') hoff hx.1,
        h.isSlabCurve.length_readBetween hΩ' (fun y hy ↦ h.level_unique hI (hΩ' y hy))
        (h.isOffLevels_centre 0 s) hoff' hy₁, ← hcut 0, ← hmeet le_rfl hx.2,
        ncard_image_of_injective _ hφ.injective]
    have htotal : readBetween (q.unop 1).len (slabAt (levelValues J G) s') (cutCentre J 0 s')
        (cutCentre J (Fin.last _) s') = readBetween (q.unop 1).len (slabAt (levelValues I F) s)
          (cutCentre I 0 s) (cutCentre I (Fin.last _) s) := by
      have key := congrArg (fun z : Chain q ↦ (z.map (homOfLE (Fin.zero_le (Fin.last _)))).1)
        ((hc' s').trans (hc s).symm)
      exact key
    obtain ⟨-, heq⟩ := List.append_inj' (e₁.symm.trans (htotal.trans e₂)) hlen
    have hside : (sideAt J G 0 s').slab = (sideAt I F 0 s).slab :=
      congrArg (fun z : Chain q ↦ (z.obj 0).slab) ((hc' s').trans (hc s).symm)
    have w₁ := walk_readBetween (slabAt_le (levelValues J G) s') r₁
    have w₂ := walk_readBetween (slabAt_le (levelValues I F) s) r₁'
    rw [g.slabAt_centre, hside, heq] at w₁
    rw [h.slabAt_centre] at w₂
    have hslab : slabAt (levelValues J G) s' x = slabAt (levelValues I F) s (φ x) :=
      Chains.walk_left_unique w₁ w₂
    rw [pos_iff_lt_positiveCount (g.isSlabCurve.lower _ (mem_timeSpan J hx)),
      pos_iff_lt_positiveCount (h.isSlabCurve.lower _ (mem_timeSpan I ⟨hy₁, hy₂⟩))]
    exact iff_of_eq (congrArg (_ < ·) hslab)
  by_cases hoff : IsOffLevels (levelValues J G) (t, s')
  · exact hofflevels ht hoff j
  have hΩ : ∀ y ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s'), (y, s') ∈ timeSpan J :=
    fun _ hy ↦ mem_timeSpan J hy
  obtain ⟨u, hu, v, hv, hu₀, hv₀, huoff, hvoff, hs⟩ := g.isSlabCurve.exists_single hΩ one_pos
    (⟨ht, hoff⟩ : t ∈ meetingTimes _ s' _ _)
    (ht.1.lt_of_ne fun e ↦ hoff (e ▸ g.isOffLevels_centre 0 s'))
    (ht.2.lt_of_ne fun e ↦ hoff (e ▸ g.isOffLevels_centre (Fin.last _) s'))
  have hu' : u ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s') :=
    ⟨hu₀.le, (hu.2.le.trans ht.2)⟩
  have hv' : v ∈ Icc (cutCentre J 0 s') (cutCentre J (Fin.last _) s') :=
    ⟨ht.1.trans hv.1.le, hv₀.le⟩
  have hΩu : ∀ y ∈ Icc u v, (y, s') ∈ timeSpan J := fun y hy ↦
    mem_timeSpan_of_between hu₀.le hv₀.le hy
  have hΩu' : ∀ y ∈ Icc (φ u) (φ v), (y, s) ∈ timeSpan I := fun y hy ↦
    mem_timeSpan_of_between (hspan hu').1 (hspan hv').2 hy
  have hsI : meetingTimes (levelValues I F) s (φ u) (φ v) = {φ t} := by
    rw [← hmeet hu₀.le hv₀.le, hs, image_singleton]
  rw [(g.isSlabCurve.pos_iff_of_single hΩu (fun y hy ↦ g.level_unique hJ (hΩu y hy)) huoff hvoff
      hs).2.2.1,
    (h.isSlabCurve.pos_iff_of_single hΩu' (fun y hy ↦ h.level_unique hI (hΩu' y hy))
      (hwall hu' huoff) (hwall hv' hvoff) hsI).2.2.1,
    hofflevels hu' huoff, hofflevels hv' hvoff]

end

end CobordismProgram.Walls.Planar

end
