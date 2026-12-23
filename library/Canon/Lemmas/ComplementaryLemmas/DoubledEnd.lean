import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# The unit interval with a second starting point

The interval `[0, 1]` with one more point, whose neighbourhoods are those of `0` with this point in
the place of `0`. It is compact, its points are closed, and it is not a Hausdorff space, because the
interval is a compact part of it that is not closed. Each of the two starting points has a half-open
interval as a neighbourhood.
-/

open Set Topology

namespace ComplementaryLemmas

/-- The interval `[0, 1]` with a second starting point. -/
def DoubledEnd : Type := Option ↥(Icc (0 : ℝ) 1)

namespace DoubledEnd

/-- The interval `[0, 1]`, with the first starting point. -/
def first (x : ↥(Icc (0 : ℝ) 1)) : DoubledEnd := some x

/-- The second starting point. -/
def origin : DoubledEnd := none

open Classical in
/-- The interval `[0, 1)`, with the second starting point. -/
noncomputable def second (t : ↥(Ico (0 : ℝ) 1)) : DoubledEnd :=
  if t.1 = 0 then origin else first ⟨t, Ico_subset_Icc_self t.2⟩

/-- A part of the space is open if its parts in the two intervals are. -/
noncomputable instance : TopologicalSpace DoubledEnd :=
  .coinduced first inferInstance ⊔ .coinduced second inferInstance

/-- The open sets are those whose parts in the two intervals are open. -/
theorem isOpen_iff {U : Set DoubledEnd} :
    IsOpen U ↔ IsOpen (first ⁻¹' U) ∧ IsOpen (second ⁻¹' U) :=
  Iff.rfl

/-- The points of the interval with the first starting point are distinct. -/
theorem first_injective : Function.Injective first := Option.some_injective _

/-- The second starting point is not in the interval with the first one. -/
theorem first_ne_origin (x : ↥(Icc (0 : ℝ) 1)) : first x ≠ origin := Option.some_ne_none x

/-- The interval `[0, 1)` starts at the second starting point. -/
theorem second_zero {t : ↥(Ico (0 : ℝ) 1)} (h : t.1 = 0) : second t = origin := if_pos h

/-- Away from their ends the two intervals agree. -/
theorem second_of_ne {t : ↥(Ico (0 : ℝ) 1)} (h : t.1 ≠ 0) :
    second t = first ⟨t, Ico_subset_Icc_self t.2⟩ := if_neg h

/-- The points of the interval with the second starting point are distinct. -/
theorem second_injective : Function.Injective second := fun s t h => by
  by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
  · exact Subtype.ext (hs.trans ht.symm)
  · rw [second_zero hs, second_of_ne ht] at h
    exact (first_ne_origin _ h.symm).elim
  · rw [second_of_ne hs, second_zero ht] at h
    exact (first_ne_origin _ h).elim
  · rw [second_of_ne hs, second_of_ne ht] at h
    exact Subtype.ext (Subtype.mk.inj (first_injective h))

/-- All other points are in the interval with the first starting point. -/
theorem compl_range_first : (range first)ᶜ = {origin} :=
  Set.ext fun x => match x with
    | some y => ⟨fun h => (h ⟨y, rfl⟩).elim, fun h => (first_ne_origin y h).elim⟩
    | none => ⟨fun _ => rfl, fun _ ⟨y, hy⟩ => first_ne_origin y hy⟩

/-- The interval with the first starting point is an open part of the space. -/
theorem isOpenEmbedding_first : IsOpenEmbedding first := by
  refine .of_continuous_injective_isOpenMap (continuous_def.2 fun U hU => (isOpen_iff.1 hU).1)
    first_injective fun V hV => isOpen_iff.2 ⟨?_, ?_⟩
  · rwa [preimage_image_eq _ first_injective]
  · have h : second ⁻¹' (first '' V) = {t | t.1 ≠ 0} ∩ Set.inclusion Ico_subset_Icc_self ⁻¹' V := by
      ext t
      by_cases ht : t.1 = 0
      · exact ⟨fun ⟨x, _, hx⟩ => (first_ne_origin x (hx.trans (second_zero ht))).elim,
          fun h => (h.1 ht).elim⟩
      · rw [mem_preimage, second_of_ne ht, first_injective.mem_set_image]
        exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
    rw [h]
    exact (isOpen_ne.preimage continuous_subtype_val).inter (hV.preimage (continuous_inclusion _))

/-- The half-open interval with the second starting point is an open part of the space. -/
theorem isOpenEmbedding_second : IsOpenEmbedding second := by
  refine .of_continuous_injective_isOpenMap (continuous_def.2 fun U hU => (isOpen_iff.1 hU).2)
    second_injective fun V hV => isOpen_iff.2 ⟨?_, ?_⟩
  · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    have h : first ⁻¹' (second '' (Subtype.val ⁻¹' O)) = Subtype.val ⁻¹' (O ∩ Ioo 0 1) := by
      ext x
      constructor
      · rintro ⟨t, ht, htx⟩
        have h0 : t.1 ≠ 0 := fun h0 => first_ne_origin x (htx.symm.trans (second_zero h0))
        rw [second_of_ne h0] at htx
        obtain rfl := first_injective htx
        exact ⟨ht, t.2.1.lt_of_ne' h0, t.2.2⟩
      · rintro ⟨hx, h0, h1⟩
        exact ⟨⟨x, h0.le, h1⟩, hx, second_of_ne h0.ne'⟩
    rw [h]
    exact (hO.inter isOpen_Ioo).preimage continuous_subtype_val
  · rwa [preimage_image_eq _ second_injective]

/-- The space is compact. -/
instance : CompactSpace DoubledEnd := by
  refine ⟨?_⟩
  rw [← union_compl_self (range first), compl_range_first]
  exact (isCompact_range isOpenEmbedding_first.continuous).union isCompact_singleton

/-- The points of the space are closed. -/
instance : T1Space DoubledEnd := by
  refine ⟨fun x => isOpen_compl_iff.1 (isOpen_iff.2 ⟨?_, ?_⟩)⟩
  · exact (subsingleton_singleton.preimage first_injective).isClosed.isOpen_compl
  · exact (subsingleton_singleton.preimage second_injective).isClosed.isOpen_compl

/-- The parts of the space without the second starting point are Hausdorff. -/
theorem t2Space_of_subset {s : Set DoubledEnd} (h : s ⊆ {origin}ᶜ) : T2Space s := by
  rw [← compl_range_first, compl_compl] at h
  have : T2Space (range first) := isOpenEmbedding_first.isEmbedding.toHomeomorph.t2Space
  exact (IsEmbedding.inclusion h).t2Space

/-- The interval with the first starting point, which is compact, is not closed. -/
theorem not_isClosed_range_first : ¬ IsClosed (range first) := by
  intro h
  have : PreconnectedSpace ↥(Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have h0 : IsClopen (second ⁻¹' {origin}) :=
    ⟨isClosed_singleton.preimage isOpenEmbedding_second.continuous,
      (compl_range_first ▸ h.isOpen_compl).preimage isOpenEmbedding_second.continuous⟩
  have h1 := h0.eq_univ ⟨⟨0, by norm_num⟩, second_zero rfl⟩
  have h2 : second ⟨1 / 2, by norm_num⟩ = origin := h1.ge (mem_univ _)
  rw [second_of_ne (by norm_num)] at h2
  exact first_ne_origin _ h2

end DoubledEnd

end ComplementaryLemmas
