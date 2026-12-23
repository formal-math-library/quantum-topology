/-
The points and the fixed parts of a replacement.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Basic

/-!
# Points of replacements

## Main results

* `DefectTQFT.FRS.IsReplacement.push_mem_trace_iff`: over the closed disc the points of the first
  network.
* `DefectTQFT.FRS.IsReplacement.push_mem_trace_iff'`: off the open disc those of the second.
* `DefectTQFT.FRS.IsReplacement.agree_fixedPart`: the fixed parts are kept.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- Agreement over the two parts of a set is agreement over it. -/
theorem Network.AgreeOn.of_inter_of_sdiff {h : X.carrier → ℝ} {N N' : Network X}
    {S O : Set X.carrier} (e : Network.AgreeOn h N N' (S ∩ O))
    (e' : Network.AgreeOn h N N' (S \ O)) : Network.AgreeOn h N N' S := by
  refine ⟨Set.ext fun z => ?_, Set.ext fun w => ?_⟩
  · have h1 := Set.ext_iff.1 e.1 z
    have h2 := Set.ext_iff.1 e'.1 z
    constructor <;> rintro ⟨hz, hzS⟩ <;> by_cases hzO : z.1.1 ∈ O
    exacts [⟨(h1.1 ⟨hz, hzS, hzO⟩).1, hzS⟩, ⟨(h2.1 ⟨hz, hzS, hzO⟩).1, hzS⟩,
      ⟨(h1.2 ⟨hz, hzS, hzO⟩).1, hzS⟩, ⟨(h2.2 ⟨hz, hzS, hzO⟩).1, hzS⟩]
  · have h1 := Set.ext_iff.1 e.2 w
    have h2 := Set.ext_iff.1 e'.2 w
    constructor
    · rintro ⟨hw, p, hp⟩
      by_cases hz : (w.1 p).1 ∈ O
      · exact ⟨(h1.1 ⟨hw, p, hp, hz⟩).1, p, hp⟩
      · exact ⟨(h2.1 ⟨hw, p, hp, hz⟩).1, p, hp⟩
    · rintro ⟨hw, p, hp⟩
      by_cases hz : (w.1 p).1 ∈ O
      · exact ⟨(h1.2 ⟨hw, p, hp, hz⟩).1, p, hp⟩
      · exact ⟨(h2.2 ⟨hw, p, hp, hz⟩).1, p, hp⟩

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

theorem trace_eq : H.trace = K.trace ∩ P.openReach c (disc q).openPart ∪
    K'.trace \ P.openReach c (disc q).openPart :=
  h.splice.trace_eq h.coupon_left h.coupon_right

/-- A point in the region is one of the first network. -/
theorem mem_trace_iff_of_mem {y : X.carrier} (hy : y ∈ P.openReach c (disc q).openPart) :
    y ∈ H.trace ↔ y ∈ K.trace := by
  simp [h.trace_eq, hy]

/-- A point outside the region is one of the second network. -/
theorem mem_trace_iff_of_notMem {y : X.carrier}
    (hy : y ∉ P.openReach c (disc q).openPart) : y ∈ H.trace ↔ y ∈ K'.trace := by
  simp [h.trace_eq, hy]

/-- Off the open disc the pushed points are those of the second network. -/
theorem push_mem_trace_iff' {x : X.carrier} (hx : x ∉ (disc q).openPart) :
    P.push x ∈ H.trace ↔ P.push x ∈ K'.trace :=
  h.mem_trace_iff_of_notMem (mt P.push_mem_openReach_iff.1 hx)

/-- Over the closed disc the pushed points are those of the first network. -/
theorem push_mem_trace_iff {x : X.carrier} (hx : x ∈ (disc q).carrier) :
    P.push x ∈ H.trace ↔ P.push x ∈ K.trace := by
  by_cases ho : x ∈ (disc q).openPart
  · exact h.mem_trace_iff_of_mem (P.push_mem_openReach_iff.2 ho)
  · have hr : x ∈ (disc q).rim := ((disc q).openPart_union_rim.symm ▸ hx :
      x ∈ (disc q).openPart ∪ (disc q).rim).resolve_left ho
    rw [h.push_mem_trace_iff' ho,
      (h.drawn'.trace_near q h.mem_union' x (h.disc_eq ▸ hr)).self_of_nhds,
      (h.drawn.trace_near q h.mem_union x hr).self_of_nhds]
    exact (h.near x hr).self_of_nhds.symm

/-- **The fixed parts are kept.** -/
theorem agree_fixedPart : Network.AgreeOn D.height H P.ref P.fixedPart :=
  Network.AgreeOn.of_inter_of_sdiff (O := P.openReach c (disc q).openPart)
    (((h.splice.agreeOn_in h.coupon_left).mono inter_subset_right).trans
      (h.drawn.agree.mono inter_subset_left))
    (((h.splice.agreeOn_out h.coupon_right).mono fun _ hx => hx.2).trans
      (h.drawn'.agree.mono fun _ hx => hx.1))

/-- A zone lies in the region, with its closure, or its closed disc misses that of the region. -/
theorem zone_cases (b : X.Bulk) :
    (X.bulkPt b = q ∧ (P.zone b).carrier ⊆ P.openReach c (disc q).openPart) ∨
      (X.bulkPt b ≠ q ∧
        Disjoint (P.zone b).carrier (closure (P.openReach c (disc q).openPart))) := by
  by_cases e : X.bulkPt b = q
  · exact Or.inl ⟨e, fun x hx =>
      Or.inl ⟨x, e ▸ h.drawn.zone_subset b hx, P.push_zone b x hx⟩⟩
  · refine Or.inr ⟨e, disjoint_left.2 fun x hx hc => ?_⟩
    have hr := P.closure_openReach_openPart_subset h.half_lt.le _ hc
    rw [← P.push_zone b x hx, P.push_mem_reach_iff] at hr
    have hd := h.drawn'.apart _ (h.drawn'.bulkPt_mem_union b) q h.mem_union' e
    rw [h.disc_eq] at hd
    exact disjoint_left.1 hd ((disc' _).openPart_subset_carrier (h.drawn'.zone_subset b hx)) hr

/-- A disc of another point of the division of the second net is away from the region. -/
theorem disjoint_region {q' : X.carrier} (hq' : q' ∈ V' ∪ E') (hne : q' ≠ q) :
    Disjoint (P.reach (disc' q').carrier) (closure (P.openReach c (disc q).openPart)) := by
  have hd := h.drawn'.apart q' hq' q h.mem_union' hne
  rw [h.disc_eq] at hd
  exact (P.disjoint_reach hd).mono_right
    (P.closure_openReach_openPart_subset h.half_lt.le _)

end IsReplacement

end DefectTQFT.FRS

end
