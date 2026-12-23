/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tagged arcs and the two ends of an arc

In the source (Fomin, Shapiro and Thurston, Definition 7.1) an arc has two ends, also when it is a
loop, and each of them is tagged plain or notched; an end on the boundary is plain, and the two
ends of a loop have equal tags.  `MarkedSurface.TaggedArc` records the end points that are notched.
The two agree, and an arc has as many tagged versions as Remark 7.3 says.

## Main results

* `Checks.TaggedEnds.exists_equiv_tagging`: tagged versions of an arc are taggings of its two ends.
* `Checks.TaggedEnds.card_eq`: an arc that ends at `k` punctures has `2 ^ k` tagged versions.
-/

open Set MarkedSurface

namespace Checks.TaggedEnds

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- The point at which a path begins, for `false`, or ends, for `true`. -/
def endPoint (c : unitInterval → S) (i : Bool) : S := c (bif i then 1 else 0)

variable (I) in
/-- The two ends of the path `c` may be tagged by `t`, where `t i` says that the end `i` is notched:
an end on the boundary is plain, and the two ends of a loop are tagged alike. -/
structure IsTagging (c : unitInterval → S) (t : Bool → Prop) : Prop where
  /-- An end on the boundary is plain. -/
  not_of_mem_boundary : ∀ i, endPoint c i ∈ I.boundary S → ¬ t i
  /-- The ends of a loop have equal tags. -/
  iff_of_loop : c 0 = c 1 → (t false ↔ t true)

/-- The ends of a path that represents an arc lie at the end points of the arc. -/
theorem ends_eq_range {a : Arc I M} {c : unitInterval → S} (hc : a.IsRepresentative (range c))
    (h0 : c 0 ∈ M) (h1 : c 1 ∈ M) (hM : ∀ t, t ≠ 0 → t ≠ 1 → c t ∉ M) :
    a.ends = range (endPoint c) := by
  obtain ⟨hC, rfl⟩ := hc
  change range c ∩ ↑M = _
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    by_cases h : t = 0
    · exact ⟨false, h ▸ rfl⟩
    · by_cases h' : t = 1
      · exact ⟨true, h' ▸ rfl⟩
      · exact absurd ht (hM t h h')
  · rintro ⟨_ | _, rfl⟩
    exacts [⟨mem_range_self _, h0⟩, ⟨mem_range_self _, h1⟩]

/-- **Tagged arcs are arcs with tagged ends.**  Let the arc `a`, which cuts out no once-punctured
monogon, be represented by the path `c`.  The tagged arcs with `a` as untagged version correspond
to the taggings of the two ends of `c`. -/
theorem exists_equiv_tagging {a : Arc I M} (ha : ¬ a.CutsOutOncePuncturedMonogon)
    {c : unitInterval → S} (hc : a.IsRepresentative (range c)) (h0 : c 0 ∈ M) (h1 : c 1 ∈ M)
    (hM : ∀ t, t ≠ 0 → t ≠ 1 → c t ∉ M) :
    ∃ e : {α : TaggedArc I M // α.arc = a} ≃ {t // IsTagging I c t},
      ∀ α i, (e α).1 i ↔ endPoint c i ∈ α.1.notched := by
  have hends := ends_eq_range hc h0 h1 hM
  have hmem : ∀ i, endPoint c i ∈ M := fun i => by cases i <;> assumption
  have hbd : ∀ p, p ∈ I.boundary S ↔ ¬ I.IsInteriorPoint p := fun p =>
    I.isInteriorPoint_iff_not_isBoundaryPoint p |>.not_left.symm
  refine ⟨⟨fun α => ⟨fun i => endPoint c i ∈ α.1.notched, fun i hi h => ?_, fun h => ?_⟩,
    fun t => ⟨⟨a, {x | ∃ i, endPoint c i = x ∧ t.1 i}, ?_, ha⟩, rfl⟩, fun ⟨α, hα⟩ => ?_,
    fun t => Subtype.ext (funext fun i => propext ⟨?_, fun h => ⟨i, rfl, h⟩⟩)⟩, fun _ _ => Iff.rfl⟩
  · exact (hbd _).1 hi (α.1.notched_subset h).2.2
  · exact iff_of_eq (congrArg (· ∈ α.1.notched) h)
  · rintro _ ⟨i, rfl, hi⟩
    exact ⟨hends ▸ mem_range_self i, hmem i,
      not_not.1 fun h => t.2.not_of_mem_boundary i ((hbd _).2 h) hi⟩
  · subst hα
    refine Subtype.ext (TaggedArc.ext rfl (ext fun x => ⟨?_, fun hx => ?_⟩))
    · rintro ⟨i, rfl, hi⟩
      exact hi
    · obtain ⟨i, rfl⟩ := hends ▸ (α.notched_subset hx).1
      exact ⟨i, rfl, hx⟩
  · rintro ⟨j, hj, h⟩
    cases i <;> cases j
    exacts [h, (t.2.iff_of_loop hj.symm).2 h, (t.2.iff_of_loop hj).1 h, h]

/-- **The number of tagged versions of an arc**, which cuts out no once-punctured monogon: one if
its end points lie on the boundary, two if one end point is a puncture, and four if it joins two
different punctures. -/
theorem card_eq {a : Arc I M} (ha : ¬ a.CutsOutOncePuncturedMonogon) :
    Nat.card {α : TaggedArc I M // α.arc = a} =
      2 ^ {p | p ∈ a.ends ∧ IsPuncture I M p}.ncard := by
  have hfin : {p | p ∈ a.ends ∧ IsPuncture I M p}.Finite :=
    M.finite_toSet.subset fun p hp => hp.2.1
  rw [← ncard_powerset _ hfin, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun α => ⟨α.1.notched, ?_⟩, fun s => ⟨⟨a, s.1, s.2, ha⟩, rfl⟩, ?_, ?_⟩
  · obtain ⟨α, rfl⟩ := α
    exact α.notched_subset
  · rintro ⟨α, rfl⟩
    rfl
  · exact fun _ => rfl

end Checks.TaggedEnds
