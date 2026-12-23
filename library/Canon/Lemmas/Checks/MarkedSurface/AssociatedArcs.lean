/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.TaggedArc.Associated

/-!
# Tagged arcs from the ordinary arcs associated with them

Fomin, Shapiro and Thurston pass from a collection `C` of compatible tagged arcs to a collection
`C°` of ordinary arcs, and come back: every ordinary arc `γ` is represented by a tagged arc `τ(γ)`,
and `C` consists of the arcs `τ(γ)`, `γ ∈ C°`, with the tags changed at the punctures where a sign
`ε` is `-1`, for every choice of signs that does not oppose the signature of `C`.  This file proves
that for `MarkedSurface.IsAssociatedIdealTriangulation`.

## Main definitions

* `Checks.AssociatedArcs.signature`: the signature of tagged arcs at a puncture.
* `Checks.AssociatedArcs.IsTagging`: a tagged arc is `τ(γ, ε)`.

## Main results

* `Checks.AssociatedArcs.taggings_eq`: the arcs `τ(γ, ε)`, `γ ∈ C°`, are those of `C`.
-/

open Set MarkedSurface

namespace Checks.AssociatedArcs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S} {ι : Type*}

/-- The tagged arc `α` represents the ordinary arc `γ`: it is `γ` with plain tags, or `γ` is the
loop around `α` and a puncture, at which alone `α` is notched. -/
def Represents (α : TaggedArc I M) (γ : Arc I M) : Prop :=
  (¬ γ.CutsOutOncePuncturedMonogon ∧ α.arc = γ ∧ α.notched = ∅) ∨
    ∃ b, γ.IsEnclosingLoop α.arc b ∧ α.notched = {b}

/-- The tagged arc `β` is the one that represents `γ`, with the tags changed at the punctures at
which the sign `ε` is `-1`. -/
def IsTagging (ε : S → ℤˣ) (γ : Arc I M) (β : TaggedArc I M) : Prop :=
  ∃ α : TaggedArc I M, Represents α γ ∧ β.arc = α.arc ∧ ∀ p ∈ α.arc.ends, IsPuncture I M p →
    (p ∈ β.notched ↔ if ε p = -1 then p ∉ α.notched else p ∈ α.notched)

open Classical in
/-- The signature of tagged arcs at a point: `1` if all ends there are plain, `-1` if all are
notched, and `0` if both tags occur or there are no ends. -/
noncomputable def signature (T : ι → TaggedArc I M) (a : S) : ℤ :=
  if ∃ i, a ∈ (T i).arc.ends ∧ a ∉ (T i).notched then
    if ∃ i, a ∈ (T i).notched then 0 else 1
  else if ∃ i, a ∈ (T i).notched then -1 else 0

/-- An arc has at most two end points. -/
theorem eq_of_mem_ends {A : Arc I M} {a b c : S} (ha : a ∈ A.ends) (hb : b ∈ A.ends)
    (hc : c ∈ A.ends) (hab : a ≠ b) (hcb : c ≠ b) : c = a := by
  induction A using Quot.ind with
  | mk C =>
    obtain ⟨⟨γ, -, hr, -, -, -, hM⟩, -⟩ := C.2
    have key : ∀ x ∈ C.1 ∩ ↑M, x = γ 0 ∨ x = γ 1 := by
      rintro x ⟨hx, hxM⟩
      rw [← hr] at hx
      obtain ⟨t, rfl⟩ := hx
      by_contra h
      rw [not_or] at h
      exact (hM t (fun h0 => h.1 (h0 ▸ rfl)) fun h1 => h.2 (h1 ▸ rfl)).1 hxM
    rcases key a ha with h1 | h1 <;> rcases key b hb with h2 | h2 <;>
      rcases key c hc with h3 | h3 <;> simp_all

variable {T : ι → TaggedArc I M} {T₀ : ι → Arc I M}

/-- Both tags occur at the point `a`. -/
def IsMixed (T : ι → TaggedArc I M) (a : S) : Prop :=
  (∃ i, a ∈ (T i).notched) ∧ ∃ i, a ∈ (T i).arc.ends ∧ a ∉ (T i).notched

/-- Compatible tagged arcs with different tags at a common end point are one arc. -/
theorem arc_eq (hT : Pairwise fun i j => (T i).Compatible (T j)) {i j : ι} {b : S}
    (hi : b ∈ (T i).arc.ends) (hj : b ∈ (T j).arc.ends)
    (h : ¬ (b ∈ (T i).notched ↔ b ∈ (T j).notched)) : i ≠ j ∧ (T i).arc = (T j).arc := by
  have hij : i ≠ j := by
    rintro rfl
    exact h Iff.rfl
  exact ⟨hij, by_contra fun hne => h ((hT hij).2.1 hne b hi hj)⟩

/-- Tagged arcs with different tags at one end point have the tags of all others at the other. -/
theorem notched_iff (hT : Pairwise fun i j => (T i).Compatible (T j)) {i j k : ι} {a b : S}
    (hi : b ∈ (T i).arc.ends) (hj : b ∈ (T j).arc.ends)
    (h : ¬ (b ∈ (T i).notched ↔ b ∈ (T j).notched)) (ha : a ∈ (T i).arc.ends) (hab : a ≠ b)
    (hk : a ∈ (T k).arc.ends) : a ∈ (T k).notched ↔ a ∈ (T i).notched := by
  have agree : ∀ {i j : ι} {a b : S}, a ∈ (T i).arc.ends → b ∈ (T i).arc.ends → a ≠ b → i ≠ j →
      (T i).arc = (T j).arc → ¬ (b ∈ (T i).notched ↔ b ∈ (T j).notched) →
      (a ∈ (T i).notched ↔ a ∈ (T j).notched) := by
    intro i j a b ha hb hab hij he h
    obtain ⟨c, hc, hc'⟩ := (hT hij).2.2 he
    rwa [← eq_of_mem_ends ha hb hc hab fun h' => h (h' ▸ hc')]
  obtain ⟨hij, he⟩ := arc_eq hT hi hj h
  have h1 := agree ha hi hab hij he h
  by_contra h2
  obtain ⟨hki, hek⟩ := arc_eq hT hk ha h2
  have h3 := agree (hek ▸ hi) hk hab.symm hki hek h2
  have h2' : ¬ (a ∈ (T k).notched ↔ a ∈ (T j).notched) := fun h' => h2 (h'.trans h1.symm)
  obtain ⟨hkj, hekj⟩ := arc_eq hT hk (he ▸ ha) h2'
  exact h (h3.symm.trans (agree (hek ▸ hi) hk hab.symm hkj hekj h2'))

open Classical in
/-- Two tagged arcs are one arc, with different tags exactly at the points at which both tags occur
and the sign is `-1`. -/
def IsPartner (ε : S → ℤˣ) (T : ι → TaggedArc I M) (i j : ι) : Prop :=
  (T i).arc = (T j).arc ∧ ∀ c ∈ (T i).arc.ends,
    (c ∈ (T i).notched ↔ if IsMixed T c ∧ ε c = -1 then c ∉ (T j).notched else c ∈ (T j).notched)

/-- Being partners is a symmetric relation. -/
theorem IsPartner.symm {ε : S → ℤˣ} {i j : ι} (h : IsPartner ε T i j) : IsPartner ε T j i :=
  ⟨h.1.symm, fun c hc => by
    have := h.2 c (h.1 ▸ hc)
    split_ifs at this ⊢ <;> tauto⟩

/-- Every one of a family of compatible tagged arcs has a partner in the family. -/
theorem exists_isPartner (hT : Pairwise fun i j => (T i).Compatible (T j)) (ε : S → ℤˣ) (i : ι) :
    ∃ j, IsPartner ε T i j := by
  by_cases hb : ∃ b ∈ (T i).arc.ends, IsMixed T b ∧ ε b = -1
  · obtain ⟨b, hb, hm, hε⟩ := hb
    obtain ⟨j, hj, hij⟩ : ∃ j, b ∈ (T j).arc.ends ∧ ¬ (b ∈ (T i).notched ↔ b ∈ (T j).notched) := by
      obtain ⟨⟨k, hk⟩, l, hl, hl'⟩ := hm
      by_cases h : b ∈ (T i).notched
      · exact ⟨l, hl, fun h' => hl' (h'.1 h)⟩
      · exact ⟨k, ((T k).notched_subset hk).1, fun h' => h (h'.2 hk)⟩
    refine ⟨j, (arc_eq hT hb hj hij).2, fun c hc => ?_⟩
    rcases eq_or_ne c b with rfl | hcb
    · rw [if_pos ⟨hm, hε⟩]
      tauto
    · have key : ∀ {k}, c ∈ (T k).arc.ends → (c ∈ (T k).notched ↔ c ∈ (T i).notched) :=
        fun hk => notched_iff hT hb hj hij hc hcb hk
      have hc' : ¬ IsMixed T c := fun ⟨⟨k, hk⟩, l, hl, hl'⟩ =>
        hl' ((key hl).2 ((key ((T k).notched_subset hk).1).1 hk))
      rw [if_neg fun h => hc' h.1]
      exact (key (k := j) ((arc_eq hT hb hj hij).2 ▸ hc)).symm
  · push Not at hb
    exact ⟨i, rfl, fun c hc => by rw [if_neg fun h => hb c hc h.1 h.2]⟩

/-- A tagged arc comes from the ordinary arc associated with its partner. -/
theorem IsPartner.isTagging (hT : Pairwise fun i j => (T i).Compatible (T j))
    (h : IsAssociatedIdealTriangulation T T₀) {ε : S → ℤˣ}
    (hε : ∀ a, IsPuncture I M a → 0 ≤ (ε a : ℤ) * signature T a) {i j : ι}
    (hij : IsPartner ε T i j) : IsTagging ε (T₀ j) (T i) := by
  refine ⟨⟨(T j).arc, pairedNotches T j, fun b hb => (T j).notched_subset hb.1,
    (T j).not_monogon⟩, ?_, hij.1, fun p hp hpI => ?_⟩
  · by_cases hP : pairedNotches T j = ∅
    · exact .inl ⟨(h j).1 hP ▸ (T j).not_monogon, ((h j).1 hP).symm, hP⟩
    · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hP
      refine .inr ⟨b, (h j).2 b hb, subset_antisymm (fun c hc => ?_) (singleton_subset_iff.2 hb)⟩
      by_contra hcb
      obtain ⟨hbj, k, hk, hk'⟩ := hb
      obtain ⟨hcj, l, hl, hl'⟩ := hc
      exact hl' ((notched_iff hT ((T j).notched_subset hbj).1 hk (fun h' => hk' (h'.1 hbj))
        ((T j).notched_subset hcj).1 hcb hl).2 hcj)
  · have hp' : p ∈ (T i).arc.ends := hij.1 ▸ hp
    rw [hij.2 p hp']
    by_cases hm : IsMixed T p
    · have : p ∈ pairedNotches T j ↔ p ∈ (T j).notched := ⟨fun h => h.1, fun h => ⟨h, hm.2⟩⟩
      simp [hm, this]
    · have hpj : p ∉ pairedNotches T j := fun h => hm ⟨⟨j, h.1⟩, h.2⟩
      have hs := hε p hpI
      rw [if_neg fun h => hm h.1]
      by_cases hn : p ∈ (T j).notched
      · have h1 : ¬ ∃ i, p ∈ (T i).arc.ends ∧ p ∉ (T i).notched := fun h => hm ⟨⟨j, hn⟩, h⟩
        rw [signature, if_neg h1, if_pos ⟨j, hn⟩] at hs
        rcases Int.units_eq_one_or (ε p) with h2 | h2
        · simp [h2] at hs
        · simp [h2, hn, hpj]
      · have h1 : ¬ ∃ i, p ∈ (T i).notched := fun h => hm ⟨h, j, hp, hn⟩
        rw [signature, if_pos ⟨j, hp, hn⟩, if_neg h1] at hs
        rcases Int.units_eq_one_or (ε p) with h2 | h2
        · simp [h2, hn, hpj]
        · simp [h2] at hs

/-- **The tagged arcs from the associated ordinary arcs.**  For signs that do not oppose the
signature of compatible tagged arcs `T`, every arc of `T` is `τ(γ, ε)` for an arc `γ` associated
with `T`, and every associated arc gives one of `T`. -/
theorem taggings_eq (hT : Pairwise fun i j => (T i).Compatible (T j))
    (h : IsAssociatedIdealTriangulation T T₀) {ε : S → ℤˣ}
    (hε : ∀ a, IsPuncture I M a → 0 ≤ (ε a : ℤ) * signature T a) :
    (∀ i, ∃ j, IsTagging ε (T₀ j) (T i)) ∧ ∀ j, ∃ i, IsTagging ε (T₀ j) (T i) :=
  ⟨fun i => (exists_isPartner hT ε i).imp fun _ hij => hij.isTagging hT h hε,
    fun j => (exists_isPartner hT ε j).imp fun _ hij => hij.symm.isTagging hT h hε⟩

end Checks.AssociatedArcs
